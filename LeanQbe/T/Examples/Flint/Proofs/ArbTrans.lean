/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransAtan
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransLog
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# FrameCalc WP Proofs for `arb_mag_expm1_upper` & `arb_exp` (`2` Fns) (`Proofs/ArbTrans.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_mag_expm1_upper` and `arb_exp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.Arb LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Helpers for `expm1` & `exp` -/

private abbrev toArbSlotE := @arbTrans_arbAt_to_slot_sep
private abbrev toMagSlotE := @arbTrans_magAt_to_slot_sep
private abbrev toArfSlotE := @arbTrans_arfAt_to_slot_sep
private abbrev monoArbE := @arbTrans_arbAt_mono_sep
private abbrev monoRestE := @arbTrans_arbUnaryRest_mono_sep
private abbrev restDisjE := @arbTrans_arbUnaryRest_disj_sep
private abbrev restEqE := @arbTrans_arbUnaryRest_eq_sep
private abbrev binDisjE := @arbTrans_arbBinRest_disj_sep
private abbrev binLeftE := @arbTrans_arbBinRest_self_left_sep

private theorem if_false_eq_true_e {α : Sort _} (a b : α) :
    (if false = true then a else b) = b := rfl

local macro "step_ptr_off" : tactic => `(tactic| (
  try dsimp only [op1, op2]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
  rw [wp_let_mul_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_e]
  rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_e]))
local macro "step_neg_sext" : tactic => `(tactic| (
  try dsimp only [op1]
  rw [wp_let_neg_eq]; dsimp only [Ty.hasFloat, Arg.val, lift1]; try rw [if_false_eq_true_e]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]))
local macro "step_sext" : tactic => `(tactic| (
  try dsimp only [op1]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]))
local macro "step_add" : tactic => `(tactic| (
  try dsimp only [op2]
  rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_e]))
local macro "step_sub" : tactic => `(tactic| (
  try dsimp only [op2]
  rw [wp_let_sub_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_e]))
local macro "step_load" : tactic => `(tactic| (
  rw [wp_load]; dsimp only [Ty.hasFloat, ite_false, Arg.val]))

public section
theorem arbTrans_monoArf {st st' : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st') (hm : (ArfAt st p v ⋆ R) m) :
    (ArfAt st' p v ⋆ R) m :=
  sep_mono (P' := ArfAt st' p v) (fun _ h => ArfAt.mono he h) hm
theorem arbTrans_arbSlot_ne_arbAt {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arb_slot_unpack (by framecalc using hm : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (by framecalc using hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p _ ⋆ _) m)
  exact arbTrans_sep_cell64_disjoint (by framecalc using hv : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)
theorem arbTrans_arbAt_ne_arbAt {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  have h := toArbSlotE (by framecalc using hm : (ArbAt st p vp ⋆ _) m)
  exact arbTrans_arbSlot_ne_arbAt (by framecalc using h : (ArbSlot p ⋆ ArbAt st q vq ⋆ _) m)
theorem arbTrans_arbVal_eq_indet_of_all {v : ArbVal} (h : ∀ r : CReal, v.contains r) :
    v = .indet := by
  cases v with
  | indet => rfl
  | ball b =>
    have h1 := (h (CReal.ofRat (b.mid + b.rad + 1))).2
    have h2 := (CReal.ofRat_le_iff _ _).mp h1; grind
end
private abbrev monoArfE := @arbTrans_monoArf
private abbrev arbSlot_ne_arbAt_e := @arbTrans_arbSlot_ne_arbAt
private abbrev arbAt_ne_arbAt_e := @arbTrans_arbAt_ne_arbAt
private abbrev arbVal_eq_indet_of_all_e := @arbTrans_arbVal_eq_indet_of_all
private theorem expPartialSum_one (u : Rat) : expPartialSum u 1 = 1 := by
  unfold expPartialSum; simp only [ratSum, natFact, Rat.pow_zero]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.zero_add, Rat.div_def]
  have h1 : (1 : Rat)⁻¹ = 1 := by grind
  rw [h1, Rat.mul_one]
private theorem expPartialSum_succ (u : Rat) (j : Nat) :
    expPartialSum u (j + 1) = expPartialSum u j + u ^ j / (natFact j : Rat) := by
  unfold expPartialSum; simp [ratSum]
private theorem exp_term_step (u : Rat) (j : Nat) :
    u ^ j / (natFact j : Rat) * u / ((j + 1 : Nat) : Rat) =
      u ^ (j + 1) / (natFact (j + 1) : Rat) := by
  have h1 : natFact (j + 1) = (j + 1) * natFact j := rfl
  rw [h1, Rat.natCast_mul, Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind
private theorem magWord_val_normal_e {man exp : BitVec 64}
    (h0 : man ≠ 0#64) (hfin : man ≠ magInfMan) :
    MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) := by
  unfold MagWord.val; simp [h0, hfin]
private theorem magWord_wf_normal_e {man exp : BitVec 64}
    (hwf : MagWord.Wf man exp) (h0 : man ≠ 0#64) (hfin : man ≠ magInfMan) :
    magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
    -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound := by
  rcases hwf with ⟨rfl, _⟩ | ⟨rfl, _⟩ | h
  · exact absurd rfl h0
  · exact absurd rfl hfin
  · exact h
private theorem magLe_add_trans_e {a b c d : Option Rat}
    (h1 : magLe a b) (h2 : magLe (magAddOpt b c) d) : magLe (magAddOpt a c) d := by
  cases d with
  | none => trivial
  | some qd =>
    cases b with
    | none => cases c <;> simp [magAddOpt, magLe] at h2
    | some qb =>
      cases a with
      | none => simp [magLe] at h1
      | some qa =>
        cases c with
        | none => simp [magAddOpt, magLe] at h2
        | some qc => simp only [magAddOpt, magLe] at h1 h2 ⊢; grind
private def ArbValRelE (v : ArbVal) (mv : ArfVal) (rv : Option Rat) : Prop :=
  match v with
  | .ball b => mv = .finite b.mid ∧ rv = some b.rad
  | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none
private theorem rat_zpow2_mono {a b : Int} (hab : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  have hpow : (1 : Rat) ≤ (2 : Rat) ^ (b - a).toNat := by
    induction (b - a).toNat with
    | zero => simp [Rat.pow_zero]
    | succ n ih => rw [Rat.pow_succ]; grind
  have h1 : (2 : Rat) ^ (b - a) = (2 : Rat) ^ (b - a).toNat := by
    have heq : b - a = ((b - a).toNat : Int) := by omega
    conv => lhs; rw [heq]
    exact Rat.zpow_natCast (2 : Rat) (b - a).toNat
  have hpos : (0 : Rat) < (2 : Rat) ^ a := Rat.zpow_pos (a := (2 : Rat)) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (h1 ▸ hpow) (Rat.le_of_lt hpos)
  rw [Rat.mul_one, ← Rat.zpow_add (by decide), show a + (b - a) = b by omega] at h2; exact h2
private theorem magWord_exp_ge_bound_of_ge {man exp : BitVec 64} {q : Rat}
    (hwf : MagWord.Wf man exp) (hval : MagWord.val man exp = some q)
    (hge : dyadicVal 1 (magExpBound - 1) ≤ q) :
    man ≠ 0#64 ∧ magExpBound ≤ exp.toInt := by
  have hmNz : man ≠ 0#64 := by
    intro h0; subst h0
    have hv : MagWord.val 0#64 exp = some 0 := by
      unfold MagWord.val; simp [show (0#64 : BitVec 64) ≠ magInfMan by decide]
    have hq0 : q = 0 := Option.some.inj (hval.symm.trans hv)
    have hpos : (0 : Rat) < dyadicVal 1 (magExpBound - 1) :=
      (dyadicVal_gt_zero_iff 1 _).mpr (by omega)
    grind
  have hfin : man ≠ magInfMan := fun h => by
    have := (magWord_val_is_inf_iff hwf).mpr h; rw [hval] at this; cases this
  have hnb := magWord_wf_normal_e hwf hmNz hfin
  have hqEq : q = dyadicVal (man.toNat : Int) (exp.toInt - 30) := by
    have hv := magWord_val_normal_e (exp := exp) hmNz hfin; rw [hval] at hv
    exact Option.some.inj hv
  refine ⟨hmNz, Classical.byContradiction fun hlt => ?_⟩
  have hexpLe : exp.toInt ≤ magExpBound - 1 := by omega
  have hqLt : q < dyadicVal 1 (magExpBound - 1) := by
    rw [hqEq, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]
    have hmLt : ((man.toNat : Int) : Rat) < (2 : Rat) ^ (30 : Int) := by
      have : man.toNat < 2 ^ 30 := by unfold magLimbTop at hnb; omega
      have h1 : ((man.toNat : Nat) : Rat) < ((2 ^ 30 : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr this
      rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast] at h1
      simpa [Rat.intCast_natCast] using h1
    have h1 := Rat.mul_lt_mul_of_pos_right hmLt
      (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := exp.toInt - 30))
    have h2 : (2 : Rat) ^ (30 : Int) * (2 : Rat) ^ (exp.toInt - 30) = (2 : Rat) ^ exp.toInt := by
      rw [← Rat.zpow_add (by decide)]; congr 1; omega
    have h3 : (2 : Rat) ^ exp.toInt ≤ (2 : Rat) ^ (magExpBound - 1) := rat_zpow2_mono hexpLe
    grind
  grind
private theorem exp_rel_widen {vsum vsum' : ArbVal} {x0 y0 : CReal} {rad : Rat}
    {vem vexpm1 vtb : Option Rat}
    (hsum : vsum.contains (cExp x0)) (hradNn : 0 ≤ rad)
    (hxy : CReal.ofRat (-rad) ≤ y0 - x0 ∧ y0 - x0 ≤ CReal.ofRat rad)
    (hem : ∀ b : RatBall, vsum = .ball b → magLe (some (b.mid.abs + b.rad)) vem)
    (hexpm1 : ∀ e : Rat, vexpm1 = some e → cExp (CReal.ofRat rad) - 1 ≤ CReal.ofRat e)
    (htb : magLe (magMulOpt vem vexpm1) vtb)
    (hadd : ∀ (b : RatBall) (e : Rat), vsum = .ball b → vtb = some e →
      match vsum' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hnone : vtb = none → vsum' = .indet) (hind : vsum = .indet → vsum' = .indet) :
    vsum'.contains (cExp y0) := by
  cases vsum with
  | indet => rw [hind rfl]; trivial
  | ball b =>
    have hsumPos : (0 : CReal) < cExp x0 := cExp_pos x0
    have hbmPos : 0 < b.mid.abs + b.rad := Classical.byContradiction fun hle => by
      have h0 : b.mid = 0 ∧ b.rad = 0 := by
        have := b.rad_nonneg; unfold Rat.abs at hle; split at hle <;> grind
      have hx0 : cExp x0 = 0 := ArbVal.isZero_eq_zero rfl h0.1 h0.2 hsum
      grind
    have h := arb_widen_ball_rad hsum hadd hnone hind (δ := cExp y0 - cExp x0) (fun qtb hqtb => by
      subst hqtb
      cases vem with
      | none =>
        have hem0 : ¬ (b.mid.abs + b.rad = 0) := by grind
        cases vexpm1 with
        | none => simp [magMulOpt, magLe] at htb
        | some qe =>
          by_cases hqe0 : qe = 0
          · have hlip := cExp_lipschitz_rel hradNn (hexpm1 0 (by rw [hqe0])) hxy
            rw [CReal.ofRat_zero, CReal.mul_zero, CReal.neg_zero] at hlip
            have hqtbNn : 0 ≤ qtb := by
              simp only [magMulOpt, hqe0, ↓reduceIte, magLe] at htb; exact htb
            exact ⟨CReal.le_trans (by
                rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff _ 0).mpr (by grind)) hlip.1,
              CReal.le_trans hlip.2 (by
                rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff 0 _).mpr hqtbNn)⟩
          · simp [magMulOpt, hqe0, magLe] at htb
      | some qem =>
        have hqemGe : b.mid.abs + b.rad ≤ qem := hem b rfl
        have hqemNz : qem ≠ 0 := by grind
        cases vexpm1 with
        | none => simp [magMulOpt, hqemNz, magLe] at htb
        | some qe =>
          simp only [magMulOpt, magLe] at htb
          have hlip := cExp_lipschitz_rel hradNn (hexpm1 qe rfl) hxy
          have hexpLe : cExp x0 ≤ CReal.ofRat qem := by
            have h1 : b.mid + b.rad ≤ qem := by
              clear htb hlip hexpm1 hxy; unfold Rat.abs at hqemGe; split at hqemGe <;> grind
            exact CReal.le_trans hsum.2 ((CReal.ofRat_le_iff _ _).mpr h1)
          have hqeNn : 0 ≤ qe := by
            have h1 : (0 : CReal) ≤ cExp (CReal.ofRat rad) - 1 := by
              have hrad0' : (0 : CReal) ≤ CReal.ofRat rad := by
                rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff 0 _).mpr hradNn
              have := one_add_le_cExp_of_nonneg_staged hrad0'; grind
            have h2 := CReal.le_trans h1 (hexpm1 qe rfl)
            rw [← CReal.ofRat_zero] at h2; exact (CReal.ofRat_le_iff 0 qe).mp h2
          have hprod : cExp x0 * CReal.ofRat qe ≤ CReal.ofRat qtb := by
            have hqe0' : (0 : CReal) ≤ CReal.ofRat qe := by
              rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff 0 _).mpr hqeNn
            have h1 := CReal.mul_le_mul_of_nonneg_right hexpLe hqe0'
            rw [← CReal.ofRat_mul] at h1
            exact CReal.le_trans h1 ((CReal.ofRat_le_iff _ _).mpr htb)
          exact ⟨CReal.le_trans (by rw [CReal.ofRat_neg]; exact CReal.neg_le_neg hprod) hlip.1,
            CReal.le_trans hlip.2 hprod⟩)
    rwa [arbTrans_creal_add_sub] at h
private theorem arb_mag_expm1_pow3_bound {rm re : BitVec 64} {q : Rat}
    (hwf : MagWord.Wf rm re) (hval : MagWord.val rm re = some q)
    (hmNz : rm ≠ 0#64) (hfin : rm ≠ magInfMan) (hrePos : 0 < re.toInt) (hreLe : re.toInt ≤ 30) :
    let sh : BitVec 64 := 30#64 - re
    let c : BitVec 64 := (rm >>> (sh.toNat % 64)) + 1#64
    q ≤ (c.toNat : Rat) := by
  dsimp only
  have hnb := magWord_wf_normal_e hwf hmNz hfin
  have hshN : (30#64 - re).toNat = 30 - re.toInt.toNat := by
    have h30 : (30#64 : BitVec 64).toInt = 30 := by decide
    have hi := bv64_toInt_sub_small (a := 30#64) (c := re)
      (by rw [h30]; omega) (by rw [h30]; omega)
    rw [h30] at hi
    have := (30#64 - re).toInt_eq_toNat_cond; omega
  have hshrN : (rm >>> ((30#64 - re).toNat % 64)).toNat = rm.toNat / 2 ^ (30 - re.toInt.toNat) := by
    rw [hshN, Nat.mod_eq_of_lt (by omega), bv64_shr_toNat_eq]
  have hcN : ((rm >>> ((30#64 - re).toNat % 64)) + 1#64).toNat =
      rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1 := by
    rw [BitVec.toNat_add, hshrN, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by
        unfold magLimbTop at hnb
        have := Nat.div_le_self rm.toNat (2 ^ (30 - re.toInt.toNat)); omega)]
  have hqEq : q = dyadicVal (rm.toNat : Int) (re.toInt - 30) := by
    have hv := magWord_val_normal_e (exp := re) hmNz hfin; rw [hval] at hv
    exact Option.some.inj hv
  rw [hqEq, hcN, dyadicVal_eq_mul_zpow]
  have hdivNat : rm.toNat ≤
      (rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1) * 2 ^ (30 - re.toInt.toNat) := by
    have h1 := Nat.div_add_mod rm.toNat (2 ^ (30 - re.toInt.toNat))
    have h2 := Nat.mod_lt rm.toNat (Nat.two_pow_pos (30 - re.toInt.toNat))
    have h3 := Nat.add_mul (rm.toNat / 2 ^ (30 - re.toInt.toNat)) 1 (2 ^ (30 - re.toInt.toNat))
    have h4 := Nat.mul_comm (2 ^ (30 - re.toInt.toNat)) (rm.toNat / 2 ^ (30 - re.toInt.toNat))
    omega
  have hdivRat : ((rm.toNat : Int) : Rat) ≤
      ((rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1 : Nat) : Rat) *
        ((2 ^ (30 - re.toInt.toNat) : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.mpr hdivNat
    rw [Rat.intCast_natCast]; simpa [Rat.natCast_mul] using this
  have hmul := Rat.mul_le_mul_of_nonneg_right hdivRat
    (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := re.toInt - 30)))
  have hcancel : ((2 ^ (30 - re.toInt.toNat) : Nat) : Rat) * (2 : Rat) ^ (re.toInt - 30) = 1 := by
    rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast,
      ← Rat.zpow_add (by decide),
      show ((30 - re.toInt.toNat : Nat) : Int) + (re.toInt - 30) = 0 by omega]
    rfl
  rw [Rat.mul_assoc, hcancel, Rat.mul_one] at hmul; exact hmul
private theorem expUnpackArb_to_slot {st : PoolState} {p : BitVec 64} {mv : ArfVal}
    {rv : Option Rat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ P) m) : (ArbSlot p ⋆ P) m := by
  have h := toArfSlotE (by framecalc using hm : (ArfAt st p mv ⋆ _) m)
  have h := toMagSlotE (by framecalc using h : (MagAt (p + 24#64) rv ⋆ _) m)
  exact arb_slot_pack (by framecalc using h : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ _) m)
private theorem expSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      MagSlot (mw + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
      ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ P) m') :
    (region mw 80 ⋆ region w 320 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 5 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc]; framecalc using hm' :
      (arbTrans_magSlots mw 5 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 8 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 8 ⋆ _) m')
  framecalc using h2
private abbrev ExpPost (Q : Post [i64]) (ctx poolPtr scrPtr res x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      (∀ r : CReal, ArbVal.contains r (.ball bx) → True → vres.contains (cExp r)) →
      (false = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) → True) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')

public section

/-! ## 1. `arb_mag_expm1_upper_wp` (`40`) -/

theorem arb_mag_expm1_upper_wp (Γ : Env)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hMagSetUi : Γ.Has "mag_set_ui" magSetUiSpec)
    (hMagPowUi : Γ.Has "mag_pow_ui" magPowUiSpec) :
    ∀ xs m Q X, arbMagExpm1UpperFullSpec xs m Q X →
      Func.wp Γ arb_mag_expm1_upper.body xs m Q X := by
  rintro ⟨res, r, ⟨⟩⟩ m Q X ⟨vr, R, hrr, hm, hQ⟩
  dsimp only [Func.wp, arb_mag_expm1_upper, arb_mag_expm1_upper_body]
  obtain ⟨rm, re, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrr
  wp_unfold; refine ⟨rm, hldr0, ?_⟩
  fbranch hrm0 hrmNz
  · have hvr0 : vr = some 0 := by
      rw [hrm0] at hvalR
      exact hvalR.symm.trans (by
        unfold MagWord.val; simp [show (0#64 : BitVec 64) ≠ magInfMan by decide])
    refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨R, hm, fun m1 hm1 => by
      dsimp only; wp_unfold; refine hQ (some 0) m1 (fun rq e h1 h2 => ?_)
        (fun h => by rw [hvr0] at h; cases h) hm1
      rw [hvr0] at h1; cases h1; cases h2
      rw [CReal.ofRat_zero, cExp_zero_staged, CReal.sub_self]; exact CReal.le_refl 0⟩
  refine ⟨rm, hldr0, ?_⟩
  fbranch hrmInf hrmFin
  · have hvrN : vr = none := hvalR.symm.trans ((magWord_val_is_inf_iff hwfR).mpr hrmInf)
    refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
    exact ⟨R, hm, fun m1 hm1 => by
      dsimp only; wp_unfold; exact hQ none m1 (fun _ _ _ h => by cases h) (fun _ => rfl) hm1⟩
  obtain ⟨rq, rfl⟩ : ∃ rq, vr = some rq := by
    cases hvr : vr with
    | none => exfalso; exact hrmFin ((magWord_val_is_inf_iff hwfR).mp (hvalR.trans hvr))
    | some q => exact ⟨q, rfl⟩
  have hrqNn : 0 ≤ rq := magVal_nonneg hwfR hvalR
  refine ⟨re, hldr1, ?_⟩
  fbranch hreLe0 hrePos
  · have hrqLt1 : rq < 1 := magWord_lt_one_of_exp_le_zero hwfR hrmFin (Or.inr hreLe0) hvalR
    refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
    refine ⟨rm, re, R, hldr0, hldr1, hwfR, hm, fun vres m1 hgeom hm1 => ?_⟩
    dsimp only; rw [hvalR] at hgeom; wp_unfold
    refine hQ vres m1 (fun q' e h1 h2 => ?_) (fun h => by cases h) hm1
    cases h1; subst h2
    simp only [magGeomOpt, hrqLt1, magLe] at hgeom
    have hgeom' : rq / (1 - rq) ≤ e := by
      by_cases h0 : rq = 0
      · simp only [h0, ↓reduceIte] at hgeom; rw [h0]; grind
      · simp only [h0, ↓reduceIte] at hgeom
        rw [show (1 : BitVec 64).toNat = 1 from rfl, Rat.pow_one] at hgeom; exact hgeom
    exact CReal.le_trans (cExp_ofRat_sub_one_le_geom hrqNn hrqLt1)
      ((CReal.ofRat_le_iff _ _).mpr hgeom')
  refine ⟨re, hldr1, ?_⟩
  fbranch hreGt30 hreLe30
  · refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
    exact ⟨R, hm, fun m1 hm1 => by
      dsimp only; wp_unfold; exact hQ none m1 (fun _ _ _ h => by cases h) (fun _ => rfl) hm1⟩
  refine ⟨re, hldr1, rm, hldr0, ?_⟩
  refine wp_call_spec hMagSetUi ?_; dsimp only [vals, Arg.val]
  refine ⟨R, hm, fun v3 m1 h3 _ hm1 => ?_⟩; dsimp only
  obtain ⟨m3, e3, hwf3, hval3, hld30, hld31⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm1 : (MagAt res v3 ⋆ _) m1))
  refine wp_call_spec hMagPowUi ?_; dsimp only [vals, Arg.val]
  refine ⟨m3, e3, R, hld30, hld31, hwf3,
    toMagSlotE (by framecalc using hm1 : (MagAt res v3 ⋆ _) m1),
    fun vres m2 hpow hm2 => ?_⟩
  dsimp only; rw [hval3] at hpow; wp_unfold
  refine hQ vres m2 (fun q' e h1 h2 => ?_) (fun h => by cases h) hm2
  cases h1; subst h2
  let c : BitVec 64 := (rm >>> ((30#64 - re).toNat % 64)) + 1#64
  have hrc : rq ≤ (c.toNat : Rat) := arb_mag_expm1_pow3_bound hwfR hvalR hrmNz hrmFin hrePos hreLe30
  have hcPos : c.toNat ≠ 0 := by
    dsimp only [c]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hnb := magWord_wf_normal_e hwfR hrmNz hrmFin
    have hsh : (rm >>> ((30#64 - re).toNat % 64)).toNat ≤ rm.toNat := by
      rw [bv64_shr_toNat_eq]; exact Nat.div_le_self _ _
    unfold magLimbTop at hnb; omega
  dsimp only [c] at hcPos
  have h3pow : (3 : Rat) ^ c.toNat ≤ e := by
    cases v3 with
    | none =>
      unfold magPowOpt at hpow; split at hpow
      · rename_i h0; exact absurd h0 hcPos
      · exact False.elim hpow
    | some q3 =>
      simp only [magLe] at h3
      have hpow' : q3 ^ c.toNat ≤ e := by
        unfold magPowOpt at hpow; split at hpow
        · rename_i h0; exact absurd h0 hcPos
        · exact hpow
      have h3' : (3 : Rat) ≤ q3 := by
        rw [show ((3 : BitVec 64).toNat : Rat) = (3 : Rat) by rfl] at h3; exact h3
      have hmono : (3 : Rat) ^ c.toNat ≤ q3 ^ c.toNat := by
        clear hpow hpow'; induction c.toNat with
        | zero => simp [Rat.pow_zero]
        | succ k ih =>
          rw [Rat.pow_succ, Rat.pow_succ]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (by decide))
            (Rat.mul_le_mul_of_nonneg_left h3' (Rat.pow_nonneg (by grind)))
      exact Rat.le_trans hmono hpow'
  exact CReal.le_trans (cExp_ofRat_sub_one_le_pow3 hrqNn hrc) ((CReal.ofRat_le_iff _ _).mpr h3pow)

end

/-! ## 2. `arb_exp_wp` (`41`) Private Helpers -/

private theorem wp_arb_exp_rel_widen {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {poolPtr sumPtr radPtr emHiPtr expm1Ptr tbPtr : BitVec 64}
    {vsum : ArbVal} {vr : Option Rat} {x0 y0 : CReal} {R : Mem 64 → Prop} {m : Mem 64}
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hExpm1 : Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hwf : st.Wf) (hsum : vsum.contains (cExp x0))
    (hxy : ∀ r : Rat, vr = some r → 0 ≤ r →
      CReal.ofRat (-r) ≤ y0 - x0 ∧ y0 - x0 ≤ CReal.ofRat r)
    (hm : (BiPool.At poolPtr st ⋆ ArbAt st sumPtr vsum ⋆ MagAt radPtr vr ⋆
      MagSlot emHiPtr ⋆ MagSlot expm1Ptr ⋆ MagSlot tbPtr ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    {k1 k2 k3 k4 : Tup Val [] → Expr Val Cont rs}
    (hk1 : ∀ m1, wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var emHiPtr, Arg.var emHiPtr, Arg.var (sumPtr + 24#64), ()) k2) m1 →
      wp Γ Q X (k1 ()) m1)
    (hk2 : ∀ m2, wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_mag_expm1_upper"
      (Arg.var expm1Ptr, Arg.var radPtr, ()) k3) m2 → wp Γ Q X (k2 ()) m2)
    (hk3 : ∀ m3, wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
      (Arg.var tbPtr, Arg.var emHiPtr, Arg.var expm1Ptr, ()) k4) m3 → wp Γ Q X (k3 ()) m3)
    (hk4 : ∀ m4, wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var (sumPtr + 24#64), Arg.var (sumPtr + 24#64), Arg.var tbPtr, ()) k) m4 →
      wp Γ Q X (k4 ()) m4)
    (hK : ∀ vsum' m', vsum'.contains (cExp y0) →
      (BiPool.At poolPtr st ⋆ ArbAt st sumPtr vsum' ⋆ MagAt radPtr vr ⋆
        MagSlot emHiPtr ⋆ MagSlot expm1Ptr ⋆ MagSlot tbPtr ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var poolPtr, Arg.var emHiPtr, Arg.var sumPtr, ()) k1) m := by
  obtain ⟨mv, rv, hrel, hrf, _⟩ :=
    ArbReads.of_arbAt (by framecalc using hm : (ArbAt st sumPtr vsum ⋆ _) m)
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, _, hwf, hrf, by framecalc using hm, fun vm m1 hmag _ hm1 => ?_⟩
  dsimp only; refine hk1 m1 ?_
  obtain ⟨_, _, hrel1, _, hrm1⟩ :=
    ArbReads.of_arbAt (by framecalc using hm1 : (ArbAt st sumPtr vsum ⋆ _) m1)
  refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm1)) hrm1
    (toMagSlotE (by framecalc using hm1 : (MagAt emHiPtr vm ⋆ _) m1))
    fun vem m2 haddM hm2 => ?_
  refine hk2 m2 ?_
  have hr2 := MagReads.of_magAt (by framecalc using hm2 : (MagAt radPtr vr ⋆ _) m2)
  obtain ⟨rm, re, hwfr, hvalr, _, _⟩ := MagReads.load_pair hr2
  refine wp_call_spec hExpm1 ?_; dsimp only [vals, Arg.val]
  refine ⟨vr, _, hr2, by framecalc using hm2, fun vexpm1 m3 hexpm1 hnoneE hm3 => ?_⟩
  dsimp only; refine hk3 m3 ?_
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm3))
    (MagReads.of_magAt (by framecalc using hm3)) (by framecalc using hm3) fun vtb m4 htb hm4 => ?_
  refine hk4 m4 ?_
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hm4))
    (by framecalc using hm4) fun vsum' m5 hadd hnone hind hm5 => ?_
  have h := toMagSlotE (by framecalc using hm5 : (MagAt emHiPtr _ ⋆ _) m5)
  have h := toMagSlotE (by framecalc using h : (MagAt expm1Ptr _ ⋆ _) m5)
  have h := toMagSlotE (by framecalc using h : (MagAt tbPtr _ ⋆ _) m5)
  refine hK vsum' m5 ?_ (by framecalc using h)
  cases vr with
  | none =>
    cases vsum with
    | indet => rw [hind rfl]; trivial
    | ball b =>
      have hsumPos : (0 : CReal) < cExp x0 := cExp_pos x0
      have hbmPos : 0 < b.mid.abs + b.rad := Classical.byContradiction fun hle => by
        have h0 : b.mid = 0 ∧ b.rad = 0 := by
          have := b.rad_nonneg; unfold Rat.abs at hle; split at hle <;> grind
        have := ArbVal.isZero_eq_zero rfl h0.1 h0.2 hsum; grind
      have hveN : vexpm1 = none := hnoneE rfl
      subst hveN
      have htbN : vtb = none := by
        obtain ⟨rfl, _⟩ := hrel; obtain ⟨_, rfl⟩ := hrel1
        have h1 := magLe_add_trans_e hmag haddM
        cases vem with
        | none => cases vtb <;> simp [magMulOpt, magLe] at htb ⊢
        | some qem =>
          simp only [ArfVal.absMagOpt, magAddOpt, magLe] at h1
          have hqemNz : qem ≠ 0 := by grind
          cases vtb <;> simp [magMulOpt, hqemNz, magLe] at htb ⊢
      rw [hnone htbN]; trivial
  | some qr =>
    have hqrNn : 0 ≤ qr := magVal_nonneg hwfr hvalr
    refine exp_rel_widen hsum hqrNn (hxy qr rfl hqrNn) (fun b hb => ?_) (hexpm1 qr · rfl) htb
      hadd hnone hind
    subst hb; obtain ⟨rfl, _⟩ := hrel; obtain ⟨_, rfl⟩ := hrel1
    have h1 := magLe_add_trans_e hmag haddM
    simp only [ArfVal.absMagOpt, magAddOpt] at h1; exact h1
private abbrev ExpKRedPost (ctx poolPtr scrPtr w res x : BitVec 64) (st : PoolState)
    (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) (k ok1 : BitVec 64) (mA : Mem 64) : Prop :=
  ∃ (st1 : PoolState) (vr : ArbVal),
    st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
    (ok1 = 1#64 → vr.contains (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2)) ∧
    ((if ok1 = 1#64 then
        ArbAt st1 (w + 160#64) vr ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA
private theorem exp_k_reduce_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vam : Option Rat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hOne : Γ.Has "arb_one" arbOneSpec) (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hGetFloor : Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hcap2 : scrCap - 400 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 400#64).toNat)
    (hfit2 : (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64) (hwf : st.Wf)
    (hm5 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ MagAt scrPtr vam ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
      ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m5)
    {Jk : Cont [i64, i64]}
    (hJk : ∀ k ok1 mA, ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R k ok1 mA →
      Jk (k, ok1, ()) mA)
    {eKRed : Expr Val Cont rs}
    {eLprec : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    {eHalf : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    {eLog2 eDiv eAdd : BitVec 64 → BitVec 64 → Tup Cont [[i64]] → Expr Val Cont rs}
    {eFloor : BitVec 64 → Tup Val [i64] → Tup Cont [[i64, i64]] → Expr Val Cont rs}
    {eMulSi : BitVec 64 → BitVec 64 → Tup Val [i64] → Tup Cont [[i64]] → Expr Val Cont rs}
    {eSub : BitVec 64 → Tup Cont [[i64]] → Expr Val Cont rs}
    (heKRed : ∀ m', wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun ib =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var wp_) (Arg.var ib.1)) fun a1 =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var a1.1) (Arg.imm 20#64)) fun l0 =>
        .group (sig := [[i64]]) (fun _ => .cons (fun lp => eLprec ib lp) .nil)
          (fun Jlp =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
              (Arg.var l0.1) (Arg.imm 65536#64)) fun c =>
            Expr.jnz (Arg.var c.1) (.jump Jlp.1 (Arg.imm 65536#64, ()))
              (.jump Jlp.1 (Arg.var l0.1, ())))) .nil)
      (fun Jib =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 8#64)) fun a8 =>
        Expr.load (t := i64) (Arg.var a8.1) fun ve =>
        Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 0#32)) fun z0 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.sgt i64 Ty.bool rfl)
          (Arg.var ve) (Arg.var z0.1)) fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 8#64)) fun a8' =>
           Expr.load (t := i64) (Arg.var a8'.1) fun ve' => .jump Jib.1 (Arg.var ve', ()))
          (.jump Jib.1 (Arg.imm 0#64, ())))) m' → wp Γ Q X eKRed m')
    (heLprec : ∀ (lp ib : BitVec 64) m',
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arb_one" (Arg.var (w + 120#64), ())
        fun _ => eHalf lp ib) m' → wp Γ Q X (eLprec (ib, ()) (lp, ())) m')
    (heHalf : ∀ (lp ib : BitVec 64) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
        (Arg.var (w + 120#64), Arg.var (w + 120#64),
          Arg.var (BitVec.signExtend 64 (-1#32)), ()) fun _ =>
        .group (sig := [[i64]]) (fun _ => .cons (fun rOk =>
          .group (sig := [[i64, i64]])
            (fun _ => .cons (fun p => .jump Jk (Arg.var p.1, Arg.var p.2.1, ())) .nil)
            (fun Jk' =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var rOk.1) (Arg.imm 0#64))
                fun c => Expr.jnz (Arg.var c.1) (eFloor lp rOk Jk')
                  (.jump Jk'.1 (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)),
                    Arg.var rOk.1, ())))) .nil)
          (fun Ja => eLog2 lp ib Ja)) m' → wp Γ Q X (eHalf lp ib) m')
    (heLog2 : ∀ (lp ib : BitVec 64) (Ja : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_log2"
        (Arg.var ctx, Arg.var (w + 40#64), Arg.var lp, ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Ja.1 (Arg.imm 0#64, ())) (eDiv lp ib Ja)) m' →
      wp Γ Q X (eLog2 lp ib Ja) m')
    (heDiv : ∀ (lp ib : BitVec 64) (Ja : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var w, Arg.var (w + 40#64),
          Arg.var (ib + 64#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Ja.1 (Arg.imm 0#64, ())) (eAdd lp ib Ja)) m' →
      wp Γ Q X (eDiv lp ib Ja) m')
    (heAdd : ∀ (lp ib : BitVec 64) (Ja : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var (w + 80#64), Arg.var (w + 120#64),
          Arg.var (ib + 64#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Ja.1 (Arg.imm 0#64, ()))
            (.jump Ja.1 (Arg.imm 1#64, ()))) m' → wp Γ Q X (eAdd lp ib Ja) m')
    (heFloor : ∀ (lp okA : BitVec 64) (Jk' : Tup Cont [[i64, i64]]) m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arf_get_si_floor"
          (Arg.var v, Arg.var (w + 80#64), ()) fun rk =>
          .group (sig := [[i64]])
            (fun _ => .cons (fun r2 => .jump Jk'.1 (Arg.var rk.1, Arg.var r2.1, ())) .nil)
            (fun Jb => eMulSi lp okA rk Jb)) m') →
      wp Γ Q X (eFloor lp (okA, ()) Jk') m')
    (heMulSi : ∀ (lp okA k : BitVec 64) (Jb : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul_si"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var (w + 40#64), Arg.var k, Arg.var lp, ())
        fun r1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
          fun c => Expr.jnz (Arg.var c.1) (.jump Jb.1 (Arg.imm 0#64, ()))
            (eSub okA Jb)) m' → wp Γ Q X (eMulSi lp okA (k, ()) Jb) m')
    (heSub : ∀ (okA : BitVec 64) (Jb : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
        (Arg.var ctx, Arg.var (w + 160#64), Arg.var w, Arg.var (w + 80#64), Arg.var wp_, ())
        fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Jb.1 (Arg.imm 0#64, ()))
            (.jump Jb.1 (Arg.var okA, ()))) m' → wp Γ Q X (eSub okA Jb) m') :
    wp Γ Q X eKRed m5 := by
  refine heKRed m5 ?_
  obtain ⟨_, amE5, _, _, _, hld51⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm5 : (MagAt scrPtr vam ⋆ _) m5))
  fjoin_vars (inv := fun ib m6 => m5 = m6); rotate_left
  · wp_unfold; refine ⟨amE5, hld51, ?_⟩; fbranch hePos heLe
    · refine ⟨amE5, hld51, ?_⟩; exact hJ _ m5 rfl
    · exact hJ _ m5 rfl
  rintro rfl
  wp_unfold
  fjoin_vars (inv := fun lprec m6 => m5 = m6 ∧ lprec.toNat ≤ 2 ^ 27); rotate_left
  · wp_unfold; fbranch hgt hle
    · exact hJ 65536#64 m5 ⟨rfl, by decide⟩
    · have h65 : (65536#64 : BitVec 64).toNat = 65536 := by decide
      exact hJ _ m5 ⟨rfl, by omega⟩
  rintro ⟨rfl, hlprecLe⟩
  refine heLprec lprec ib m5 ?_
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm5, fun m6 hm6 => ?_⟩; dsimp only
  refine heHalf lprec ib m6 ?_
  have hmU3 := arbUnaryPre_of_eq (by framecalc using hm6 : (ArbAt st (w + 120#64) _ ⋆ _) m6)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball (RatBall.point 1), _, hwf, hmU3, fun vhalf m7 _ _ _ hm7 => ?_⟩
  dsimp only
  have h := restEqE (by framecalc using hm7 : (ArbUnaryRest st (w + 120#64) _ _ ⋆ _) m7)
  have hm7m := toMagSlotE (by framecalc using h : (MagAt scrPtr _ ⋆ _) m7)
  refine wp_join_vars1 (fun okA m8 => ∃ (stA : PoolState) (vln2 vq : ArbVal),
      stA.Wf ∧ st.Extends stA ∧ (okA = 0#64 ∨ okA = 1#64) ∧ (okA = 1#64 → vln2.contains cLog2) ∧
      ((if okA = 1#64 then
          ArbAt stA w (.ball (RatBall.point bx.mid)) ⋆ ArbAt stA (w + 40#64) vln2 ⋆
          ArbAt stA (w + 80#64) vq ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
          ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64)
        else region scrPtr 80 ⋆ region w 320) ⋆
        ArbCtxPtrs ctx poolPtr stA (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stA res x (.ball bx) ⋆ R) m8) ?_ ?_; rotate_left
  · intro Ja hJa
    have hFailA : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
        (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
          MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
          ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
          ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
        wp Γ Q X (.jump Ja (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
      wp_unfold; exact hJa 0#64 mF ⟨stF, .indet, .indet, hwfF, hExtF, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
          have hc := expSlots_to_region scrPtr w mF (by framecalc using hmF); framecalc using hc⟩
    refine heLog2 lprec ib (Ja, ()) m7 ?_; refine wp_call_spec hLog2 ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, st, scrCap - 400, _, hwf, hlprecLe,
      by framecalc using hm7m, fun okA1 stA1 vln2 m8a _ hwfA1 hExtA1 => ?_⟩
    constructor
    · intro h1 hl2 hm8a; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := monoArbE hExtA1 (by framecalc using hm8a : (ArbAt st w _ ⋆ _) m8a)
      have h := monoArbE hExtA1 (by framecalc using h : (ArbAt st (w + 120#64) _ ⋆ _) m8a)
      have hm8ar := monoRestE hExtA1 (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m8a)
      have hw20 : w + 80#64 ≠ w := arbSlot_ne_arbAt_e
        (by framecalc using hm8ar : (ArbSlot (w + 80#64) ⋆ ArbAt stA1 w _ ⋆ _) m8a)
      have hw21 : w + 80#64 ≠ w + 40#64 := arbSlot_ne_arbAt_e
        (by framecalc using hm8ar : (ArbSlot (w + 80#64) ⋆ ArbAt stA1 (w + 40#64) vln2 ⋆ _) m8a)
      have hw01 : w ≠ w + 40#64 := arbAt_ne_arbAt_e
        (by framecalc using hm8ar : (ArbAt stA1 w _ ⋆ ArbAt stA1 (w + 40#64) vln2 ⋆ _) m8a)
      have hmDiv : (ArbBinPre stA1 (w + 80#64) w (w + 40#64) (.ball (RatBall.point bx.mid)) vln2 ⋆
          ArbCtxPtrs ctx poolPtr stA1 (scrPtr + 400#64) (scrCap - 400) ⋆
          ArbAt stA1 (w + 120#64) vhalf ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
          ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ ArbSlot res ⋆
          ArbUnaryRest stA1 res x (.ball bx) ⋆ R) m8a := by
        unfold ArbBinPre; simp only [hw20, hw21, hw01, ↓reduceIte]; framecalc using hm8ar
      refine heDiv lprec ib (Ja, ()) m8a ?_; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 400#64, stA1, scrCap - 400, .ball (RatBall.point bx.mid), vln2, _,
        hwfA1, by framecalc using hmDiv, fun okA2 stA2 vq1 m8b _ hwfA2 hExtA2 => ?_⟩
      have hExtA12 := PoolState.Extends.trans hExtA1 hExtA2
      constructor
      · intro h1 _ _ hm8b; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := binDisjE hw20 hw21 hw01
          (by framecalc using hm8b : (ArbBinRest stA2 (w + 80#64) w (w + 40#64) _ _ ⋆ _) m8b)
        have h := monoArbE hExtA2 (by framecalc using h : (ArbAt stA1 (w + 120#64) _ ⋆ _) m8b)
        have hm8br := monoRestE hExtA2 (by framecalc using h : (ArbUnaryRest stA1 res x _ ⋆ _) m8b)
        have hw23 : w + 80#64 ≠ w + 120#64 := arbAt_ne_arbAt_e (by framecalc using hm8br :
          (ArbAt stA2 (w + 80#64) _ ⋆ ArbAt stA2 (w + 120#64) _ ⋆ _) m8b)
        have hmAdd : (ArbBinPre stA2 (w + 80#64) (w + 80#64) (w + 120#64) vq1 vhalf ⋆
            ArbCtxPtrs ctx poolPtr stA2 (scrPtr + 400#64) (scrCap - 400) ⋆
            ArbAt stA2 w (.ball (RatBall.point bx.mid)) ⋆ ArbAt stA2 (w + 40#64) vln2 ⋆
            MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
            MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot (w + 160#64) ⋆
            ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ ArbSlot res ⋆
            ArbUnaryRest stA2 res x (.ball bx) ⋆ R) m8b := by
          unfold ArbBinPre; simp only [↓reduceIte, hw23]; framecalc using hm8br
        refine heAdd lprec ib (Ja, ()) m8b ?_
        refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 400#64, stA2, scrCap - 400, vq1, vhalf, _, hwfA2,
          by framecalc using hmAdd, fun okA stA vq m8 _ hwfA hExtA => ?_⟩
        have hExtAll := PoolState.Extends.trans hExtA12 hExtA
        constructor
        · intro h1 _ _ hm8; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
          have h := binLeftE hw23 (by framecalc using hm8 :
            (ArbBinRest stA (w + 80#64) (w + 80#64) (w + 120#64) vq1 vhalf ⋆ _) m8)
          have h := monoArbE hExtA (by framecalc using h : (ArbAt stA2 w _ ⋆ _) m8)
          have h := monoArbE hExtA (by framecalc using h : (ArbAt stA2 (w + 40#64) _ ⋆ _) m8)
          have h := monoRestE hExtA (by framecalc using h : (ArbUnaryRest stA2 res x _ ⋆ _) m8)
          have h := toArbSlotE (by framecalc using h : (ArbAt stA (w + 120#64) _ ⋆ _) m8)
          wp_unfold; exact hJa 1#64 m8 ⟨stA, vln2, vq, hwfA, hExtAll, Or.inr rfl, fun _ => hl2,
            by simp only [↓reduceIte]; framecalc using h⟩
        · intro h0 hm8; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
          have h := binLeftE hw23 (by framecalc using hm8 :
            (ArbBinRest stA (w + 80#64) (w + 80#64) (w + 120#64) vq1 vhalf ⋆ _) m8)
          have h := monoRestE hExtA (by framecalc using h : (ArbUnaryRest stA2 res x _ ⋆ _) m8)
          have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m8)
          have h := toArbSlotE (by framecalc using h : (ArbAt stA2 w _ ⋆ _) m8)
          have h := toArbSlotE (by framecalc using h : (ArbAt stA2 (w + 40#64) _ ⋆ _) m8)
          have h := toArbSlotE (by framecalc using h : (ArbAt stA (w + 120#64) _ ⋆ _) m8)
          exact hFailA stA m8 hwfA hExtAll (by framecalc using h)
      · intro h0 hm8b; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := binDisjE hw20 hw21 hw01
          (by framecalc using hm8b : (ArbBinRest stA2 (w + 80#64) w (w + 40#64) _ _ ⋆ _) m8b)
        have h := monoRestE hExtA2 (by framecalc using h : (ArbUnaryRest stA1 res x _ ⋆ _) m8b)
        have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m8b)
        have h := toArbSlotE (by framecalc using h : (ArbAt stA2 w _ ⋆ _) m8b)
        have h := toArbSlotE (by framecalc using h : (ArbAt stA2 (w + 40#64) _ ⋆ _) m8b)
        have h := toArbSlotE (by framecalc using h : (ArbAt stA1 (w + 120#64) _ ⋆ _) m8b)
        exact hFailA stA2 m8b hwfA2 hExtA12 (by framecalc using h)
    · intro h0 hm8a; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := monoRestE hExtA1 (by framecalc using hm8a : (ArbUnaryRest st res x _ ⋆ _) m8a)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m8a)
      have h := toArbSlotE (by framecalc using h : (ArbAt st w _ ⋆ _) m8a)
      have h := toArbSlotE (by framecalc using h : (ArbAt st (w + 120#64) _ ⋆ _) m8a)
      exact hFailA stA1 m8a hwfA1 hExtA1 (by framecalc using h)
  intro _ okA m8 ⟨stA, vln2, vq, hwfA, hExtA, hokA01, hvln2, hm8⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars2 (ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R)
    (fun _ k ok1 mA hP => by dsimp only [Blocks.get_here]; wp_unfold; exact hJk k ok1 mA hP) ?_
  intro Jk' hJk'
  fbranch hokANz hokA0; rotate_left
  · change okA = 0#64 at hokA0; subst hokA0
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hm8
    wp_unfold; exact hJk' _ 0#64 m8 ⟨stA, .indet, hwfA, hExtA, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm8⟩
  have hokA1 : okA = 1#64 := hokA01.resolve_left hokANz; subst hokA1; simp only [↓reduceIte] at hm8
  obtain ⟨_, _, _, hm8U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm8 : (ArbCtxPtrs ctx poolPtr stA (scrPtr + 400#64) (scrCap - 400) ⋆ _) m8)
  obtain ⟨mvq, _, _, hrfq, _⟩ :=
    ArbReads.of_arbAt (by framecalc using hm8U : (ArbAt stA (w + 80#64) vq ⋆ _) m8)
  refine heFloor lprec 1#64 (Jk', ()) m8 ⟨poolPtr, loadVal_cell64 (by framecalc using hm8U), ?_⟩
  refine wp_call_spec hGetFloor ?_; dsimp only [vals, Arg.val]
  refine ⟨stA, mvq, _, hwfA, hrfq, by framecalc using hm8U, fun k stB m9 hwfB hExtB hm9 => ?_⟩
  dsimp only
  refine wp_join_vars1 (fun ok1 => ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R k ok1)
    (fun _ ok1 mA hP => by dsimp only [Blocks.get_here]; wp_unfold; exact hJk' k ok1 mA hP) ?_
  intro Jb hJb
  have hExtAB := PoolState.Extends.trans hExtA hExtB
  have hm9C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm9 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
      BiPool.At poolPtr stB ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) m9)
  have h := monoArbE hExtB (by framecalc using hm9C : (ArbAt stA w _ ⋆ _) m9)
  have h := monoArbE hExtB (by framecalc using h : (ArbAt stA (w + 40#64) _ ⋆ _) m9)
  have h := toArbSlotE (by framecalc using h : (ArbAt stA (w + 80#64) _ ⋆ _) m9)
  have hm9r := monoRestE hExtB (by framecalc using h : (ArbUnaryRest stA res x _ ⋆ _) m9)
  have hw21 : w + 80#64 ≠ w + 40#64 := arbSlot_ne_arbAt_e
    (by framecalc using hm9r : (ArbSlot (w + 80#64) ⋆ ArbAt stB (w + 40#64) vln2 ⋆ _) m9)
  have hmUM := arbUnaryPre_of_disj hw21
    (by framecalc using hm9r : (ArbSlot (w + 80#64) ⋆ ArbAt stB (w + 40#64) vln2 ⋆ _) m9)
  have hFailB : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
        ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Jb (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJb 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := expSlots_to_region scrPtr w mF (by framecalc using hmF); framecalc using hc⟩
  refine heMulSi lprec 1#64 k (Jb, ()) m9 ?_
  refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, stB, scrCap - 400, vln2, _, hwfB,
    by framecalc using hmUM, fun okB1 stB1 vkln2 m10 _ hwfB1 hExtB1 => ?_⟩
  have hExtB1' := PoolState.Extends.trans hExtAB hExtB1
  constructor
  · intro h1 hmulK hm10; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := restDisjE hw21
      (by framecalc using hm10 : (ArbUnaryRest stB1 (w + 80#64) (w + 40#64) vln2 ⋆ _) m10)
    have h := monoArbE hExtB1 (by framecalc using h : (ArbAt stB w _ ⋆ _) m10)
    have hm10r := monoRestE hExtB1 (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) m10)
    have hw40 : w + 160#64 ≠ w := arbSlot_ne_arbAt_e
      (by framecalc using hm10r : (ArbSlot (w + 160#64) ⋆ ArbAt stB1 w _ ⋆ _) m10)
    have hw42 : w + 160#64 ≠ w + 80#64 := arbSlot_ne_arbAt_e
      (by framecalc using hm10r : (ArbSlot (w + 160#64) ⋆ ArbAt stB1 (w + 80#64) vkln2 ⋆ _) m10)
    have hw02 : w ≠ w + 80#64 := arbAt_ne_arbAt_e
      (by framecalc using hm10r : (ArbAt stB1 w _ ⋆ ArbAt stB1 (w + 80#64) vkln2 ⋆ _) m10)
    have hmSub : (ArbBinPre stB1 (w + 160#64) w (w + 80#64) (.ball (RatBall.point bx.mid)) vkln2 ⋆
        ArbCtxPtrs ctx poolPtr stB1 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbAt stB1 (w + 40#64) vln2 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆
        ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ ArbSlot res ⋆
        ArbUnaryRest stB1 res x (.ball bx) ⋆ R) m10 := by
      unfold ArbBinPre; simp only [hw40, hw42, hw02, ↓reduceIte]; framecalc using hm10r
    refine heSub 1#64 (Jb, ()) m10 ?_; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, stB1, scrCap - 400, .ball (RatBall.point bx.mid), vkln2, _,
      hwfB1, by framecalc using hmSub, fun ok1 st1 vr m11 _ hwf1 hExt1 => ?_⟩
    have hExt1all := PoolState.Extends.trans hExtB1' hExt1
    constructor
    · intro h1 hsub _ hm11; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := binDisjE hw40 hw42 hw02
        (by framecalc using hm11 : (ArbBinRest st1 (w + 160#64) w (w + 80#64) _ _ ⋆ _) m11)
      have h := monoRestE hExt1 (by framecalc using h : (ArbUnaryRest stB1 res x _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1 w _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt stB1 (w + 40#64) _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1 (w + 80#64) _ ⋆ _) m11)
      have hkln2 : vkln2.contains (CReal.ofRat (k.toInt : Rat) * cLog2) := by
        have h' := hmulK _ (hvln2 rfl); rwa [CReal.mul_comm] at h'
      wp_unfold; exact hJb 1#64 m11 ⟨st1, vr, hwf1, hExt1all, Or.inr rfl,
        fun _ => hsub _ _ (CReal.inBall_point bx.mid) hkln2 trivial,
        by simp only [↓reduceIte]; framecalc using h⟩
    · intro h0 hm11; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := binDisjE hw40 hw42 hw02
        (by framecalc using hm11 : (ArbBinRest st1 (w + 160#64) w (w + 80#64) _ _ ⋆ _) m11)
      have h := monoRestE hExt1 (by framecalc using h : (ArbUnaryRest stB1 res x _ ⋆ _) m11)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1 w _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt stB1 (w + 40#64) _ ⋆ _) m11)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1 (w + 80#64) _ ⋆ _) m11)
      exact hFailB st1 m11 hwf1 hExt1all (by framecalc using h)
  · intro h0 hm10; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := restDisjE hw21
      (by framecalc using hm10 : (ArbUnaryRest stB1 (w + 80#64) (w + 40#64) vln2 ⋆ _) m10)
    have h := monoRestE hExtB1 (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) m10)
    have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m10)
    have h := toArbSlotE (by framecalc using h : (ArbAt stB w _ ⋆ _) m10)
    have h := toArbSlotE (by framecalc using h : (ArbAt stB1 (w + 40#64) _ ⋆ _) m10)
    exact hFailB stB1 m10 hwfB1 hExtB1' (by framecalc using h)
private abbrev ExpTaylorPost (ctx poolPtr scrPtr w res x : BitVec 64) (st1 : PoolState)
    (scrCap : Nat) (bx : RatBall) (r0Target : CReal) (R : Mem 64 → Prop)
    (sHalv ok2 : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (st2 : PoolState) (vr vsum : ArbVal) (mv : ArfVal) (rv : Option Rat),
    st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧ sHalv.toNat ≤ 16 ∧
    ArbValRelE vr mv rv ∧
    (ok2 = 1#64 → vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))) ∧
      (∀ u : Rat, mv = .finite u → vsum.contains (cExp (CReal.ofRat u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vsum = .indet)) ∧
    ((if ok2 = 1#64 then
        ArfAt st2 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st2 (w + 280#64) vsum ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB
private theorem exp_halve_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st1 : PoolState} {ctx poolPtr scrPtr w res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vr0 : ArbVal} {r0Target : CReal} {R : Mem 64 → Prop} {mA : Mem 64}
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hcap2 : scrCap - 400 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 400#64).toNat)
    (hfit2 : (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hwf1 : st1.Wf) (hvr0In : vr0.contains r0Target)
    (hmA : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbAt st1 (w + 160#64) vr0 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
      MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA)
    {eHlv : Expr Val Cont rs} {eAfter : Tup Val [i64] → Expr Val Cont rs}
    (heHlv : ∀ m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
          (Arg.var v, Arg.var scrPtr, Arg.var (w + 160#64), ()) fun _ =>
          .group (sig := [[i64]])
            (fun L => .cons (fun vs =>
              .group (sig := [[]])
                (fun _ => .cons (fun _ => eAfter vs) .nil)
                (fun Jex =>
                  Expr.load (t := i64) (Arg.var scrPtr) fun vm =>
                  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var vm) (Arg.imm 0#64))
                    fun c1 => Expr.jnz (Arg.var c1.1)
                      (Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 8#64)) fun ae =>
                       Expr.load (t := i64) (Arg.var ae.1) fun ve =>
                       Expr.let_ (op1 (OpCode.neg i32) (Arg.imm 4#32)) fun n4 =>
                       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.var n4.1)) fun s4 =>
                       Expr.let_ (op2 (OpCode.cmp CmpOp.sgt i64 Ty.bool rfl)
                         (Arg.var ve) (Arg.var s4.1)) fun c2 =>
                       Expr.jnz (Arg.var c2.1)
                         (Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                           (Arg.var vs.1) (Arg.imm 16#64)) fun c3 =>
                          Expr.jnz (Arg.var c3.1)
                            (Expr.let_ (op1 (OpCode.neg i32) (Arg.imm 1#32)) fun n1 =>
                             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.var n1.1)) fun s1 =>
                             Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
                               (Arg.var (w + 160#64), Arg.var (w + 160#64),
                                 Arg.var s1.1, ()) fun _ =>
                              Expr.load (t := i64) (Arg.var ctx) fun vp =>
                              Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
                                (Arg.var vp, Arg.var scrPtr, Arg.var (w + 160#64), ()) fun _ =>
                                Expr.let_ (op2 (OpCode.add i64) (Arg.var vs.1) (Arg.imm 1#64))
                                  fun sn => .jump L.1 (Arg.var sn.1, ()))
                            (.jump Jex.1 ()))
                         (.jump Jex.1 ()))
                      (.jump Jex.1 ()))) .nil)
            (fun L => .jump L.1 (Arg.imm 0#64, ()))) m') → wp Γ Q X eHlv m')
    (hAfter : ∀ (sHalv : BitVec 64) (mH : Mem 64) (vr : ArbVal) (mv : ArfVal) (rv vam : Option Rat),
      sHalv.toNat ≤ 16 → ArbValRelE vr mv rv →
      vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))) →
      magLe mv.absMagOpt vam →
      (∀ q : Rat, mv = .finite q → vam = none → dyadicVal 1 (magExpBound - 1) ≤ q.abs) →
      (ArfAt st1 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ MagAt scrPtr vam ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mH →
      wp Γ Q X (eAfter (sHalv, ())) mH) :
    wp Γ Q X eHlv mA := by
  obtain ⟨_, _, _, hmAU⟩ := arbCtxPtrs_unpack
    (by framecalc using hmA : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆ _) mA)
  obtain ⟨mv0, rv0, hrel0, hmAu⟩ :=
    arb_at_unpack (by framecalc using hmAU : (ArbAt st1 (w + 160#64) vr0 ⋆ _) mA)
  refine heHlv mA ⟨poolPtr, loadVal_cell64 (by framecalc using hmAu), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, mv0, _, hwf1, ArfReads.of_arfAt (by framecalc using hmAu), by framecalc using hmAu,
    fun vam0 mA1 hmag0 hovf0 hmA1 => ?_⟩; dsimp only
  have hmA1C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmA1 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
      BiPool.At poolPtr st1 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mA1)
  let HInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun meas vs ml =>
    meas = 16 - vs.1.toNat ∧ vs.1.toNat ≤ 16 ∧
    ∃ (vr : ArbVal) (mv : ArfVal) (rv vam : Option Rat), ArbValRelE vr mv rv ∧
      vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(vs.1.toNat : Int)))) ∧
      magLe mv.absMagOpt vam ∧
      (∀ q : Rat, mv = .finite q → vam = none → dyadicVal 1 (magExpBound - 1) ≤ q.abs) ∧
      (ArfAt st1 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ MagAt scrPtr vam ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) ml
  refine wp_loop_group HInv ?_ ?_
  · rintro _ _ ⟨sh, ⟨⟩⟩ ml hBack ⟨rfl, hshLe, vr, mv, rv, vam, hrel, hvrIn, hmag, hovf, hml⟩
    dsimp only [Blocks.get_here] at hshLe hvrIn hBack ⊢
    obtain ⟨amM, amE, _, _, hld0, hld1⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hml : (MagAt scrPtr vam ⋆ _) ml))
    refine wp_join0_same True
      (fun _ _ => by
        dsimp only [Blocks.get_here]
        exact hAfter sh ml vr mv rv vam hshLe hrel hvrIn hmag hovf hml) ?_
    intro _ hJex; wp_unfold
    refine ⟨amM, hld0, ?_⟩; fbranch hmNz hm0; rotate_left; · exact hJex trivial
    refine ⟨amE, hld1, ?_⟩; fbranch heGt heLe; rotate_left; · exact hJex trivial
    fbranch hshLt hshGe; rotate_left; · exact hJex trivial
    have hmlA := arb_at_pack hrel (by framecalc using hml :
      (ArfAt st1 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ _) ml)
    have hmU := arbUnaryPre_of_eq (by framecalc using hmlA : (ArbAt st1 (w + 160#64) vr ⋆ _) ml)
    refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vr, _, hwf1, hmU, fun vr' mL1 hsc _ _ hmL1 => ?_⟩; dsimp only
    have hmL1u' := restEqE (by framecalc using hmL1 : (ArbUnaryRest st1 (w + 160#64) _ vr ⋆ _) mL1)
    obtain ⟨mv', rv', hrel', hmL1u⟩ :=
      arb_at_unpack (by framecalc using hmL1u' : (ArbAt st1 (w + 160#64) vr' ⋆ _) mL1)
    obtain ⟨_, _, _, hmL1U⟩ := arbCtxPtrs_unpack (by framecalc using hmL1u :
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL1)
    have hmL1s := toMagSlotE (by framecalc using hmL1U : (MagAt scrPtr _ ⋆ _) mL1)
    wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmL1s), ?_⟩
    refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, mv', _, hwf1, ArfReads.of_arfAt (by framecalc using hmL1s),
      by framecalc using hmL1s, fun vam' mL2 hmag' hovf' hmL2 => ?_⟩; dsimp only
    have hmL2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmL2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL2)
    have hsh1 : (sh + 1#64).toNat = sh.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    wp_unfold; refine hBack (16 - (sh + 1#64).toNat) (sh + 1#64, ()) mL2
      (by rw [hsh1]; omega)
      ⟨rfl, by dsimp only; omega, vr', mv', rv', vam', by cases vr' <;> exact hrel', ?_,
        hmag', hovf', by framecalc using hmL2C⟩
    have h := hsc _ hvrIn
    have hneg1 : (BitVec.signExtend 64 (-1#32)).toInt = -1 := by decide
    dsimp only at h ⊢
    rw [CReal.mul_assoc, ← CReal.ofRat_mul, hneg1, dyadicVal_mul, Int.mul_one,
      show -(sh.toNat : Int) + -1 = -((sh + 1#64).toNat : Int) by omega] at h
    exact h
  · intro _ hL; wp_unfold
    refine hL 16 (0#64, ()) mA1 ⟨by decide, by decide, vr0, mv0, rv0, vam0,
      by cases vr0 <;> exact hrel0,
      by simpa [dyadicVal_one_zero, CReal.ofRat_one, CReal.mul_one] using hvr0In,
      hmag0, hovf0, by framecalc using hmA1C⟩
private abbrev ExpTaylorLoop (ctx poolPtr scrPtr w res x maxJ : BitVec 64) (st1 : PoolState)
    (scrCap : Nat) (bx : RatBall) (mv : ArfVal) (rv : Option Rat) (vu : ArbVal)
    (R : Mem 64 → Prop) (meas : Nat) (vs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  ∃ (stL : PoolState) (vterm vsum : ArbVal),
    stL.Wf ∧ st1.Extends stL ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧
    1 ≤ vs.2.1.toNat ∧ vs.2.1.toNat ≤ maxJ.toNat + 1 ∧ meas = maxJ.toNat + 1 - vs.2.1.toNat ∧
    (vs.1 = 1#64 →
      (∀ u : Rat, mv = .finite u →
        vterm.contains (CReal.ofRat (u ^ (vs.2.1.toNat - 1) / (natFact (vs.2.1.toNat - 1) : Rat))) ∧
        vsum.contains (CReal.ofRat (expPartialSum u vs.2.1.toNat))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vterm.contains 1)) ∧
    ((if vs.1 = 1#64 then
        ArfAt stL (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt stL (w + 200#64) vu ⋆ ArbAt stL (w + 240#64) vterm ⋆ ArbAt stL (w + 280#64) vsum ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆
        ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml
private theorem exp_taylor_iter_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st1 stL : PoolState} {ctx poolPtr scrPtr w res x prec wp_ sHalv j maxJ stopExp : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vr vu vterm vsum : ArbVal} {mv : ArfVal} {rv : Option Rat}
    {r0Target : CReal} {R : Mem 64 → Prop} {ml : Mem 64}
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hprec : prec.toNat ≤ 2 ^ 28) (hcap2 : scrCap - 400 < 2 ^ 58)
    (hpos2 : 0 < (scrPtr + 400#64).toNat)
    (hfit2 : (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hshLe : sHalv.toNat ≤ 16) (hmaxJN : maxJ.toNat = prec.toNat + 96)
    (hstopNeg : stopExp.toInt < 0) (hwfL : stL.Wf) (hExtL : st1.Extends stL)
    (hj1 : 1 ≤ j.toNat) (hjLe : j.toNat ≤ maxJ.toNat + 1)
    (hrel : ArbValRelE vr mv rv) (hrelU : ArbValRelE vu mv (some 0))
    (hvrIn : vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))))
    (hmvSmallOrHuge : ∀ u : Rat, mv = .finite u →
      u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs)
    (hinvL : (∀ u : Rat, mv = .finite u →
        vterm.contains (CReal.ofRat (u ^ (j.toNat - 1) / (natFact (j.toNat - 1) : Rat))) ∧
        vsum.contains (CReal.ofRat (expPartialSum u j.toNat))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vterm.contains 1))
    (hml : (ArfAt stL (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
      ArbAt stL (w + 200#64) vu ⋆ ArbAt stL (w + 240#64) vterm ⋆ ArbAt stL (w + 280#64) vsum ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml)
    {Jbrk L : Cont [i64, i64]}
    (hJbrk : ∀ okB jB mB, ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R
      sHalv okB mB → Jbrk (okB, jB, ()) mB)
    (hBack : ∀ meas' vs ml', meas' < maxJ.toNat + 1 - j.toNat →
      ExpTaylorLoop ctx poolPtr scrPtr w res x maxJ st1 scrCap bx mv rv vu R meas' vs ml' →
      L vs ml')
    {eIter eDiv eGetMag eCheck eStop eAdd : Expr Val Cont rs}
    (heIter : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var ctx, Arg.var (w + 240#64), Arg.var (w + 240#64),
        Arg.var (w + 200#64), Arg.var wp_, ())
      fun r1 => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
        fun c1 => Expr.jnz (Arg.var c1.1) (.jump Jbrk (Arg.imm 0#64, Arg.var j, ())) eDiv) m' →
      wp Γ Q X eIter m')
    (heDiv : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
      (Arg.var ctx, Arg.var (w + 240#64), Arg.var (w + 240#64), Arg.var j, Arg.var wp_, ())
      fun r2 =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.1) (Arg.imm 0#64)) fun c2 =>
        Expr.jnz (Arg.var c2.1) (.jump Jbrk (Arg.imm 0#64, Arg.var j, ())) eGetMag) m' →
      wp Γ Q X eDiv m')
    (heGetMag : ∀ m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
          (Arg.var v, Arg.var (scrPtr + 32#64), Arg.var (w + 240#64), ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 240#64)) (Arg.imm 24#64)) fun pr =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
            (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 32#64),
              Arg.var pr.1, ()) fun _ => eCheck) m') → wp Γ Q X eGetMag m')
    (heCheck : ∀ m',
      wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eStop) .nil) fun Js =>
        Expr.load (t := i64) (Arg.var (scrPtr + 32#64)) fun vm =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var vm) (Arg.imm 0#64))
          fun c1 => Expr.jnz (Arg.var c1.1) (.jump Js.1 ())
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var (scrPtr + 32#64)) (Arg.imm 8#64)) fun ae =>
             Expr.load (t := i64) (Arg.var ae.1) fun ve =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.sle i64 Ty.bool rfl)
               (Arg.var ve) (Arg.var stopExp)) fun c2 =>
             Expr.jnz (Arg.var c2.1) (.jump Js.1 ())
               (Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
                 (Arg.var j) (Arg.var maxJ)) fun c3 =>
                Expr.jnz (Arg.var c3.1) (.jump Js.1 ()) eAdd))) m' → wp Γ Q X eCheck m')
    (heStop : ∀ m',
      wp Γ Q X (Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1#32)) fun s1 =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul_2exp_si"
          (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 32#64), Arg.var s1.1, ()) fun _ =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 280#64)) (Arg.imm 24#64)) fun p1 =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 280#64)) (Arg.imm 24#64)) fun p2 =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
          (Arg.var p1.1, Arg.var p2.1, Arg.var (scrPtr + 32#64), ()) fun _ =>
          .jump Jbrk (Arg.var 1#64, Arg.var j, ())) m' →
      wp Γ Q X eStop m')
    (heAdd : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 280#64), Arg.var (w + 280#64), Arg.var (w + 240#64),
          Arg.var wp_, ()) fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var j) (Arg.imm 1#64)) fun jn =>
          .jump L (Arg.var r.1, Arg.var jn.1, ())) m' → wp Γ Q X eAdd m') :
    wp Γ Q X eIter ml := by
  have hfailT : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st1.Extends stF →
      (region scrPtr 80 ⋆ region w 320 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Jbrk (Arg.imm 0#64, Arg.var j, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJbrk 0#64 j mF ⟨stF, vr, .indet, mv, rv, hwfF, hExtF, Or.inl rfl,
      hshLe, hrel, fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmF⟩
  refine heIter ml ?_
  have h65 : w + 240#64 ≠ w + 200#64 := arbAt_ne_arbAt_e
    (by framecalc using hml : (ArbAt stL (w + 240#64) vterm ⋆ ArbAt stL (w + 200#64) vu ⋆ _) ml)
  have hmMul : (ArbBinPre stL (w + 240#64) (w + 240#64) (w + 200#64) vterm vu ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 400#64) (scrCap - 400) ⋆
      ArfAt stL (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ ArbAt stL (w + 280#64) vsum ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆
      ArbUnaryRest stL res x (.ball bx) ⋆ R) ml := by
    unfold ArbBinPre; simp only [↓reduceIte, h65]; framecalc using hml
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, stL, scrCap - 400, vterm, vu, _, hwfL,
    by framecalc using hmMul, fun ok1a st1a vterm1 mL1 _ hwf1a hExt1a => ?_⟩
  constructor
  · intro h1 hmulT _ hmL1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := binLeftE h65 (by framecalc using hmL1 :
      (ArbBinRest st1a (w + 240#64) (w + 240#64) (w + 200#64) vterm vu ⋆ _) mL1)
    have h := monoArfE hExt1a (by framecalc using h : (ArfAt stL (w + 160#64) _ ⋆ _) mL1)
    have h := monoArbE hExt1a (by framecalc using h : (ArbAt stL (w + 280#64) _ ⋆ _) mL1)
    have hmL1r := monoRestE hExt1a (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have hmUD := arbUnaryPre_of_eq (by framecalc using hmL1r : (ArbAt st1a (w + 240#64) _ ⋆ _) mL1)
    refine heDiv mL1 ?_; refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, st1a, scrCap - 400, vterm1, _, hwf1a,
      by framecalc using hmUD, fun ok1b st1b vterm2 mL2 _ hwf1b hExt1b => ?_⟩
    have hExtL2 := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1a hExt1b)
    constructor
    · intro h1 hdivT hmL2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := restEqE (by framecalc using hmL2 : (ArbUnaryRest st1b (w + 240#64) _ _ ⋆ _) mL2)
      have h := monoArfE hExt1b (by framecalc using h : (ArfAt st1a (w + 160#64) _ ⋆ _) mL2)
      have h := monoArbE hExt1b (by framecalc using h : (ArbAt st1a (w + 200#64) _ ⋆ _) mL2)
      have h := monoArbE hExt1b (by framecalc using h : (ArbAt st1a (w + 280#64) _ ⋆ _) mL2)
      have hmL2r := monoRestE hExt1b (by framecalc using h : (ArbUnaryRest st1a res x _ ⋆ _) mL2)
      have hjI : j.toInt = (j.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
      have ht2Fin : ∀ u : Rat, mv = .finite u →
          vterm2.contains (CReal.ofRat (u ^ j.toNat / (natFact j.toNat : Rat))) := fun u hmu => by
        have hvu : vu.contains (CReal.ofRat u) := by
          cases vu with | indet => trivial | ball bu =>
            obtain ⟨h1', h2'⟩ := hrelU; rw [hmu] at h1'
            have hbu := (ArfVal.finite.inj h1').symm
            have hbr := (Option.some.inj h2').symm
            dsimp only [ArbVal.contains, CReal.inBall]; rw [hbu, hbr]
            rw [show u - 0 = u by grind, Rat.add_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩
        have h1' := hmulT _ _ (hinvL.1 u hmu).1 hvu trivial; dsimp only at h1'
        have h2' := hdivT _ h1' (by rw [hjI]; omega)
        rw [hjI, Rat.intCast_natCast, ← CReal.ofRat_mul, ← CReal.ofRat_div] at h2'
        have hstep := exp_term_step u (j.toNat - 1)
        rw [show j.toNat - 1 + 1 = j.toNat by omega] at hstep
        simpa [hstep] using h2'
      have ht2NonFin : (∀ u : Rat, mv ≠ .finite u) → vterm2 = .indet := fun hnf => by
        have hvuI : vu = .indet := by
          cases vu with | indet => rfl | ball bu => exact absurd hrelU.1 (hnf bu.mid)
        refine arbVal_eq_indet_of_all_e fun r => ?_
        have hjt : CReal.ofRat (j.toInt : Rat) ≠ 0 := by
          rw [hjI]; intro h0
          have hq : ((j.toNat : Int) : Rat) = 0 :=
            CReal.ofRat_inj.mp (h0.trans CReal.ofRat_zero.symm)
          have hpos : (0 : Rat) < ((j.toNat : Int) : Rat) := Rat.intCast_pos.mpr (by omega)
          exact Rat.ne_of_gt hpos hq
        have h1' : vterm1.contains (r * CReal.ofRat (j.toInt : Rat)) := by
          have h := hmulT 1 (r * CReal.ofRat (j.toInt : Rat)) (hinvL.2 hnf)
            (by rw [hvuI]; trivial) trivial
          dsimp only at h; rwa [CReal.one_mul] at h
        have h2' := hdivT _ h1' (by rw [hjI]; omega)
        rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hjt, CReal.mul_one] at h2'
      obtain ⟨_, _, _, hmL2U⟩ := arbCtxPtrs_unpack (by framecalc using hmL2r :
        (ArbCtxPtrs ctx poolPtr st1b (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL2)
      obtain ⟨mvt2, rvt2, hrelT2_raw, hmL2sp⟩ :=
        arb_at_unpack (by framecalc using hmL2U : (ArbAt st1b (w + 240#64) vterm2 ⋆ _) mL2)
      have hrelT2 : ArbValRelE vterm2 mvt2 rvt2 := by cases vterm2 <;> exact hrelT2_raw
      refine heGetMag mL2 ⟨poolPtr, loadVal_cell64 (by framecalc using hmL2sp), ?_⟩
      refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨st1b, mvt2, _, hwf1b, ArfReads.of_arfAt (by framecalc using hmL2sp),
        by framecalc using hmL2sp, fun vtm mL3 hmagT _ hmL3 => ?_⟩
      dsimp only; step_add
      refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hmL3))
        (MagReads.of_magAt (by framecalc using hmL3))
        (toMagSlotE (by framecalc using hmL3 : (MagAt (scrPtr + 32#64) vtm ⋆ _) mL3))
        fun vtb mL4 htbAdd hmL4 => ?_
      have hmL4p := arb_at_pack (v := vterm2) (by cases vterm2 <;> exact hrelT2)
        (by framecalc using hmL4 :
          (ArfAt st1b (w + 240#64) mvt2 ⋆ MagAt (w + 240#64 + 24#64) rvt2 ⋆ _) mL4)
      have hmL4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmL4p :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
          BiPool.At poolPtr st1b ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL4)
      obtain ⟨tbm, tbe, hwfTb, hvalTb, hldTb0, hldTb1⟩ := MagReads.load_pair
        (MagReads.of_magAt (by framecalc using hmL4C : (MagAt (scrPtr + 32#64) vtb ⋆ _) mL4))
      have hfactPos : 0 < natFact j.toNat := by
        clear hml hmMul hmL1 hmL2 hmL3 hmL4 hmL4p hmL4C hinvL
        induction j.toNat with | zero => decide | succ r ih => exact Nat.mul_pos (Nat.succ_pos r) ih
      have htbFin : ∀ u : Rat, mv = .finite u →
          magLe (some (u.abs ^ j.toNat / (natFact j.toNat : Rat))) vtb := fun u hmu => by
        have h1 := arb_bound_abs_of_ball (ht2Fin u hmu)
          (fun b hb => by subst hb; obtain ⟨rfl, rfl⟩ := hrelT2; exact hmagT)
          (fun b hb => by subst hb; obtain ⟨rfl, rfl⟩ := hrelT2; exact htbAdd)
          (fun hi => by
            subst hi; rcases hrelT2 with hnf' | hrn
            · have hvmN : vtm = none := by
                cases mvt2 with
                | finite q => exact absurd rfl (hnf' q)
                | posInf | negInf | nan => cases vtm <;> simp [ArfVal.absMagOpt, magLe] at hmagT ⊢
              subst hvmN; cases rvt2 <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢
            · subst hrn; cases vtm <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢)
        have habs : (u ^ j.toNat / (natFact j.toNat : Rat)).abs =
            u.abs ^ j.toNat / (natFact j.toNat : Rat) := by
          rw [Rat.div_def, Rat.div_def, arbTrans_rat_abs_mul, arbTrans_rat_abs_pow,
            Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hfactPos)))]
        rwa [habs] at h1
      have htbNonFin : (∀ u : Rat, mv ≠ .finite u) → vtb = none := fun hnf => by
        have hi := ht2NonFin hnf; rw [hi] at hrelT2
        rcases hrelT2 with hnf' | hrn
        · have hvmN : vtm = none := by
            cases mvt2 with
            | finite q => exact absurd rfl (hnf' q)
            | posInf | negInf | nan => cases vtm <;> simp [ArfVal.absMagOpt, magLe] at hmagT ⊢
          subst hvmN; cases rvt2 <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢
        · subst hrn; cases vtm <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢
      refine heCheck mL4 ?_
      refine wp_join0_same (tbm = 0#64 ∨ tbe.toInt ≤ stopExp.toInt ∨ maxJ.toNat ≤ j.toNat) ?_ ?_
      · intro _ hStopCond; dsimp only [Blocks.get_here]; refine heStop mL4 ?_
        step_sext
        refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
        refine ⟨tbm, tbe, _, hldTb0, hldTb1, hwfTb,
          toMagSlotE (by framecalc using hmL4C : (MagAt (scrPtr + 32#64) _ ⋆ _) mL4),
          fun vtb2 mL5 htb2 hmL5 => ?_⟩
        dsimp only; rw [hvalTb] at htb2; step_add; step_add
        refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmL5))
          (by framecalc using hmL5) fun vsum' mL6 hadd hnone hind hmL6 => ?_
        have h := toMagSlotE (by framecalc using hmL6 : (MagAt (scrPtr + 32#64) _ ⋆ _) mL6)
        have h := toArbSlotE (by framecalc using h : (ArbAt st1b (w + 200#64) _ ⋆ _) mL6)
        have h := toArbSlotE (by framecalc using h : (ArbAt st1b (w + 240#64) _ ⋆ _) mL6)
        wp_unfold; refine hJbrk 1#64 j mL6 ⟨st1b, vr, vsum', mv, rv, hwf1b, hExtL2, Or.inr rfl,
          hshLe, hrel, fun _ => ⟨hvrIn, fun u hmu => ?_, fun hnf => ?_⟩,
          by simp only [↓reduceIte]; framecalc using h⟩
        · rcases hmvSmallOrHuge u hmu with huLt1 | huHuge
          · have htail := cExp_ofRat_tail_staged huLt1 hj1
            have h2tb : magLe (some (2 * (u.abs ^ j.toNat / (natFact j.toNat : Rat)))) vtb2 := by
              have h1 := htbFin u hmu
              cases vtb2 with
              | none => trivial
              | some q2 =>
                cases vtb with
                | none => simp [magMul2ExpOpt, magLe] at htb2
                | some qt =>
                  simp only [magLe, magMul2ExpOpt] at h1 htb2
                  by_cases hqt0 : qt = 0
                  · have hnn : 0 ≤ u.abs ^ j.toNat / (natFact j.toNat : Rat) := by
                      rw [Rat.div_def]
                      exact Rat.mul_nonneg (Rat.pow_nonneg Rat.abs_nonneg)
                        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hfactPos)))
                    have hu0 : u.abs ^ j.toNat / (natFact j.toNat : Rat) = 0 := by grind
                    rw [hu0, Rat.mul_zero]; simp only [hqt0, ↓reduceIte] at htb2; exact htb2
                  · have hd2 : dyadicVal 1 (BitVec.signExtend 64 1#32).toInt = 2 := by
                      rw [show (BitVec.signExtend 64 1#32).toInt = 1 by decide]
                      unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
                    simp only [hqt0, ↓reduceIte] at htb2
                    rw [hd2] at htb2
                    clear hrelT2_raw hml hmMul hmL1 hmL2 hmL2U hmL2sp hmL3 hmL4 hmL4p
                    clear hmL4C hmL5 hmL6 hinvL
                    simp only [magLe]; grind
            have h := arb_widen_ball_rad (hinvL.1 u hmu).2 hadd hnone hind
              (δ := cExp (CReal.ofRat u) - CReal.ofRat (expPartialSum u j.toNat))
              (fun e he => by
                rw [he] at h2tb; simp only [magLe] at h2tb
                obtain ⟨ht1, ht2⟩ := htail; rw [CReal.ofRat_sub] at ht1; rw [CReal.ofRat_add] at ht2
                have hle := (CReal.ofRat_le_iff _ _).mpr h2tb
                exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
            rwa [arbTrans_creal_add_sub] at h
          · have htbNone : vtb = none := by
              by_cases hj2 : 2 ≤ j.toNat
              · have hge : magLe (some (dyadicVal 1 magExpBound))
                    (some (u.abs ^ j.toNat / (natFact j.toNat : Rat))) :=
                  taylor_term_ge_expBound huHuge hj2 (by omega)
                have h := magLe_trans hge (htbFin u hmu)
                exact hvalTb.symm.trans (magWord_eq_none_of_ge_expBound hwfTb (hvalTb.symm ▸ h))
              · have hjEq1 : j.toNat = 1 := by omega
                cases hvt : vtb with
                | none => rfl
                | some qt =>
                  exfalso
                  have h1 := htbFin u hmu; rw [hjEq1, hvt] at h1
                  simp only [natFact, Nat.zero_add, Nat.mul_one, Rat.pow_one, Rat.div_def] at h1
                  rw [show ((1 : Nat) : Rat) = 1 from rfl] at h1
                  have h1' : u.abs ≤ qt := by
                    have hi1 : (1 : Rat)⁻¹ = 1 := by grind
                    rw [hi1, Rat.mul_one] at h1; exact h1
                  have ⟨hmNz, hexpGe⟩ :=
                    magWord_exp_ge_bound_of_ge hwfTb (hvalTb.trans hvt) (Rat.le_trans huHuge h1')
                  rcases hStopCond with h0 | hle | hge
                  · exact hmNz h0
                  · unfold magExpBound at hexpGe; omega
                  · rw [hmaxJN] at hge; omega
            have htb2None : vtb2 = none := by
              rw [htbNone] at htb2; cases vtb2 <;> simp [magMul2ExpOpt, magLe] at htb2 ⊢
            rw [hnone htb2None]; trivial
        · have htb2None : vtb2 = none := by
            rw [htbNonFin hnf] at htb2; cases vtb2 <;> simp [magMul2ExpOpt, magLe] at htb2 ⊢
          exact hnone htb2None
      intro _ hJstop; wp_unfold
      refine ⟨tbm, hldTb0, fun hm0 => hJstop (Or.inl (by
          exact BitVec.eq_of_toNat_eq (by
            have := congrArg BitVec.toNat hm0; simpa using this))), fun _ =>
        ⟨tbe, hldTb1, fun heLe => hJstop (Or.inr (Or.inl (BitVec.sle_iff_toInt_le.mp heLe))),
          fun _ => ⟨fun hjGe => hJstop (Or.inr (Or.inr (BitVec.ule_iff_le.mp hjGe))),
            fun hule => ?_⟩⟩⟩
      have hjLt : j.toNat < maxJ.toNat := by
        have hnot : ¬ maxJ.toNat ≤ j.toNat := fun hle => by
          rw [BitVec.ule_iff_le.mpr hle] at hule; cases hule
        omega
      have h76 : w + 280#64 ≠ w + 240#64 := arbAt_ne_arbAt_e
        (by framecalc using hmL4C : (ArbAt st1b (w + 280#64) _ ⋆ ArbAt st1b (w + 240#64) _ ⋆ _) mL4)
      have hmAdd : (ArbBinPre st1b (w + 280#64) (w + 280#64) (w + 240#64) vsum vterm2 ⋆
          ArbCtxPtrs ctx poolPtr st1b (scrPtr + 400#64) (scrCap - 400) ⋆
          ArfAt st1b (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ ArbAt st1b (w + 200#64) vu ⋆
          MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆
          MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆
          ArbUnaryRest st1b res x (.ball bx) ⋆ R) mL4 := by
        unfold ArbBinPre; simp only [↓reduceIte, h76]; framecalc using hmL4C
      refine heAdd mL4 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 400#64, st1b, scrCap - 400, vsum, vterm2, _, hwf1b,
        by framecalc using hmAdd, fun ok2 st2 vsum' mL5 _ hwf2 hExt2 => ?_⟩
      have hExtL3 := PoolState.Extends.trans hExtL2 hExt2
      have hj1N : (j + 1#64).toNat = j.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro h1 haddS _ hmL5; subst h1; dsimp only
        have h := binLeftE h76 (by framecalc using hmL5 :
          (ArbBinRest st2 (w + 280#64) (w + 280#64) (w + 240#64) vsum vterm2 ⋆ _) mL5)
        have h := monoArfE hExt2 (by framecalc using h : (ArfAt st1b (w + 160#64) _ ⋆ _) mL5)
        have h := monoArbE hExt2 (by framecalc using h : (ArbAt st1b (w + 200#64) _ ⋆ _) mL5)
        have h := monoRestE hExt2 (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) mL5)
        have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mL5)
        wp_unfold; refine hBack (maxJ.toNat + 1 - (j + 1#64).toNat) (1#64, j + 1#64, ()) mL5
          (by rw [hj1N]; omega) ⟨st2, vterm2, vsum', hwf2, hExtL3, Or.inr rfl,
            by dsimp only; rw [hj1N]; omega, by dsimp only; rw [hj1N]; omega, rfl,
            fun _ => ⟨fun u hmu =>
              ⟨by dsimp only; rw [hj1N, Nat.add_sub_cancel]; exact ht2Fin u hmu,
              by dsimp only; rw [hj1N, expPartialSum_succ, CReal.ofRat_add]
                 exact haddS _ _ (hinvL.1 u hmu).2 (ht2Fin u hmu) trivial⟩,
              fun hnf => by rw [ht2NonFin hnf]; trivial⟩,
            by simp only [↓reduceIte]; framecalc using h⟩
      · intro h0 hmL5; subst h0; dsimp only
        have h := binLeftE h76 (by framecalc using hmL5 :
          (ArbBinRest st2 (w + 280#64) (w + 280#64) (w + 240#64) vsum vterm2 ⋆ _) mL5)
        have h := monoRestE hExt2 (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) mL5)
        have h := expUnpackArb_to_slot (by
          framecalc using h : (ArfAt st1b (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL5)
        have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL5)
        have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mL5)
        have h := toArbSlotE (by framecalc using h : (ArbAt st1b (w + 200#64) _ ⋆ _) mL5)
        have h := toArbSlotE (by framecalc using h : (ArbAt st2 (w + 240#64) _ ⋆ _) mL5)
        wp_unfold; exact hBack (maxJ.toNat + 1 - (j + 1#64).toNat) (0#64, j + 1#64, ()) mL5
          (by rw [hj1N]; omega) ⟨st2, .indet, .indet, hwf2, hExtL3, Or.inl rfl,
            by dsimp only; rw [hj1N]; omega, by dsimp only; rw [hj1N]; omega, rfl,
            fun h => by dsimp only at h; exact absurd h (by decide), by
              dsimp only; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
              have hc := expSlots_to_region scrPtr w mL5 (by framecalc using h); framecalc using hc⟩
    · intro h0 hmL2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := restEqE (by framecalc using hmL2 : (ArbUnaryRest st1b (w + 240#64) _ _ ⋆ _) mL2)
      have h := monoRestE hExt1b (by framecalc using h : (ArbUnaryRest st1a res x _ ⋆ _) mL2)
      have h := expUnpackArb_to_slot
        (by framecalc using h : (ArfAt st1a (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL2)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL2)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1a (w + 200#64) _ ⋆ _) mL2)
      have h := toArbSlotE (by framecalc using h : (ArbAt st1a (w + 280#64) _ ⋆ _) mL2)
      exact hfailT st1b mL2 hwf1b hExtL2 (by
        have hc := expSlots_to_region scrPtr w mL2 (by framecalc using h); framecalc using hc)
  · intro h0 hmL1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := binLeftE h65 (by framecalc using hmL1 :
      (ArbBinRest st1a (w + 240#64) (w + 240#64) (w + 200#64) vterm vu ⋆ _) mL1)
    have h := monoRestE hExt1a (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have h := expUnpackArb_to_slot
      (by framecalc using h : (ArfAt stL (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL1)
    have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL1)
    have h := toArbSlotE (by framecalc using h : (ArbAt st1a (w + 200#64) _ ⋆ _) mL1)
    have h := toArbSlotE (by framecalc using h : (ArbAt stL (w + 280#64) _ ⋆ _) mL1)
    exact hfailT st1a mL1 hwf1a (PoolState.Extends.trans hExtL hExt1a) (by
      have hc := expSlots_to_region scrPtr w mL1 (by framecalc using h); framecalc using hc)
private theorem exp_r_widen_and_sq_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st2 : PoolState} {ctx poolPtr scrPtr w res x wp_ sHalv ok2 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vr vsum0 : ArbVal} {mv : ArfVal} {rv : Option Rat} {r0Target : CReal}
    {R : Mem 64 → Prop} {mB : Mem 64}
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hExpm1 : Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hcap2 : scrCap - 400 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 400#64).toNat)
    (hfit2 : (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hwf2 : st2.Wf) (hok201 : ok2 = 0#64 ∨ ok2 = 1#64) (hshLe : sHalv.toNat ≤ 16)
    (hrel : ArbValRelE vr mv rv)
    (hsum0Spec : ok2 = 1#64 →
      vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))) ∧
      (∀ u : Rat, mv = .finite u → vsum0.contains (cExp (CReal.ofRat u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vsum0 = .indet))
    (hmB : ((if ok2 = 1#64 then
        ArfAt st2 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st2 (w + 280#64) vsum0 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB)
    {eRW : Expr Val Cont rs} {eWiden : Tup Cont [[]] → Expr Val Cont rs}
    {eAfterSq : Tup Val [i64, i64] → Expr Val Cont rs}
    {kW1 kW2 kW3 kW4 : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs}
    (heRW : ∀ m', wp Γ Q X (.group (sig := [[]])
      (fun _ => .cons (fun _ =>
        .group (sig := [[i64, i64]])
          (fun L => .cons (fun vs =>
            .group (sig := [[]]) (fun _ => .cons (fun _ => eAfterSq vs) .nil)
              (fun Jex =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                  (Arg.var vs.2.1) (Arg.var sHalv)) fun c1 =>
                Expr.jnz (Arg.var c1.1)
                  (Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                    (Arg.var vs.1) (Arg.imm 0#64)) fun c2 =>
                   Expr.jnz (Arg.var c2.1)
                     (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
                       (Arg.var ctx, Arg.var (w + 280#64), Arg.var (w + 280#64),
                         Arg.var (w + 280#64), Arg.var wp_, ()) fun r =>
                       Expr.let_ (op2 (OpCode.add i64) (Arg.var vs.2.1) (Arg.imm 1#64)) fun sn =>
                         .jump L.1 (Arg.var r.1, Arg.var sn.1, ()))
                     (.jump Jex.1 ()))
                  (.jump Jex.1 ()))) .nil)
          (fun L => .jump L.1 (Arg.var ok2, Arg.imm 0#64, ()))) .nil)
      (fun Jrw =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok2) (Arg.imm 0#64)) fun c1 =>
        Expr.jnz (Arg.var c1.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 160#64)) (Arg.imm 24#64)) fun pr =>
           Expr.call (as := [i64]) (bs := [i64]) "mag_is_zero" (Arg.var pr.1, ())
            fun rz => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var rz.1) (Arg.imm 0#64)) fun c2 =>
              Expr.jnz (Arg.var c2.1) (eWiden Jrw) (.jump Jrw.1 ()))
          (.jump Jrw.1 ()))) m' → wp Γ Q X eRW m')
    (heWiden : ∀ (Jrw : Tup Cont [[]]) m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
          (Arg.var v, Arg.var (scrPtr + 48#64), Arg.var (w + 280#64), ()) (kW1 Jrw)) m') →
      wp Γ Q X (eWiden Jrw) m')
    (hkW1 : ∀ (Jrw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 48#64), Arg.var (scrPtr + 48#64),
          Arg.var (w + 280#64 + 24#64), ()) (kW2 Jrw)) m' → wp Γ Q X (kW1 Jrw ()) m')
    (hkW2 : ∀ (Jrw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_mag_expm1_upper"
        (Arg.var (scrPtr + 64#64), Arg.var (w + 160#64 + 24#64), ()) (kW3 Jrw)) m' →
      wp Γ Q X (kW2 Jrw ()) m')
    (hkW3 : ∀ (Jrw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
        (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 48#64),
          Arg.var (scrPtr + 64#64), ()) (kW4 Jrw)) m' → wp Γ Q X (kW3 Jrw ()) m')
    (hkW4 : ∀ (Jrw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (w + 280#64 + 24#64), Arg.var (w + 280#64 + 24#64),
          Arg.var (scrPtr + 32#64), ()) fun _ => .jump Jrw.1 ()) m' → wp Γ Q X (kW4 Jrw ()) m')
    (hAfterSq : ∀ (ok3 si : BitVec 64) (mD : Mem 64) (st3 : PoolState) (vsum2 : ArbVal),
      st3.Wf → st2.Extends st3 → (ok3 = 0#64 ∨ ok3 = 1#64) →
      (ok3 = 1#64 → vsum2.contains (cExp r0Target)) →
      ((if ok3 = 1#64 then
          ArbAt st3 (w + 280#64) vsum2 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
          ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
        else region scrPtr 80 ⋆ region w 320) ⋆
        ArbCtxPtrs ctx poolPtr st3 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mD →
      wp Γ Q X (eAfterSq (ok3, si, ())) mD) :
    wp Γ Q X eRW mB := by
  refine heRW mB ?_
  let rHalvTarget : CReal := r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))
  refine wp_join0 (fun mC => ∃ vsum1 : ArbVal,
      (ok2 = 1#64 → vsum1.contains (cExp rHalvTarget)) ∧
      ((if ok2 = 1#64 then
          ArbAt st2 (w + 280#64) vsum1 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
          ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
        else region scrPtr 80 ⋆ region w 320) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mC) ?_ ?_; rotate_left
  · intro Jrw hJrw; fbranch hok2Nz hok20; rotate_left
    · change ok2 = 0#64 at hok20; subst hok20
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
      wp_unfold; exact hJrw mB ⟨.indet, fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmB⟩
    have h2 := hok201.resolve_left hok2Nz; subst h2; simp only [↓reduceIte] at hmB
    wp_unfold; refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨rv, _, by framecalc using hmB, ?_⟩; dsimp only; fbranch hrz0 hrzNz
    · obtain ⟨_, _, _, hmBU⟩ := arbCtxPtrs_unpack (by framecalc using hmB :
        (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 400#64) (scrCap - 400) ⋆ _) mB)
      refine heWiden (Jrw, ()) mB ⟨poolPtr, loadVal_cell64 (by framecalc using hmBU), ?_⟩
      have hDoneW : ∀ (vsum1 : ArbVal) (mC : Mem 64), vsum1.contains (cExp rHalvTarget) →
          (BiPool.At poolPtr st2 ⋆ ArbAt st2 (w + 280#64) vsum1 ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
            MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
            cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
            region (scrPtr + 400#64) (scrCap - 400) ⋆ ArfAt st2 (w + 160#64) mv ⋆
            MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ ArbSlot w ⋆
            ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
            ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot res ⋆
            ArbUnaryRest st2 res x (.ball bx) ⋆ R) mC →
          wp Γ Q X (.jump Jrw ()) mC := fun vsum1 mC hvsum1 hmC => by
        have hmCC := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmC :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
            BiPool.At poolPtr st2 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mC)
        have h := expUnpackArb_to_slot (by
          framecalc using hmCC : (ArfAt st2 (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mC)
        wp_unfold; exact hJrw mC ⟨vsum1, fun _ => hvsum1,
          by simp only [↓reduceIte]; framecalc using h⟩
      cases hmv : mv with
      | finite u =>
        refine wp_arb_exp_rel_widen (vr := rv) (y0 := rHalvTarget)
          hGetMag hMagAdd hExpm1 hMagMul hwf2 ((hsum0Spec rfl).2.1 u hmv)
          (fun qr hqr _ => by
            cases vr with
            | indet =>
              rcases hrel with hnf | hrn
              · exact absurd hmv (hnf u)
              · rw [hrn] at hqr; cases hqr
            | ball br =>
              obtain ⟨h1, h2⟩ := hrel; rw [hmv] at h1
              have hbr := ArfVal.finite.inj h1; rw [h2] at hqr; cases hqr
              have hball := (hsum0Spec rfl).1; obtain ⟨hlo, hhi⟩ := hball
              rw [CReal.ofRat_sub] at hlo; rw [CReal.ofRat_add] at hhi; rw [← hbr] at hlo hhi
              clear heRW heWiden hkW1 hkW2 hkW3 hkW4 hAfterSq hmB hmBU
              exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
          (by framecalc using hmBU) (hkW1 (Jrw, ())) (hkW2 (Jrw, ()))
          (hkW3 (Jrw, ())) (hkW4 (Jrw, ())) fun vsum1 mC hvsum1 hmC =>
            hDoneW vsum1 mC hvsum1 (by framecalc using hmC)
      | posInf | negInf | nan =>
        have hv0I : vsum0 = .indet := (hsum0Spec rfl).2.2 (fun _ h => by rw [hmv] at h; cases h)
        refine wp_arb_exp_rel_widen (vsum := vsum0) (vr := rv)
          (x0 := rHalvTarget) (y0 := rHalvTarget) hGetMag hMagAdd hExpm1 hMagMul hwf2
          (by rw [hv0I]; trivial) (fun qr _ hrnn => by
            rw [CReal.sub_self, ← CReal.ofRat_zero]
            clear heRW heWiden hkW1 hkW2 hkW3 hkW4 hAfterSq hmB hmBU
            exact ⟨(CReal.ofRat_le_iff _ 0).mpr (by grind), (CReal.ofRat_le_iff 0 _).mpr hrnn⟩)
          (by framecalc using hmBU) (hkW1 (Jrw, ())) (hkW2 (Jrw, ()))
          (hkW3 (Jrw, ())) (hkW4 (Jrw, ())) fun vsum1 mC hvsum1 hmC =>
            hDoneW vsum1 mC hvsum1 (by framecalc using hmC)
    · have hrv0 : rv = some 0 := by
        by_cases h : rv = some 0; · exact h
        · simp only [h, ↓reduceIte] at hrzNz; exact absurd rfl hrzNz
      have h := toArfSlotE (by framecalc using hmB : (ArfAt st2 (w + 160#64) _ ⋆ _) mB)
      have h := toMagSlotE (by framecalc using h : (MagAt (w + 160#64 + 24#64) _ ⋆ _) mB)
      have h := arb_slot_pack (by framecalc using h :
        (ArfSlot (w + 160#64) ⋆ MagSlot (w + 160#64 + 24#64) ⋆ _) mB)
      wp_unfold; refine hJrw mB ⟨vsum0, fun _ => ?_, by simp only [↓reduceIte]; framecalc using h⟩
      cases vr with
      | indet =>
        rcases hrel with hnf | hrn
        · rw [(hsum0Spec rfl).2.2 hnf]; trivial
        · rw [hrv0] at hrn; cases hrn
      | ball br =>
        obtain ⟨rfl, hbr0⟩ := hrel
        have hrad0 : br.rad = 0 := Option.some.inj (hbr0.symm.trans hrv0)
        have hrEq : rHalvTarget = CReal.ofRat br.mid := by
          obtain ⟨h1, h2⟩ := (hsum0Spec rfl).1; rw [hrad0] at h1 h2
          rw [show br.mid - 0 = br.mid by grind] at h1; rw [Rat.add_zero] at h2
          exact CReal.le_antisymm h2 h1
        rw [hrEq]; exact (hsum0Spec rfl).2.1 br.mid rfl
  intro _ mC ⟨vsum1, hvsum1, hmC⟩; dsimp only [Blocks.get_here]
  let SqInv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas vs ml =>
    ∃ (stL : PoolState) (vs_ : ArbVal),
      stL.Wf ∧ st2.Extends stL ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧ vs.2.1.toNat ≤ sHalv.toNat ∧
      meas = sHalv.toNat - vs.2.1.toNat ∧
      (vs.1 = 1#64 → vs_.contains (cExp (r0Target *
        CReal.ofRat (dyadicVal 1 ((vs.2.1.toNat : Int) - (sHalv.toNat : Int)))))) ∧
      ((if vs.1 = 1#64 then
          ArbAt stL (w + 280#64) vs_ ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
          ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
        else region scrPtr 80 ⋆ region w 320) ⋆
        ArbCtxPtrs ctx poolPtr stL (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml
  refine wp_loop_group SqInv ?_ ?_
  · rintro _ _ ⟨ok, si, ⟨⟩⟩ ml hBack ⟨stL, vs_, hwfL, hExtL, hok01, hsiLe, rfl, hvsIn, hml⟩
    dsimp only [Blocks.get_here] at hsiLe hvsIn hBack ⊢
    refine wp_join0_same (ok = 0#64 ∨ sHalv.toNat ≤ si.toNat) (fun _ hEx => by
      dsimp only [Blocks.get_here]
      refine hAfterSq ok si ml stL vs_ hwfL hExtL hok01 (fun h1 => ?_) hml
      have hge : sHalv.toNat ≤ si.toNat := hEx.resolve_left (by rw [h1]; decide)
      have h := hvsIn h1
      have heq : (si.toNat : Int) - (sHalv.toNat : Int) = 0 := by omega
      rwa [heq, dyadicVal_one_zero, CReal.ofRat_one, CReal.mul_one] at h) ?_
    intro _ hJex
    fbranch hsiLt hsiGe; rotate_left
    · wp_unfold; exact hJex (Or.inr hsiGe)
    fbranch hokNz hok0; rotate_left
    · change ok = 0#64 at hok0; wp_unfold; exact hJex (Or.inl hok0)
    have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hml
    have hmSq := arbUnaryPre_to_binPre_self (resPtr := w + 280#64) (xPtr := w + 280#64)
      (arbUnaryPre_of_eq (by framecalc using hml : (ArbAt stL (w + 280#64) vs_ ⋆ _) ml))
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, stL, scrCap - 400, vs_, vs_, _, hwfL,
      by framecalc using hmSq, fun ok' st' vs' mL1 _ hwf' hExt' => ?_⟩
    have hsi1 : (si + 1#64).toNat = si.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro h1 hmul _ hmL1; subst h1; dsimp only
      rw [arbBinRest_self_eq_unaryRest] at hmL1
      have h := restEqE (by framecalc using hmL1 : (ArbUnaryRest st' (w + 280#64) _ vs_ ⋆ _) mL1)
      have h := monoRestE hExt' (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
      wp_unfold; refine hBack (sHalv.toNat - (si + 1#64).toNat) (1#64, si + 1#64, ()) mL1
        (by rw [hsi1]; omega) ⟨st', vs', hwf', PoolState.Extends.trans hExtL hExt', Or.inr rfl,
          by dsimp only; rw [hsi1]; omega, rfl, fun _ => ?_,
          by simp only [↓reduceIte]; framecalc using h⟩
      have h' := hmul _ _ (hvsIn rfl) (hvsIn rfl) trivial; dsimp only at h'
      rw [← cExp_add_staged] at h'
      have hsum : r0Target * CReal.ofRat (dyadicVal 1 ((si.toNat : Int) - (sHalv.toNat : Int))) +
          r0Target * CReal.ofRat (dyadicVal 1 ((si.toNat : Int) - (sHalv.toNat : Int))) =
          r0Target * CReal.ofRat
            (dyadicVal 1 (((si + 1#64).toNat : Int) - (sHalv.toNat : Int))) := by
        have hd : dyadicVal 1 ((si.toNat : Int) - (sHalv.toNat : Int)) +
            dyadicVal 1 ((si.toNat : Int) - (sHalv.toNat : Int)) =
            dyadicVal 1 (((si + 1#64).toNat : Int) - (sHalv.toNat : Int)) := by
          rw [dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow,
            Rat.intCast_one, Rat.one_mul, Rat.one_mul]
          have h2 : (2 : Rat) ^ ((si.toNat : Int) - (sHalv.toNat : Int)) * (2 : Rat) ^ (1 : Int) =
              (2 : Rat) ^ (((si + 1#64).toNat : Int) - (sHalv.toNat : Int)) := by
            rw [← Rat.zpow_add (by decide)]; congr 1; omega
          have h2' : (2 : Rat) ^ (1 : Int) = 2 := rfl
          rw [h2'] at h2; rw [← h2]
          clear heRW heWiden hkW1 hkW2 hkW3 hkW4 hAfterSq hmB hmC hml hmL1; grind
        rw [← CReal.mul_add, ← CReal.ofRat_add, hd]
      rwa [hsum] at h'
    · intro h0 hmL1; subst h0; dsimp only
      rw [arbBinRest_self_eq_unaryRest] at hmL1
      have h := restEqE (by framecalc using hmL1 : (ArbUnaryRest st' (w + 280#64) _ vs_ ⋆ _) mL1)
      have h := monoRestE hExt' (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL1)
      wp_unfold; exact hBack (sHalv.toNat - (si + 1#64).toNat) (0#64, si + 1#64, ()) mL1
        (by rw [hsi1]; omega) ⟨st', .indet, hwf', PoolState.Extends.trans hExtL hExt', Or.inl rfl,
          by dsimp only; rw [hsi1]; omega, rfl,
          fun h => by dsimp only at h; exact absurd h (by decide), by
            dsimp only; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            have hc := expSlots_to_region scrPtr w mL1 (by framecalc using h); framecalc using hc⟩
  · intro _ hL; wp_unfold
    refine hL sHalv.toNat (ok2, 0#64, ()) mC ⟨st2, vsum1, hwf2, PoolState.Extends.refl st2, hok201,
      by dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega,
      by dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega,
      fun h1 => by
        dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
        simpa [rHalvTarget] using hvsum1 h1, hmC⟩
private theorem exp_finalize_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st3 : PoolState} {ctx poolPtr scrPtr w res x prec k ok3 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vsum2 : ArbVal} {R : Mem 64 → Prop} {mD : Mem 64}
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hExpm1 : Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 80#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h400Le : 80 + 320 ≤ scrCap)
    (hcap2 : scrCap - 400 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 400#64).toNat)
    (hfit2 : (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hok301 : ok3 = 0#64 ∨ ok3 = 1#64)
    (hvsum2 : ok3 = 1#64 →
      vsum2.contains (cExp (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2)))
    (hmD : ((if ok3 = 1#64 then
        ArbAt st3 (w + 280#64) vsum2 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr st3 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mD)
    {eFin : Expr Val Cont [i64]} {eWiden : Tup Cont [[]] → Expr Val Cont [i64]}
    {kW1 kW2 kW3 kW4 : Tup Cont [[]] → Tup Val [] → Expr Val Cont [i64]}
    (heFin : ∀ m', wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Jf =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok3) (Arg.imm 0#64)) fun c1 =>
        Expr.jnz (Arg.var c1.1)
          (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
            (Arg.var (w + 280#64), Arg.var (w + 280#64), Arg.var k, ()) fun _ =>
           .group (sig := [[i64]])
             (fun _ => .cons (fun r => .jump Jf.1 (Arg.var r.1, ())) .nil)
             (fun Jf2 =>
               Expr.call (as := [i64]) (bs := [i64]) "arb_is_finite"
                 (Arg.var (w + 280#64), ()) fun rf =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var rf.1) (Arg.imm 0#64)) fun cf =>
               Expr.jnz (Arg.var cf.1)
                 (Expr.call (as := [i64]) (bs := []) "arb_indeterminate" (Arg.var res, ()) fun _ =>
                   .jump Jf2.1 (Arg.var ok3, ()))
                 (.group (sig := [[]])
                   (fun _ => .cons (fun _ =>
                     Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
                       (Arg.var ctx, Arg.var res, Arg.var (w + 280#64), Arg.var prec, ()) fun r =>
                       .jump Jf2.1 (Arg.var r.1, ())) .nil)
                   (fun Jxw =>
                     Expr.call (as := [i64]) (bs := [i64]) "mag_is_zero"
                       (Arg.var (scrPtr + 16#64), ())
                       fun rz => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                         (Arg.var rz.1) (Arg.imm 0#64)) fun cz =>
                         Expr.jnz (Arg.var cz.1) (eWiden Jxw) (.jump Jxw.1 ())))))
          (.jump Jf.1 (Arg.var ok3, ())))) m' → wp Γ Q X eFin m')
    (heWiden : ∀ (Jxw : Tup Cont [[]]) m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
          (Arg.var v, Arg.var (scrPtr + 48#64), Arg.var (w + 280#64), ()) (kW1 Jxw)) m') →
      wp Γ Q X (eWiden Jxw) m')
    (hkW1 : ∀ (Jxw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 48#64), Arg.var (scrPtr + 48#64),
          Arg.var (w + 280#64 + 24#64), ()) (kW2 Jxw)) m' → wp Γ Q X (kW1 Jxw ()) m')
    (hkW2 : ∀ (Jxw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_mag_expm1_upper"
        (Arg.var (scrPtr + 64#64), Arg.var (scrPtr + 16#64), ()) (kW3 Jxw)) m' →
      wp Γ Q X (kW2 Jxw ()) m')
    (hkW3 : ∀ (Jxw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
        (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 48#64),
          Arg.var (scrPtr + 64#64), ()) (kW4 Jxw)) m' → wp Γ Q X (kW3 Jxw ()) m')
    (hkW4 : ∀ (Jxw : Tup Cont [[]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (w + 280#64 + 24#64), Arg.var (w + 280#64 + 24#64),
          Arg.var (scrPtr + 32#64), ()) fun _ => .jump Jxw.1 ()) m' → wp Γ Q X (kW4 Jxw ()) m')
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X eFin mD := by
  refine heFin mD ?_
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st3.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cExp r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        region scrPtr 80 ⋆ region w 320 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
        hcap58 hscrPos hscrFit h400Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
            region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt13 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => hinc rfl r hr) (fun _ _ _ _ => trivial) (by framecalc using hctxF)) ?_
  intro _ hJf; fbranch hok3Nz hok30; rotate_left
  · change ok3 = 0#64 at hok30; subst hok30
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmD
    wp_unfold; exact hJf 0#64 mD ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmD⟩
  have h3 := hok301.resolve_left hok3Nz; subst h3; simp only [↓reduceIte] at hmD
  have hmU7 := arbUnaryPre_of_eq (by framecalc using hmD : (ArbAt st3 (w + 280#64) vsum2 ⋆ _) mD)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vsum2, _, hwf3, hmU7, fun vsum3 mE hsc3 _ _ hmE => ?_⟩; dsimp only
  have hmEu := restEqE (by framecalc using hmE : (ArbUnaryRest st3 (w + 280#64) _ vsum2 ⋆ _) mE)
  have hvsum3 : vsum3.contains (cExp (CReal.ofRat bx.mid)) := by
    have h := hsc3 _ (hvsum2 rfl)
    have heq := cExp_mul_pow2_int k.toInt (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2)
    have hadd : CReal.ofRat (k.toInt : Rat) * cLog2 +
        (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2) = CReal.ofRat bx.mid := by grind
    rw [hadd] at heq; rwa [← heq] at h
  refine wp_join_vars1 _ (fun _ okF mF hPost => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJf okF mF hPost) ?_
  intro _ hJf
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vsum3, hwf3, ArbReads.of_arbAt (by framecalc using hmEu), ?_⟩; dsimp only
  fbranch hnf3 hf3
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, by framecalc using hmEu, fun mF hmF => by
      dsimp only
      have h := toMagSlotE (by framecalc using hmF : (MagAt (scrPtr + 16#64) _ ⋆ _) mF)
      have h := toArbSlotE (by framecalc using h : (ArbAt st3 (w + 280#64) _ ⋆ _) mF)
      wp_unfold; exact hJf 1#64 mF ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inr rfl,
        fun _ _ _ => trivial, by
          simp only [↓reduceIte]
          have hc := expSlots_to_region scrPtr w mF (by framecalc using h); framecalc using hc⟩⟩
  refine wp_join0 (fun mE1 => ∃ vsum4 : ArbVal,
      (∀ r, CReal.inBall r bx → vsum4.contains (cExp r)) ∧
      (ArbAt st3 (w + 280#64) vsum4 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr st3 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mE1) ?_ ?_; rotate_left
  · intro Jxw hJxw
    refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨some bx.rad, _, by framecalc using hmEu, ?_⟩; dsimp only; fbranch hxz0 hxzNz
    · obtain ⟨_, _, _, hmEU⟩ := arbCtxPtrs_unpack (by framecalc using hmEu :
        (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 400#64) (scrCap - 400) ⋆ _) mE)
      obtain ⟨mvs, rvs, hrelS, hrfs, _⟩ :=
        ArbReads.of_arbAt (by framecalc using hmEU : (ArbAt st3 (w + 280#64) vsum3 ⋆ _) mE)
      refine heWiden (Jxw, ()) mE ⟨poolPtr, loadVal_cell64 (by framecalc using hmEU), ?_⟩
      refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, mvs, _, hwf3, hrfs, by framecalc using hmEU, fun vm mE1 hmagS _ hmE1 => ?_⟩
      dsimp only; refine hkW1 (Jxw, ()) mE1 ?_
      obtain ⟨_, _, hrelS1, _, hrms1⟩ :=
        ArbReads.of_arbAt (by framecalc using hmE1 : (ArbAt st3 (w + 280#64) vsum3 ⋆ _) mE1)
      refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hmE1)) hrms1
        (toMagSlotE (by framecalc using hmE1 : (MagAt (scrPtr + 48#64) vm ⋆ _) mE1))
        fun vem mE2 haddM hmE2 => ?_
      refine hkW2 (Jxw, ()) mE2 ?_; refine wp_call_spec hExpm1 ?_; dsimp only [vals, Arg.val]
      refine ⟨some bx.rad, _, MagReads.of_magAt (by framecalc using hmE2), by framecalc using hmE2,
        fun vexpm1 mE3 hexpm1 _ hmE3 => ?_⟩; dsimp only; refine hkW3 (Jxw, ()) mE3 ?_
      refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hmE3))
        (MagReads.of_magAt (by framecalc using hmE3)) (by framecalc using hmE3)
        fun vtb mE4 htb hmE4 => ?_
      refine hkW4 (Jxw, ()) mE4 ?_
      refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmE4))
        (by framecalc using hmE4) fun vsum4 mE5 hadd hnone hind hmE5 => ?_
      have hmE5C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmE5 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
          BiPool.At poolPtr st3 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mE5)
      have h := toMagSlotE (by framecalc using hmE5C : (MagAt (scrPtr + 48#64) _ ⋆ _) mE5)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 64#64) _ ⋆ _) mE5)
      have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mE5)
      wp_unfold; refine hJxw mE5 ⟨vsum4, fun r hr => ?_, by framecalc using h⟩
      refine exp_rel_widen hvsum3 bx.rad_nonneg (by
          obtain ⟨h1, h2⟩ := hr; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
          exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
        (fun b hb => by
          subst hb; obtain ⟨rfl, _⟩ := hrelS; obtain ⟨_, rfl⟩ := hrelS1
          have h1 := magLe_add_trans_e hmagS haddM
          simp only [ArfVal.absMagOpt, magAddOpt] at h1; exact h1)
        (hexpm1 bx.rad · rfl) htb hadd hnone hind
    · have hrad0 : bx.rad = 0 := by
        by_cases h : bx.rad = 0; · exact h
        · simp only [Option.some.injEq, h, ↓reduceIte] at hxzNz; exact absurd rfl hxzNz
      wp_unfold; refine hJxw mE ⟨vsum3, fun r hr => ?_, by framecalc using hmEu⟩
      have hrEq : r = CReal.ofRat bx.mid := by
        obtain ⟨h1, h2⟩ := hr; rw [hrad0] at h1 h2
        rw [show bx.mid - 0 = bx.mid by grind] at h1; rw [Rat.add_zero] at h2
        exact CReal.le_antisymm h2 h1
      rw [hrEq]; exact hvsum3
  intro _ mE1 ⟨vsum4, hvsum4, hmE1⟩; dsimp only [Blocks.get_here]
  have hresNeS : res ≠ w + 280#64 := arbSlot_ne_arbAt_e
    (by framecalc using hmE1 : (ArbSlot res ⋆ ArbAt st3 (w + 280#64) vsum4 ⋆ _) mE1)
  have hmU := arbUnaryPre_of_disj hresNeS
    (by framecalc using hmE1 : (ArbSlot res ⋆ ArbAt st3 (w + 280#64) vsum4 ⋆ _) mE1)
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, st3, scrCap - 400, vsum4, _, hwf3,
    by framecalc using hmU, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hPackF : ∀ {P : Mem 64 → Prop},
      (P ⋆ ArbUnaryRest stF res (w + 280#64) vsum4 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
        ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mF →
      (P ⋆ ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        region scrPtr 80 ⋆ region w 320 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF := fun hm => by
    have h := restDisjE hresNeS
      (by framecalc using hm : (ArbUnaryRest stF res (w + 280#64) vsum4 ⋆ _) mF)
    have h := monoRestE hExtF (by framecalc using h : (ArbUnaryRest st3 res x _ ⋆ _) mF)
    have h := toMagSlotE (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mF)
    have h := toArbSlotE (by framecalc using h : (ArbAt stF (w + 280#64) _ ⋆ _) mF)
    have hc := expSlots_to_region scrPtr w mF (by framecalc using h); framecalc using hc
  constructor
  · intro h1 hrnd _ hmF; subst h1; dsimp only; wp_unfold
    exact hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl, fun _ r hr => hrnd _ (hvsum4 r hr),
      by simp only [↓reduceIte]; exact hPackF (by framecalc using hmF)⟩
  · intro h0 hmF; subst h0; dsimp only; wp_unfold
    exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl, fun h => absurd h (by decide), by
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
      exact hPackF (by framecalc using hmF)⟩
private theorem rat_one_div_fact0 : (1 : Rat) / (natFact 0 : Rat) = 1 := by
  unfold natFact; rw [Rat.div_def]; grind

public section

/-! ## 2. `arb_exp_wp` (`41`) -/

theorem arb_exp_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hIsZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hGetFloor : Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hSet : Γ.Has "arb_set" arbSetFullSpec) (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec)
    (hExpm1 : Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbExpFullSpec xs m Q X → Func.wp Γ arb_exp.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 28 := hprec _ rfl
  dsimp only [Func.wp, arb_exp, arb_exp_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hz1 hnz1
  · have hrc1 : rc = 1#64 := h01.resolve_left hz1
    obtain ⟨b, hb, h1, h2⟩ := h1iff.mp hrc1; cases hb
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 1)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun r hr _ => ?_) (fun _ _ _ _ => trivial)
          (by framecalc using hm1)
        rw [ArbVal.isZero_eq_zero rfl h1 h2 hr, cExp_zero_staged, ← CReal.ofRat_one]
        exact CReal.inBall_point 1⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  step_add; step_load; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  step_add; step_load; refine ⟨BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 80) (sz2 := 320) (n2 := 8#64) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h400Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 80#64
  have hm2M := arbTrans_region_to_magSlots_sep 5 (by decide)
    (by framecalc using hm2 : (region mw 80 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 8 (by decide)
    (by framecalc using hm2M : (region w 320 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 400#64) (scrCap - 400) ⋆ _) m2)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx2
  have hm1_16 : BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 := by decide
  have hm2_16 : BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
  have hm3_16 : BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = 48#64 := by decide
  have hm4_16 : BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = 64#64 := by decide
  have hw1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
  have hw2_40 : BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide
  have hw3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
  have hw4_40 : BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 := by decide
  have hw5_40 : BitVec.signExtend 64 (5 : BitVec 32) * (40 : BitVec 64) = 200#64 := by decide
  have hw6_40 : BitVec.signExtend 64 (6 : BitVec 32) * (40 : BitVec 64) = 240#64 := by decide
  have hw7_40 : BitVec.signExtend 64 (7 : BitVec 32) * (40 : BitVec 64) = 280#64 := by decide
  -- Head-step past local pointer aliases `xrad`, `tb`, `r`, `term`, `sum`
  repeat step_ptr_off
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [hm1_16, hm2_16, hw4_40, hw6_40, hw7_40]
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, by framecalc using hm2U, fun m3 hm3 => ?_⟩
  dsimp only; rw [hvalR] at hm3
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx3, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm3 : (ArbUnaryPre st res x _ ⋆ _) m3)
  step_load; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm3), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx3, by framecalc using hm3, fun vam m4 _ _ hm4 => ?_⟩
  dsimp only
  have hm4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm4 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) m4)
  obtain ⟨amM, amE, _, _, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm4C : (MagAt mw vam ⋆ _) m4))
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJgo
    step_load; refine ⟨amM, hldAm0, ?_⟩
    rw [wp_let_cmp_eq, wp_jnz]; dsimp only [Arg.val, liftCmp, evalBool_ne_bne, bne_iff_ne]
    fbranch hmNz hm0; rotate_left; · wp_unfold; exact hJgo trivial
    step_add; step_load; refine ⟨amE, hldAm1, ?_⟩; step_sext
    rw [wp_let_cmp_eq, wp_jnz]; dsimp only [Arg.val, liftCmp, evalBool_sgt_eq]
    fbranch heGt heLe; rotate_left; · wp_unfold; exact hJgo trivial
    have hm4S := (arbUnaryPre_extract (by framecalc using hm4C : (ArbUnaryPre st res x _ ⋆ _) m4)).2
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwf, by framecalc using hm4S, fun m5 hm5 => by
      dsimp only
      have h := toMagSlotE (by framecalc using hm5 : (MagAt mw _ ⋆ _) m5)
      have h := toMagSlotE (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) m5)
      have hm5R := expSlots_to_region mw w m5 (by framecalc using h)
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
        hcap58 hscrPos hscrFit h400Le (by framecalc using hm5R :
          (ArbCtxPtrs ctx poolPtr st (scrPtr + 400#64) (scrCap - 400) ⋆
            region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) m5)
      wp_unfold; exact ⟨hok1, hok2, (hQ 1#64 st .indet _ (Or.inr rfl) hwf
        (PoolState.Extends.refl st)).1 rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (by framecalc using hctxF)⟩⟩
  intro _ _; dsimp only [Blocks.get_here]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf (by framecalc using hm4C) fun m5 hm5 => ?_
  -- Step 1: `k`-reduction
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
  refine wp_join_vars2 (ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R) ?_ ?_; rotate_left
  · intro Jk hJk
    have hElseRun : wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
        (Arg.var (w + 160#64), Arg.var w, ()) fun _ =>
        .jump Jk (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 1#64, ())) m5 := by
      have hw40 : w + 160#64 ≠ w := arbSlot_ne_arbAt_e
        (by framecalc using hm5 : (ArbSlot (w + 160#64) ⋆ ArbAt st w _ ⋆ _) m5)
      have hmU := arbUnaryPre_of_disj hw40
        (by framecalc using hm5 : (ArbSlot (w + 160#64) ⋆ ArbAt st w _ ⋆ _) m5)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .ball (RatBall.point bx.mid), _, hwf, by framecalc using hmU, fun m6 hm6 => ?_⟩
      dsimp only
      have h := restDisjE hw40 (by framecalc using hm6 : (ArbUnaryRest st (w + 160#64) w _ ⋆ _) m6)
      have h := toMagSlotE (by framecalc using h : (MagAt mw _ ⋆ _) m6)
      have h := toArbSlotE (by framecalc using h : (ArbAt st w _ ⋆ _) m6)
      wp_unfold; refine hJk _ 1#64 m6 ⟨st, .ball (RatBall.point bx.mid), hwf,
        PoolState.Extends.refl st, Or.inr rfl, fun _ => ?_,
        by simp only [↓reduceIte]; framecalc using h⟩
      rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide, Rat.intCast_zero,
        CReal.ofRat_zero, CReal.zero_mul, CReal.sub_zero]; exact CReal.inBall_point bx.mid
    obtain ⟨amM5, amE5, _, _, hld50, hld51⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hm5 : (MagAt mw vam ⋆ _) m5))
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; exact hElseRun
    intro _ hJelse
    step_load; refine ⟨amM5, hld50, ?_⟩
    rw [wp_let_cmp_eq, wp_jnz]; dsimp only [Arg.val, liftCmp, evalBool_ne_bne, bne_iff_ne]
    fbranch hmNz hm0; rotate_left; · wp_unfold; exact hJelse trivial
    step_add; step_load; refine ⟨amE5, hld51, ?_⟩
    step_neg_sext
    rw [wp_let_cmp_eq, wp_jnz]; dsimp only [Arg.val, liftCmp, evalBool_sgt_eq]
    fbranch heGt heLe; rotate_left; · wp_unfold; exact hJelse trivial
    exact exp_k_reduce_wp (w := w) (wp_ := prec + 32#64)
      hOne hMul2 hLog2 hDiv hAdd hGetFloor hMulSi hSub hcap2 hpos2 hfit2 hwf
      (by framecalc using hm5) hJk (fun _ h => h)
      (fun _ _ _ h => by step_ptr_off; rw [hw3_40]; exact h)
      (fun _ _ _ h => by step_ptr_off; step_ptr_off; step_neg_sext; rw [hw3_40]; exact h)
      (fun _ _ _ _ h => by step_ptr_off; rw [hw1_40]; exact h)
      (fun _ _ _ _ h => by step_ptr_off; step_ptr_off; step_add; rw [hw2_40, hw1_40]; exact h)
      (fun _ _ _ _ h => by
        step_ptr_off; step_ptr_off; step_ptr_off; step_add; rw [hw2_40, hw3_40]; exact h)
      (fun _ _ _ _ hEx => by
        rcases hEx with ⟨v, hv, h⟩
        step_load; refine ⟨v, hv, ?_⟩; step_ptr_off; rw [hw2_40]; exact h)
      (fun _ _ _ _ _ h => by step_ptr_off; step_ptr_off; rw [hw2_40, hw1_40]; exact h)
      (fun _ _ _ h => by step_ptr_off; rw [hw2_40]; exact h)
  -- Step 2: Halving + Taylor loop
  intro _ k ok1 mA ⟨st1, vr0, hwf1, hExt1, hok101, hvr0In, hmA⟩; dsimp only [Blocks.get_here]
  let r0Target : CReal := CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2
  refine wp_join_vars2 (fun ok2 sHalv mB =>
      ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R sHalv ok2 mB)
    ?_ ?_; rotate_left
  · intro Jtay hJtay
    fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
      wp_unfold; exact hJtay 0#64 0#64 mA ⟨st1, .indet, .indet, .nan, none, hwf1,
        PoolState.Extends.refl st1, Or.inl rfl, by decide, Or.inr rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    refine exp_halve_loop_wp (w := w) hGetMag hMul2 hcap2 hpos2 hfit2 hwf1 (hvr0In rfl)
      (by framecalc using hmA) (fun _ h => by step_load; exact h)
      fun sHalv mH vr mv rv vam hshLe hrel hvrIn hmag hovf hmH => ?_
    obtain ⟨amM, amE, hwfAm, hvalAm, hldAm0, hldAm1⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hmH : (MagAt mw vam ⋆ _) mH))
    refine wp_join0_same (amM = 0#64 ∨ amE.toInt ≤ 0) ?_ ?_; rotate_left
    · intro _ hJok
      step_load; refine ⟨amM, hldAm0, ?_⟩
      fbranch hmNz hm0; rotate_left; · wp_unfold; exact hJok (Or.inl hm0)
      step_add; step_load; refine ⟨amE, hldAm1, ?_⟩
      step_sext
      fbranch hePos heLe0; rotate_left
      · wp_unfold; exact hJok (Or.inr heLe0)
      refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hmH, fun mI hmI => by
        dsimp only
        have h := toArfSlotE (by framecalc using hmI : (ArfAt st1 (w + 160#64) _ ⋆ _) mI)
        have h := toMagSlotE (by framecalc using h : (MagAt (w + 160#64 + 24#64) _ ⋆ _) mI)
        have h := toMagSlotE (by framecalc using h : (MagAt mw _ ⋆ _) mI)
        have h := toMagSlotE (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) mI)
        have h := arb_slot_pack (by framecalc using h :
          (ArfSlot (w + 160#64) ⋆ MagSlot (w + 160#64 + 24#64) ⋆ _) mI)
        have hmIR := expSlots_to_region mw w mI (by framecalc using h)
        obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
          hcap58 hscrPos hscrFit h400Le (by framecalc using hmIR :
            (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
              region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) mI)
        wp_unfold; exact ⟨hok1, hok2, (hQ 1#64 st1 .indet _ (Or.inr rfl) hwf1 hExt1).1
          rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (by framecalc using hctxF)⟩⟩
    intro _ hAmOk; dsimp only [Blocks.get_here]
    have hmvSmallOrHuge : ∀ u : Rat, mv = .finite u →
        u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs := by
      intro u hmu
      cases hvam : vam with
      | none => exact Or.inr (hovf u hmu hvam)
      | some qam =>
        left
        have hfin : amM ≠ magInfMan := fun h => by
          have := (magWord_val_is_inf_iff hwfAm).mpr h; rw [hvalAm, hvam] at this; cases this
        have hlt1 := magWord_lt_one_of_exp_le_zero hwfAm hfin hAmOk (hvalAm.trans hvam)
        rw [hmu, hvam] at hmag; simp only [ArfVal.absMagOpt, magLe] at hmag; grind
    have hmHms := toMagSlotE (by framecalc using hmH : (MagAt mw _ ⋆ _) mH)
    have hw54 : scrPtr + 80#64 + 200#64 ≠ scrPtr + 80#64 + 160#64 := by
      intro heq
      have h1 := arb_slot_unpack (by framecalc using hmHms :
        (ArbSlot (scrPtr + 80#64 + 200#64) ⋆ _) mH)
      obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using h1 :
        (ArfSlot (scrPtr + 80#64 + 200#64) ⋆ _) mH)
      obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu :
        (ArfAt st1 (scrPtr + 80#64 + 160#64) _ ⋆ _) mH)
      rw [heq] at hv
      exact arbTrans_sep_cell64_disjoint (by framecalc using hv :
        (cell64 (scrPtr + 80#64 + 160#64) _ ⋆ cell64 (scrPtr + 80#64 + 160#64) _ ⋆ _) mH)
    have hmH5 := arb_slot_unpack (by framecalc using hmHms :
      (ArbSlot (scrPtr + 80#64 + 200#64) ⋆ _) mH)
    have hmHpre : (ArfUnaryPre st1 (scrPtr + 80#64 + 200#64) (scrPtr + 80#64 + 160#64) mv ⋆
        MagSlot (scrPtr + 80#64 + 200#64 + 24#64) ⋆ MagAt (scrPtr + 80#64 + 160#64 + 24#64) rv ⋆
        MagAt (mw + 16#64) (some bx.rad) ⋆ MagSlot mw ⋆ MagSlot (mw + 32#64) ⋆
        MagSlot (mw + 48#64) ⋆ MagSlot (mw + 64#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
        ArbSlot (scrPtr + 80#64 + 40#64) ⋆ ArbSlot (scrPtr + 80#64 + 80#64) ⋆
        ArbSlot (scrPtr + 80#64 + 120#64) ⋆ ArbSlot (scrPtr + 80#64 + 240#64) ⋆
        ArbSlot (scrPtr + 80#64 + 280#64) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mH := by
      unfold ArfUnaryPre; simp only [hw54, ↓reduceIte]; framecalc using hmH5
    step_ptr_off; rw [hw5_40]; refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, mv, _, hwf1, by framecalc using hmHpre, fun mT0 hmT0 => ?_⟩; dsimp only
    unfold ArfUnaryRest at hmT0; simp only [hw54, ↓reduceIte] at hmT0
    step_ptr_off; step_add; rw [hw5_40]; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hmT0, fun mT1 hmT1 => ?_⟩; dsimp only
    obtain ⟨vu, hrelU, hmT1u⟩ := arbAt_pack_auto (by framecalc using hmT1 :
      (ArfAt st1 (w + 200#64) mv ⋆ MagAt (w + 200#64 + 24#64) (some 0) ⋆ _) mT1)
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hmT1u, fun mT2 hmT2 => ?_⟩; dsimp only
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hmT2, fun mT3 hmT3 => ?_⟩; dsimp only
    let maxJ : BitVec 64 := prec + 32#64 + 64#64
    have hmaxJN : maxJ.toNat = prec.toNat + 96 := by
      dsimp only [maxJ]; rw [BitVec.toNat_add, BitVec.toNat_add,
        show (32#64 : BitVec 64).toNat = 32 from rfl, show (64#64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hstopNeg : (BitVec.signExtend 64 (0 : BitVec 32) - (prec + 32#64 + 8#64)).toInt < 0 := by
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
      have ha : (prec + 32#64 + 8#64).toInt = (prec.toNat + 40 : Int) := by
        have hn : (prec + 32#64 + 8#64).toNat = prec.toNat + 40 := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
            show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [bv64_toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]; omega
      rw [bv64_toInt_sub_small (by rw [bv64_zero_toInt, ha]; omega)
        (by rw [bv64_zero_toInt, ha]; omega), bv64_zero_toInt, ha]; omega
    step_add; step_sext; step_sub; step_add
    refine wp_join_vars2 (fun okB _ mB =>
        ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R sHalv okB mB)
      (fun _ okB _ mB hP => by dsimp only [Blocks.get_here]; wp_unfold; exact hJtay okB sHalv mB hP)
      ?_
    intro Jbrk hJbrk
    refine wp_loop_group (ExpTaylorLoop ctx poolPtr scrPtr w res x maxJ st1 scrCap bx mv rv vu R)
      ?_ ?_
    · rintro L _ ⟨ok, j, ⟨⟩⟩ ml hBack
        ⟨stL, vterm, vsum, hwfL, hExtL, hok01, hj1, hjLe, rfl, hinvL, hml⟩
      dsimp only [Blocks.get_here]
      fbranch hokNz hok0; rotate_left
      · change ok = 0#64 at hok0; subst hok0
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
        wp_unfold; exact hJbrk 0#64 j ml ⟨stL, vr, .indet, mv, rv, hwfL, hExtL, Or.inl rfl,
          hshLe, hrel, fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
      have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hml
      exact exp_taylor_iter_wp (w := w) (wp_ := prec + 32#64) (sHalv := sHalv) (j := j)
        (stopExp := BitVec.signExtend 64 (0 : BitVec 32) - (prec + 32#64 + 8#64))
        hMul hDivSi hGetMag hMagAdd hMagMul2 hAdd hprec hcap2 hpos2 hfit2 hshLe hmaxJN hstopNeg
        hwfL hExtL hj1 hjLe hrel hrelU hvrIn hmvSmallOrHuge (hinvL rfl) hml hJbrk hBack
        (fun _ h => by step_ptr_off; rw [hw5_40]; exact h) (fun _ h => h)
        (fun _ h => by step_load; exact h) (fun _ h => h)
        (fun _ h => h) (fun _ h => h)
    · intro _ hL; wp_unfold
      refine hL maxJ.toNat (1#64, 1#64, ()) mT3
        ⟨st1, .ball (RatBall.point 1), .ball (RatBall.point 1),
        hwf1, PoolState.Extends.refl st1, Or.inr rfl, by decide,
        by dsimp only; rw [hmaxJN, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
        by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
        fun _ => ⟨fun u _ => ⟨by
            dsimp only; rw [show (1#64 : BitVec 64).toNat - 1 = 0 by decide, Rat.pow_zero,
              rat_one_div_fact0]; exact CReal.inBall_point 1,
          by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, expPartialSum_one]
             exact CReal.inBall_point 1⟩,
          fun _ => by rw [← CReal.ofRat_one]; exact CReal.inBall_point 1⟩,
        by simp only [↓reduceIte]; framecalc using hmT3⟩
  -- Step 3 & 4: `r->rad` widen + squaring loop + `2^k` + `x->rad` widen + `set_round`
  intro _ ok2 sHalv mB ⟨st2, vr, vsum0, mv, rv, hwf2, hExt2, hok201, hshLe, hrel, hsum0Spec, hmB⟩
  dsimp only [Blocks.get_here]
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  refine exp_r_widen_and_sq_wp (w := w) (wp_ := prec + 32#64)
    hMagIsZero hGetMag hMagAdd hExpm1 hMagMul hMul hcap2 hpos2 hfit2 hwf2 hok201 hshLe hrel
    hsum0Spec hmB (fun _ h => h)
    (fun _ _ hEx => by
      rcases hEx with ⟨v, hv, h⟩; step_load; refine ⟨v, hv, ?_⟩; step_ptr_off; rw [hm3_16]; exact h)
    (fun _ _ h => by step_ptr_off; step_ptr_off; step_add; rw [hm3_16]; exact h)
    (fun _ _ h => by step_ptr_off; step_add; rw [hm4_16]; exact h)
    (fun _ _ h => by step_ptr_off; step_ptr_off; rw [hm3_16, hm4_16]; exact h)
    (fun _ _ h => by step_add; step_add; exact h)
    fun ok3 _ mD st3 vsum2 hwf3 hExt3 hok301 hvsum2 hmD => ?_
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  exact exp_finalize_wp (w := w) hMul2 hFin hIndet hMagIsZero hGetMag hMagAdd hExpm1 hMagMul hSetRnd
    rfl hcap58 hscrPos hscrFit h400Le hcap2 hpos2 hfit2 hwf3 hExt13 hok301 hvsum2 hmD
    (fun _ h => h)
    (fun _ _ hEx => by
      rcases hEx with ⟨v, hv, h⟩; step_load; refine ⟨v, hv, ?_⟩; step_ptr_off; rw [hm3_16]; exact h)
    (fun _ _ h => by step_ptr_off; step_ptr_off; step_add; rw [hm3_16]; exact h)
    (fun _ _ h => by step_ptr_off; rw [hm4_16]; exact h)
    (fun _ _ h => by step_ptr_off; step_ptr_off; rw [hm3_16, hm4_16]; exact h)
    (fun _ _ h => by step_add; step_add; exact h) hQ

/-! ## 3. Shared Pure & Frame Helpers Exported for `ArbTransTrig` -/

theorem arbTrans_monoScRest {st st' : PoolState} {s c x : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st')
    (hm : (ArbSinCosRest st s c x v ⋆ R) m) : (ArbSinCosRest st' s c x v ⋆ R) m :=
  sep_mono (P' := ArbSinCosRest st' s c x v) (fun _ h => ArbSinCosRest.mono he h) hm
theorem arbTrans_monoOptArb {st st' : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st') (hm : (OptArbAt st p v ⋆ R) m) :
    (OptArbAt st' p v ⋆ R) m :=
  sep_mono (P' := OptArbAt st' p v) (fun _ h => OptArbAt.mono he h) hm
theorem arbTrans_rat_zero_sub_one : (0 : Rat) - 1 = -1 := by grind
theorem arbTrans_rat_inv_one : (1 : Rat)⁻¹ = 1 := by grind
theorem arbTrans_sc_tail_sub {s t : Rat} {target : CReal}
    (h : CReal.ofRat (s - t) ≤ target ∧ target ≤ CReal.ofRat (s + t)) :
    CReal.ofRat (-t) ≤ target - CReal.ofRat s ∧ target - CReal.ofRat s ≤ CReal.ofRat t := by
  obtain ⟨h1, h2⟩ := h; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  rw [CReal.ofRat_neg]; exact ⟨by grind, by grind⟩
theorem arbTrans_optArbSlot_ne_zero {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : p ≠ 0#64) (hm : (OptArbSlot p ⋆ R) m) : (ArbSlot p ⋆ R) m := by
  unfold OptArbSlot at hm; simp only [h, ↓reduceIte] at hm; exact hm
theorem arbTrans_arbAt_to_optArbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : p ≠ 0#64) (hm : (ArbAt st p v ⋆ R) m) :
    (OptArbAt st p v ⋆ R) m := by unfold OptArbAt; simp only [h, ↓reduceIte]; exact hm
theorem arbTrans_arbSlot_to_optArbSlot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : p ≠ 0#64) (hm : (ArbSlot p ⋆ R) m) : (OptArbSlot p ⋆ R) m := by
  unfold OptArbSlot; simp only [h, ↓reduceIte]; exact hm
theorem arbTrans_optArbSlot_eq_zero_to_at {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : p = 0#64) (hm : (OptArbSlot p ⋆ R) m) :
    (OptArbAt st p v ⋆ R) m := by
  unfold OptArbSlot at hm; unfold OptArbAt; simp only [h, ↓reduceIte] at hm ⊢; exact hm
theorem arbTrans_optArbAt_to_optArbSlot {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OptArbAt st p v ⋆ R) m) : (OptArbSlot p ⋆ R) m := by
  unfold OptArbAt at hm; unfold OptArbSlot
  by_cases h : p = 0#64 <;> simp only [h, ↓reduceIte] at hm ⊢
  · exact hm
  · exact toArbSlotE hm
theorem arbTrans_sinPartialSum_one (u : Rat) : sinPartialSum u 1 = u := by
  unfold sinPartialSum; simp only [ratSum, natFact, Nat.mul_zero, Nat.zero_add, Rat.pow_one]
  rw [show (if (0 : Nat) % 2 = 1 then (-1 : Rat) else 1) = 1 by decide,
    show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.zero_add, Rat.div_def,
    arbTrans_rat_inv_one, Rat.mul_one]
theorem arbTrans_cosPartialSum_one (u : Rat) : cosPartialSum u 1 = 1 := by
  unfold cosPartialSum; simp only [ratSum, natFact, Nat.mul_zero, Rat.pow_zero]
  rw [show (if (0 : Nat) % 2 = 1 then (-1 : Rat) else 1) = 1 by decide,
    show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.zero_add, Rat.div_def,
    arbTrans_rat_inv_one, Rat.mul_one]
theorem arbTrans_sinPartialSum_succ (u : Rat) (j : Nat) :
    sinPartialSum u (j + 1) =
      if j % 2 = 1 then sinPartialSum u j - u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)
      else sinPartialSum u j + u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat) := by
  unfold sinPartialSum; simp only [ratSum]; split <;> grind
theorem arbTrans_cosPartialSum_succ (u : Rat) (j : Nat) :
    cosPartialSum u (j + 1) =
      if j % 2 = 1 then cosPartialSum u j - u ^ (2 * j) / (natFact (2 * j) : Rat)
      else cosPartialSum u j + u ^ (2 * j) / (natFact (2 * j) : Rat) := by
  unfold cosPartialSum; simp only [ratSum]; split <;> grind
theorem arbTrans_sin_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    u ^ (2 * j - 1) / (natFact (2 * j - 1) : Rat) * (u * u) /
      (((2 * j) * (2 * j + 1) : Nat) : Rat) =
      u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat) := by
  have hpow : u ^ (2 * j - 1) * (u * u) = u ^ (2 * j + 1) := by
    rw [show 2 * j + 1 = (2 * j - 1) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
  have hfact : natFact (2 * j + 1) = ((2 * j) * (2 * j + 1)) * natFact (2 * j - 1) := by
    have h2 : 2 * j = (2 * j - 1) + 1 := by omega
    conv => lhs; rw [show 2 * j + 1 = 2 * j + 1 from rfl, natFact, h2, natFact]
    rw [← Nat.mul_assoc]; congr 1
    rw [show 2 * j - 1 + 1 = 2 * j by omega, Nat.mul_comm]
  rw [hfact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  have : u ^ (2 * j - 1) * (natFact (2 * j - 1) : Rat)⁻¹ * (u * u) =
      (u ^ (2 * j - 1) * (u * u)) * (natFact (2 * j - 1) : Rat)⁻¹ := by grind
  rw [this, hpow]; grind
theorem arbTrans_cos_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    u ^ (2 * j - 2) / (natFact (2 * j - 2) : Rat) * (u * u) /
      (((2 * j - 1) * (2 * j) : Nat) : Rat) =
      u ^ (2 * j) / (natFact (2 * j) : Rat) := by
  have hpow : u ^ (2 * j - 2) * (u * u) = u ^ (2 * j) := by
    rw [show 2 * j = (2 * j - 2) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
  have hfact : natFact (2 * j) = ((2 * j - 1) * (2 * j)) * natFact (2 * j - 2) := by
    have h1 : 2 * j = (2 * j - 1) + 1 := by omega
    have h2 : 2 * j - 1 = (2 * j - 2) + 1 := by omega
    conv => lhs; rw [h1, natFact, h2, natFact]
    rw [← Nat.mul_assoc]; congr 1
    rw [show 2 * j - 2 + 1 = 2 * j - 1 by omega, show 2 * j - 1 + 1 = 2 * j by omega, Nat.mul_comm]
  rw [hfact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  have : u ^ (2 * j - 2) * (natFact (2 * j - 2) : Rat)⁻¹ * (u * u) =
      (u ^ (2 * j - 2) * (u * u)) * (natFact (2 * j - 2) : Rat)⁻¹ := by grind
  rw [this, hpow]; grind
theorem arbTrans_bv64_and3_eq_emod4 (k : BitVec 64) :
    ((k &&& 3#64).toNat : Int) = k.toInt.emod 4 := by
  have hand : (k &&& 3#64).toNat = k.toNat % 4 := by
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hmodEq : ∀ x : Int, x.emod 4 = x % 4 := fun _ => rfl
  rw [hand, hmodEq]; have hcond := k.toInt_eq_toNat_cond
  split at hcond <;> (rw [hcond]; omega)
theorem arbTrans_sin_denom_toInt {j : BitVec 64} (hhi : j.toNat ≤ 2 ^ 29 + 1) :
    ((2#64 * j) * (2#64 * j + 1#64)).toInt =
      (((2 * j.toNat) * (2 * j.toNat + 1) : Nat) : Int) := by
  have h2j : (2#64 * j).toNat = 2 * j.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h2j1 : (2#64 * j + 1#64).toNat = 2 * j.toNat + 1 := by
    rw [BitVec.toNat_add, h2j, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hlt : (2 * j.toNat) * (2 * j.toNat + 1) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show 2 * j.toNat ≤ 2 ^ 31 by omega)
      (show 2 * j.toNat + 1 ≤ 2 ^ 31 by omega)) (by decide)
  have hN : ((2#64 * j) * (2#64 * j + 1#64)).toNat = (2 * j.toNat) * (2 * j.toNat + 1) := by
    rw [BitVec.toNat_mul, h2j, h2j1, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_toInt_eq_toNat_of_lt (by rw [hN]; exact hlt), hN]
theorem arbTrans_cos_denom_toInt {j : BitVec 64} (hj : 1 ≤ j.toNat) (hhi : j.toNat ≤ 2 ^ 29 + 1) :
    ((2#64 * j - 1#64) * (2#64 * j)).toInt =
      (((2 * j.toNat - 1) * (2 * j.toNat) : Nat) : Int) := by
  have h2j : (2#64 * j).toNat = 2 * j.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h2jm : (2#64 * j - 1#64).toNat = 2 * j.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [h2j, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)), h2j]; rfl
  have hlt : (2 * j.toNat - 1) * (2 * j.toNat) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show 2 * j.toNat - 1 ≤ 2 ^ 31 by omega)
      (show 2 * j.toNat ≤ 2 ^ 31 by omega)) (by decide)
  have hN : ((2#64 * j - 1#64) * (2#64 * j)).toNat = (2 * j.toNat - 1) * (2 * j.toNat) := by
    rw [BitVec.toNat_mul, h2jm, h2j, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_toInt_eq_toNat_of_lt (by rw [hN]; exact hlt), hN]
theorem arbTrans_sc_taylor_tail_sound {u : Rat} {m : Nat} {vsum vsum' : ArbVal} {vtb : Option Rat}
    {tbm tbe : BitVec 64} {target psum : CReal}
    (hadd : ∀ (b : RatBall) (e : Rat), vsum = .ball b → vtb = some e →
      match vsum' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hnone : vtb = none → vsum' = .indet) (hind : vsum = .indet → vsum' = .indet)
    (hu : u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs)
    (hm2 : 2 ≤ m) (hmHi : m ≤ 2 ^ 30)
    (hwfTb : MagWord.Wf tbm tbe) (hvalTb : MagWord.val tbm tbe = vtb)
    (htbGe : magLe (some (u.abs ^ m / (natFact m : Rat))) vtb)
    (hsum : vsum.contains psum)
    (htail : u.abs < 1 →
      CReal.ofRat (-(u.abs ^ m / (natFact m : Rat))) ≤ target - psum ∧
      target - psum ≤ CReal.ofRat (u.abs ^ m / (natFact m : Rat))) :
    vsum'.contains target := by
  rcases hu with huLt1 | huHuge
  · have ht := htail huLt1
    have h := arb_widen_ball_rad hsum hadd hnone hind (δ := target - psum) (fun e he => by
      rw [he] at htbGe; simp only [magLe] at htbGe
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) ht.1,
        CReal.le_trans ht.2 ((CReal.ofRat_le_iff _ _).mpr htbGe)⟩)
    rwa [arbTrans_creal_add_sub] at h
  · have hge : magLe (some (dyadicVal 1 magExpBound))
        (some (u.abs ^ m / (natFact m : Rat))) := taylor_term_ge_expBound huHuge hm2 hmHi
    have hge' := magLe_trans hge htbGe
    have hvtbN : vtb = none :=
      hvalTb.symm.trans (magWord_eq_none_of_ge_expBound hwfTb (hvalTb.symm ▸ hge'))
    rw [hnone hvtbN]; trivial
theorem arbTrans_rat_div_fact_abs (u : Rat) (m : Nat) :
    (u ^ m / (natFact m : Rat)).abs = u.abs ^ m / (natFact m : Rat) := by
  have hfpos : 0 < natFact m := by
    induction m with | zero => decide | succ r ih => exact Nat.mul_pos (Nat.succ_pos r) ih
  rw [Rat.div_def, Rat.div_def, arbTrans_rat_abs_mul, arbTrans_rat_abs_pow,
    Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hfpos)))]
theorem arbTrans_sc_widen_lipschitz {vs vs' vc vc' : ArbVal} {x0 y0 : CReal} {vr : Option Rat}
    (hs : vs.contains (cSin x0)) (hc : vc.contains (cCos x0))
    (hxy : ∀ r : Rat, vr = some r →
      0 ≤ r ∧ CReal.ofRat (-r) ≤ y0 - x0 ∧ y0 - x0 ≤ CReal.ofRat r)
    (haddS : ∀ (b : RatBall) (e : Rat), vs = .ball b → vr = some e →
      match vs' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hnoneS : vr = none → vs' = .indet) (hindS : vs = .indet → vs' = .indet)
    (haddC : ∀ (b : RatBall) (e : Rat), vc = .ball b → vr = some e →
      match vc' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hnoneC : vr = none → vc' = .indet) (hindC : vc = .indet → vc' = .indet) :
    vs'.contains (cSin y0) ∧ vc'.contains (cCos y0) := by
  constructor
  · have h := arb_widen_ball_rad hs haddS hnoneS hindS (δ := cSin y0 - cSin x0)
      (fun e he => cSin_lipschitz (hxy e he).1 (hxy e he).2)
    rwa [arbTrans_creal_add_sub] at h
  · have h := arb_widen_ball_rad hc haddC hnoneC hindC (δ := cCos y0 - cCos x0)
      (fun e he => cCos_lipschitz (hxy e he).1 (hxy e he).2)
    rwa [arbTrans_creal_add_sub] at h
theorem arbTrans_sc_quadrant_sound {vsv vcv vrs vrc : ArbVal} {r0 : CReal} {k : BitVec 64}
    (hsv : vsv.contains (cSin r0)) (hcv : vcv.contains (cCos r0))
    (hq :
      ((k &&& 3#64) = 0#64 ∧ vrs = vsv ∧ vrc = vcv) ∨
      ((k &&& 3#64) = 1#64 ∧ vrs = vcv ∧ vrc = vsv.neg) ∨
      ((k &&& 3#64) = 2#64 ∧ vrs = vsv.neg ∧ vrc = vcv.neg) ∨
      ((k &&& 3#64) = 3#64 ∧ vrs = vcv.neg ∧ vrc = vsv)) :
    let θ := r0 + CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi)
    vrs.contains (cSin θ) ∧ vrc.contains (cCos θ) := by
  dsimp only; have hQ := cSin_cCos_quadrant r0 k.toInt
  have hmod := arbTrans_bv64_and3_eq_emod4 k
  rcases hq with ⟨h0, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩
  · have he : k.toInt.emod 4 = 0 := by rw [← hmod, h0]; decide
    obtain ⟨hs, hc⟩ := hQ.1 he; rw [hs, hc]; exact ⟨hsv, hcv⟩
  · have he : k.toInt.emod 4 = 1 := by rw [← hmod, h1]; decide
    obtain ⟨hs, hc⟩ := hQ.2.1 he; rw [hs, hc]; exact ⟨hcv, arbVal_contains_neg hsv⟩
  · have he : k.toInt.emod 4 = 2 := by rw [← hmod, h2]; decide
    obtain ⟨hs, hc⟩ := hQ.2.2.1 he; rw [hs, hc]
    exact ⟨arbVal_contains_neg hsv, arbVal_contains_neg hcv⟩
  · have he : k.toInt.emod 4 = 3 := by rw [← hmod, h3]; decide
    obtain ⟨hs, hc⟩ := hQ.2.2.2 he; rw [hs, hc]; exact ⟨arbVal_contains_neg hcv, hsv⟩

end

end LeanQbe.T.Examples.Flint.Proofs
