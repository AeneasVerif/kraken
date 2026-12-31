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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas

/-!
# FrameCalc WP Proofs for `arb_mag_expm1_upper` & `arb_exp` (`2` Fns) (`Proofs/ArbTrans.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_mag_expm1_upper` and `arb_exp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.Arb LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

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

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem ex_ne01 : (0#64 : BitVec 64) ≠ 1#64 := by decide
private theorem ex_rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem ex_rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 (by decide)]
private theorem ex_rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun he => Rat.not_lt.mpr (he ▸ h2) h1
private theorem ex_rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun he => Rat.not_lt.mpr (he ▸ h1) h2
private theorem ex_rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (Rat.add_le_add_right (c := -a + -b)).mpr h
  rwa [show a + (-a + -b) = -b + (a + -a) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero,
    show b + (-a + -b) = -a + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem ex_rat_neg_le_zero {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := ex_rat_neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem ex_rat_le_abs (a : Rat) : a ≤ a.abs := by
  unfold Rat.abs; split
  · exact Rat.le_refl
  · rename_i hn; have hlt : a < 0 := Rat.not_le.mp hn
    have h1 := ex_rat_neg_le_neg (Rat.le_of_lt hlt)
    rw [Rat.neg_zero] at h1
    exact Rat.le_trans (Rat.le_of_lt hlt) h1
private theorem ex_rat_abs_add_eq_zero {a b : Rat} (hb : 0 ≤ b) (hle : ¬ (0 < a.abs + b)) :
    a = 0 ∧ b = 0 := by
  have h0 : a.abs + b ≤ 0 := Rat.not_lt.mp hle
  have ha0 : a.abs ≤ 0 := Rat.le_trans (by
    have h := (Rat.add_le_add_left (c := a.abs)).mpr hb; rwa [Rat.add_zero] at h) h0
  have hb0 : b ≤ 0 := Rat.le_trans (by
    have h := (Rat.add_le_add_right (c := b)).mpr (Rat.abs_nonneg (x := a))
    rwa [Rat.zero_add] at h) h0
  have ha : a = 0 := by
    unfold Rat.abs at ha0; split at ha0
    · rename_i hnn; exact Rat.le_antisymm ha0 hnn
    · rename_i hn
      have h1 := ex_rat_neg_le_neg ha0; rw [Rat.neg_neg, Rat.neg_zero] at h1; exact absurd h1 hn
  exact ⟨ha, Rat.le_antisymm hb0 hb⟩
private theorem ex_creal_neg_le_neg {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  have h1 := CReal.add_le_add_left (c := -a + -b) h
  rwa [show -a + -b + a = -b + (a + -a) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero,
    show -a + -b + b = -a + (b + -b) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem ex_creal_sub_bounds {a d r : CReal} (h1 : a - d ≤ r) (h2 : r ≤ a + d) :
    -d ≤ r - a ∧ r - a ≤ d := by
  refine ⟨?_, ?_⟩
  · have h := CReal.add_le_add_left (c := -a) h1
    rwa [CReal.sub_eq_add_neg, show -a + (a + -d) = -d + (-a + a) by ac_rfl,
      CReal.neg_add_cancel, CReal.add_zero, CReal.add_comm (-a) r, ← CReal.sub_eq_add_neg] at h
  · have h := CReal.add_le_add_left (c := -a) h2
    rwa [show -a + (a + d) = d + (-a + a) by ac_rfl, CReal.neg_add_cancel, CReal.add_zero,
      CReal.add_comm (-a) r, ← CReal.sub_eq_add_neg] at h
private theorem ex_creal_sub_nonneg {a b : CReal} (h : a ≤ b) : (0 : CReal) ≤ b - a := by
  have h1 := CReal.add_le_add_left (c := -a) h
  rwa [CReal.neg_add_cancel, CReal.add_comm (-a) b, ← CReal.sub_eq_add_neg] at h1
private theorem ex_bv_ne_add {w a b : BitVec 64} (h : a ≠ b) : w + a ≠ w + b := fun he =>
  h (by have h' := congrArg (· - w) he; rw [BitVec.add_comm w a, BitVec.add_sub_cancel,
    BitVec.add_comm w b, BitVec.add_sub_cancel] at h'; exact h')
private theorem ex_bv_add_ne0 {w a : BitVec 64} (h : a ≠ 0#64) : w + a ≠ w := by
  simpa only [BitVec.add_zero] using ex_bv_ne_add (w := w) h
private theorem ex_binPre_disj {st : PoolState} {res a b : BitVec 64} {va vb : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hra : res ≠ a) (hrb : res ≠ b) (hab : a ≠ b)
    (hm : (ArbSlot res ⋆ ArbAt st a va ⋆ ArbAt st b vb ⋆ R) m) :
    (ArbBinPre st res a b va vb ⋆ R) m := by
  unfold ArbBinPre; simp only [hra, hrb, hab, ↓reduceIte]; fperm hm
private theorem ex_binPre_left {st : PoolState} {a b : BitVec 64} {va vb : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hab : a ≠ b)
    (hm : (ArbAt st a va ⋆ ArbAt st b vb ⋆ R) m) : (ArbBinPre st a a b va vb ⋆ R) m := by
  unfold ArbBinPre; simp only [hab, ↓reduceIte]; fperm hm
private def eSext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (n : Nat)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  .let_ { code := .sext 32 64, args := (Arg.imm (BitVec.ofNat 32 n), ()) } fun p => k p.1
private def eNegSext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (n : Nat)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  .let_ { code := .neg i32, args := (Arg.imm (BitVec.ofNat 32 n), ()) } fun n1 =>
  .let_ { code := .sext 32 64, args := (Arg.var n1.1, ()) } fun p => k p.1
private def eAdd {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a : V i64) (imm : BitVec 64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  .let_ { code := .add i64, args := (Arg.var a, Arg.imm imm, ()) } fun p => k p.1
private def eIdx {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (base : V i64) (idx : Nat)
    (sz : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  eSext idx fun p1 => .let_ { code := .mul i64, args := (Arg.var p1, Arg.imm sz, ()) } fun p2 =>
  .let_ { code := .add i64, args := (Arg.var base, Arg.var p2.1, ()) } fun p3 => k p3.1
private def eJnzEq0 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (v : V i64)
    (t f : Expr V L rs) : Expr V L rs :=
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var v, Arg.imm 0, ()) } fun c =>
  .jnz (Arg.var c.1) t f
private def eJnzNe0 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (v : V i64)
    (t f : Expr V L rs) : Expr V L rs :=
  .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var v, Arg.imm 0, ()) } fun c =>
  .jnz (Arg.var c.1) t f
private def eRestRet {V : Ty → Type} {L : List Ty → Type} (ctx s0 c0 : V i64) (ret : Arg V i64) :
    Expr V L [i64] :=
  eAdd ctx 8 fun a8 => .store (Arg.var s0) (Arg.var a8) <|
  eAdd ctx 16 fun a16 => .store (Arg.var c0) (Arg.var a16) <| .ret (ret, ())
private def eC1 {V : Ty → Type} {L : List Ty → Type} (f : String) (a : V i64)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64]) (bs := []) f (Arg.var a, ()) fun _ => k
private def eC2 {V : Ty → Type} {L : List Ty → Type} (f : String) (a b : V i64)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64]) (bs := []) f (Arg.var a, Arg.var b, ()) fun _ => k
private def eC3 {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c : V i64)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64]) (bs := []) f (Arg.var a, Arg.var b, Arg.var c, ()) fun _ => k
private def eC1r {V : Ty → Type} {L : List Ty → Type} (f : String) (a : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64]) (bs := [i64]) f (Arg.var a, ()) fun r => k r.1
private def eC2r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) f (Arg.var a, Arg.var b, ()) fun r => k r.1
private def eC3r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64]) (bs := [i64]) f (Arg.var a, Arg.var b, Arg.var c, ()) fun r => k r.1
private def eC4r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c d : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) f
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) fun r => k r.1
private def eC5r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c d e : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) f
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) fun r => k r.1

public section
theorem arbTrans_monoArf {st st' : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st') (hm : (ArfAt st p v ⋆ R) m) :
    (ArfAt st' p v ⋆ R) m :=
  sep_mono (P' := ArfAt st' p v) (fun _ h => ArfAt.mono he h) hm
theorem arbTrans_arbSlot_ne_arbAt {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arb_slot_unpack (fperm% hm)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (fperm% hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨u0, _, _, hu⟩ := arfSlot_unpack (fperm% ha : (ArfSlot p ⋆ _) m)
  obtain ⟨v0, _, _, _, hv⟩ := arfAt_unpack (fperm% hu : (ArfAt st p _ ⋆ _) m)
  exact arbTrans_sep_cell64_disjoint (fperm% hv : (cell64 p u0 ⋆ cell64 p v0 ⋆ _) m)
theorem arbTrans_arbAt_ne_arbAt {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  have h := toArbSlotE (fperm% hm : (ArbAt st p vp ⋆ _) m)
  exact arbTrans_arbSlot_ne_arbAt (fperm% h : (ArbSlot p ⋆ ArbAt st q vq ⋆ _) m)
theorem arbTrans_arbVal_eq_indet_of_all {v : ArbVal} (h : ∀ r : CReal, v.contains r) :
    v = .indet := by
  cases v with
  | indet => rfl
  | ball b =>
    have h1 := (h (CReal.ofRat (b.mid + b.rad + 1))).2
    have h2 := (Rat.add_le_add_right (c := -(b.mid + b.rad))).mpr ((CReal.ofRat_le_iff _ _).mp h1)
    rw [show b.mid + b.rad + 1 + -(b.mid + b.rad) = 1 + (b.mid + b.rad + -(b.mid + b.rad)) by
        ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero] at h2
    exact absurd h2 (by decide)
end
private abbrev monoArfE := @arbTrans_monoArf
private abbrev arbSlot_ne_arbAt_e := @arbTrans_arbSlot_ne_arbAt
private abbrev arbAt_ne_arbAt_e := @arbTrans_arbAt_ne_arbAt
private abbrev arbVal_eq_indet_of_all_e := @arbTrans_arbVal_eq_indet_of_all
private theorem expPartialSum_one (u : Rat) : expPartialSum u 1 = 1 := by
  unfold expPartialSum; simp only [ratSum, natFact, Rat.pow_zero]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.zero_add, Rat.div_def, ex_rat_inv_one, Rat.mul_one]
private theorem expPartialSum_succ (u : Rat) (j : Nat) :
    expPartialSum u (j + 1) = expPartialSum u j + u ^ j / (natFact j : Rat) := by
  unfold expPartialSum; simp [ratSum]
private theorem exp_term_step (u : Rat) (j : Nat) :
    u ^ j / (natFact j : Rat) * u / ((j + 1 : Nat) : Rat) =
      u ^ (j + 1) / (natFact (j + 1) : Rat) := by
  have h1 : natFact (j + 1) = (j + 1) * natFact j := rfl
  rw [h1, Rat.natCast_mul, Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  ac_rfl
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
        | some qc =>
          simp only [magAddOpt, magLe] at h1 h2 ⊢
          exact Rat.le_trans ((Rat.add_le_add_right (c := qc)).mpr h1) h2
private def ArbValRelE (v : ArbVal) (mv : ArfVal) (rv : Option Rat) : Prop :=
  match v with
  | .ball b => mv = .finite b.mid ∧ rv = some b.rad
  | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none
private theorem rat_zpow2_mono {a b : Int} (hab : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  have hpow : (1 : Rat) ≤ (2 : Rat) ^ (b - a).toNat := by
    induction (b - a).toNat with
    | zero => simp [Rat.pow_zero]
    | succ n ih =>
      rw [Rat.pow_succ]
      have h1 := Rat.mul_le_mul_of_nonneg_left (by decide : (1 : Rat) ≤ 2)
        (Rat.pow_nonneg (a := (2 : Rat)) (n := n) (by decide))
      rw [Rat.mul_one] at h1; exact Rat.le_trans ih h1
  have h1 : (2 : Rat) ^ (b - a) = (2 : Rat) ^ (b - a).toNat := by
    have heq : b - a = ((b - a).toNat : Int) := (Int.toNat_of_nonneg (Int.sub_nonneg.mpr hab)).symm
    conv => lhs; rw [heq]
    exact Rat.zpow_natCast (2 : Rat) (b - a).toNat
  have hpos : (0 : Rat) < (2 : Rat) ^ a := Rat.zpow_pos (a := (2 : Rat)) (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_left (h1 ▸ hpow) (Rat.le_of_lt hpos)
  rw [Rat.mul_one, ← Rat.zpow_add (by decide), Int.add_comm a (b - a), Int.sub_add_cancel] at h2
  exact h2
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
      (dyadicVal_gt_zero_iff 1 _).mpr (by decide)
    exact Rat.not_lt.mpr (hq0 ▸ hge) hpos
  have hfin : man ≠ magInfMan := fun h => by
    have := (magWord_val_is_inf_iff hwf).mpr h; rw [hval] at this; cases this
  have hnb := magWord_wf_normal_e hwf hmNz hfin
  have hqEq : q = dyadicVal (man.toNat : Int) (exp.toInt - 30) := by
    have hv := magWord_val_normal_e (exp := exp) hmNz hfin; rw [hval] at hv
    exact Option.some.inj hv
  refine ⟨hmNz, Classical.byContradiction fun hlt => ?_⟩
  have hexpLe : exp.toInt ≤ magExpBound - 1 := Int.le_sub_one_of_lt (Int.not_le.mp hlt)
  have hqLt : q < dyadicVal 1 (magExpBound - 1) := by
    rw [hqEq, dyadicVal_eq_mul_zpow, dyadicVal_eq_mul_zpow, Rat.intCast_one, Rat.one_mul]
    have hmLt : ((man.toNat : Int) : Rat) < (2 : Rat) ^ (30 : Int) := by
      have h1 : ((man.toNat : Nat) : Rat) < ((2 ^ 30 : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr (by unfold magLimbTop at hnb; exact hnb.2.1)
      rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast] at h1
      simpa [Rat.intCast_natCast] using h1
    have h1 := Rat.mul_lt_mul_of_pos_right hmLt
      (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := exp.toInt - 30))
    have h2 : (2 : Rat) ^ (30 : Int) * (2 : Rat) ^ (exp.toInt - 30) = (2 : Rat) ^ exp.toInt := by
      rw [← Rat.zpow_add (by decide), Int.add_comm (30 : Int) _, Int.sub_add_cancel]
    exact ex_rat_lt_of_lt_of_le (h2 ▸ h1) (rat_zpow2_mono hexpLe)
  exact Rat.not_le.mpr hqLt hge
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
      have h0 := ex_rat_abs_add_eq_zero b.rad_nonneg hle
      exact hsumPos.2 (ArbVal.isZero_eq_zero rfl h0.1 h0.2 hsum).symm
    have h := arb_widen_ball_rad hsum hadd hnone hind (δ := cExp y0 - cExp x0) (fun qtb hqtb => by
      subst hqtb
      cases vem with
      | none =>
        cases vexpm1 with
        | none => simp [magMulOpt, magLe] at htb
        | some qe =>
          by_cases hqe0 : qe = 0
          · have hlip := cExp_lipschitz_rel hradNn (hexpm1 0 (by rw [hqe0])) hxy
            rw [CReal.ofRat_zero, CReal.mul_zero, CReal.neg_zero] at hlip
            have hqtbNn : 0 ≤ qtb := by
              simp only [magMulOpt, hqe0, ↓reduceIte, magLe] at htb; exact htb
            exact ⟨CReal.le_trans (by
                rw [← CReal.ofRat_zero]
                exact (CReal.ofRat_le_iff _ 0).mpr (ex_rat_neg_le_zero hqtbNn)) hlip.1,
              CReal.le_trans hlip.2 (by
                rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff 0 _).mpr hqtbNn)⟩
          · simp [magMulOpt, hqe0, magLe] at htb
      | some qem =>
        have hqemGe : b.mid.abs + b.rad ≤ qem := hem b rfl
        have hqemNz : qem ≠ 0 := Rat.ne_of_gt (ex_rat_lt_of_lt_of_le hbmPos hqemGe)
        cases vexpm1 with
        | none => simp [magMulOpt, hqemNz, magLe] at htb
        | some qe =>
          simp only [magMulOpt, magLe] at htb
          have hlip := cExp_lipschitz_rel hradNn (hexpm1 qe rfl) hxy
          have hexpLe : cExp x0 ≤ CReal.ofRat qem := by
            have h1 : b.mid + b.rad ≤ qem :=
              Rat.le_trans ((Rat.add_le_add_right (c := b.rad)).mpr (ex_rat_le_abs b.mid)) hqemGe
            exact CReal.le_trans hsum.2 ((CReal.ofRat_le_iff _ _).mpr h1)
          have hqeNn : 0 ≤ qe := by
            have h1 : (0 : CReal) ≤ cExp (CReal.ofRat rad) - 1 := by
              have hrad0' : (0 : CReal) ≤ CReal.ofRat rad := by
                rw [← CReal.ofRat_zero]; exact (CReal.ofRat_le_iff 0 _).mpr hradNn
              have hle1 : (1 : CReal) ≤ cExp (CReal.ofRat rad) :=
                CReal.le_trans (by simpa only [CReal.add_zero] using
                  CReal.add_le_add_left (c := 1) hrad0') (one_add_le_cExp_of_nonneg_staged hrad0')
              exact ex_creal_sub_nonneg hle1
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
  have hreNn : 0 ≤ re.toInt := Int.le_of_lt hrePos
  have hreNatLe : re.toInt.toNat ≤ 30 := Int.toNat_le.mpr hreLe
  have hshN : (30#64 - re).toNat = 30 - re.toInt.toNat := by
    have h30 : (30#64 : BitVec 64).toInt = 30 := by decide
    have hi := bv64_toInt_sub_small (a := 30#64) (c := re)
      (by rw [h30]; exact Int.le_trans (by decide) (Int.sub_le_sub_left hreLe 30))
      (by rw [h30]; exact Int.lt_of_le_of_lt (Int.sub_le_sub_left hreNn 30) (by decide))
    rw [h30] at hi
    have hnn : 0 ≤ (30#64 - re).toInt := hi ▸ Int.sub_nonneg.mpr hreLe
    have hcond := (30#64 - re).toInt_eq_toNat_cond
    split at hcond
    · have h1 : ((30#64 - re).toNat : Int) = 30 - re.toInt := hcond.symm.trans hi
      have h2 : ((30 - re.toInt.toNat : Nat) : Int) = 30 - re.toInt := by
        rw [Int.ofNat_sub hreNatLe, Int.toNat_of_nonneg hreNn]; rfl
      exact Int.ofNat.inj (h1.trans h2.symm)
    · rename_i hge
      have hlt : (30#64 - re).toInt < 0 := by
        rw [hcond]
        have h := Int.add_lt_add_right
          (Int.ofNat_lt.mpr (30#64 - re).isLt) (-((2 ^ 64 : Nat) : Int))
        rwa [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, Int.sub_self] at h
      exact absurd hlt (Int.not_lt.mpr hnn)
  have hshrN : (rm >>> ((30#64 - re).toNat % 64)).toNat = rm.toNat / 2 ^ (30 - re.toInt.toNat) := by
    rw [hshN, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 30 _) (by decide)),
      bv64_shr_toNat_eq]
  have hcN : ((rm >>> ((30#64 - re).toNat % 64)) + 1#64).toNat =
      rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1 := by
    rw [BitVec.toNat_add, hshrN, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.le_trans (Nat.div_le_self _ _)
          (Nat.le_of_lt (by unfold magLimbTop at hnb; exact hnb.2.1))) 1)
        (by decide))]
  have hqEq : q = dyadicVal (rm.toNat : Int) (re.toInt - 30) := by
    have hv := magWord_val_normal_e (exp := re) hmNz hfin; rw [hval] at hv; exact Option.some.inj hv
  rw [hqEq, hcN, dyadicVal_eq_mul_zpow]
  have hdivNat : rm.toNat ≤
      (rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1) * 2 ^ (30 - re.toInt.toNat) := by
    have h1 := Nat.div_add_mod rm.toNat (2 ^ (30 - re.toInt.toNat))
    have h2 := Nat.mod_lt rm.toNat (Nat.two_pow_pos (30 - re.toInt.toNat))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (rm.toNat / _) _]
    conv => lhs; rw [← h1]
    exact Nat.add_le_add_left (Nat.le_of_lt h2) _
  have hdivRat : ((rm.toNat : Int) : Rat) ≤
      ((rm.toNat / 2 ^ (30 - re.toInt.toNat) + 1 : Nat) : Rat) *
        ((2 ^ (30 - re.toInt.toNat) : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.mpr hdivNat
    rw [Rat.intCast_natCast]; simpa [Rat.natCast_mul] using this
  have hmul := Rat.mul_le_mul_of_nonneg_right hdivRat
    (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat)) (by decide) (n := re.toInt - 30)))
  have hcancel : ((2 ^ (30 - re.toInt.toNat) : Nat) : Rat) * (2 : Rat) ^ (re.toInt - 30) = 1 := by
    have hexp0 : ((30 - re.toInt.toNat : Nat) : Int) + (re.toInt - 30) = 0 := by
      rw [Int.ofNat_sub hreNatLe, Int.toNat_of_nonneg hreNn]
      change (30 - re.toInt) + (re.toInt - 30) = 0
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
        Int.add_left_comm (-re.toInt) re.toInt (-30), ← Int.add_assoc re.toInt,
        ← Int.sub_eq_add_neg (a := re.toInt), Int.sub_self, Int.zero_add,
        ← Int.sub_eq_add_neg, Int.sub_self]
    rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast,
      ← Rat.zpow_add (by decide), hexp0]; rfl
  rw [Rat.mul_assoc, hcancel, Rat.mul_one] at hmul; exact hmul
private theorem expUnpackArb_to_slot {st : PoolState} {p : BitVec 64} {mv : ArfVal}
    {rv : Option Rat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ P) m) : (ArbSlot p ⋆ P) m := by
  fsep_apply [toArfSlotE (p := p), toMagSlotE (p := (p + 24#64))] at hm
  have h := hm
  exact arb_slot_pack (fperm% h : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ _) m)
private theorem expSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      MagSlot (mw + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
      ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ P) m') :
    (region mw 80 ⋆ region w 320 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 5 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc]; fperm hm' :
      (arbTrans_magSlots mw 5 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 8 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; fperm h1 :
      (arbTrans_arbSlots w 8 ⋆ _) m')
  fperm h2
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
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨rm, hldr0, ?_⟩
  fbranch hrm0 hrmNz
  · have hvr0 : vr = some 0 := by
      rw [hrm0] at hvalR
      exact hvalR.symm.trans (by
        unfold MagWord.val; simp [show (0#64 : BitVec 64) ≠ magInfMan by decide])
    refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
    refine ⟨R, hm, fun m1 hm1 => by
      fsteps_straight; refine hQ (some 0) m1 (fun rq e h1 h2 => ?_)
        (fun h => by rw [hvr0] at h; cases h) hm1
      rw [hvr0] at h1; cases h1; cases h2
      rw [CReal.ofRat_zero, cExp_zero_staged, CReal.sub_self]; exact CReal.le_refl 0⟩
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨rm, hldr0, ?_⟩
  fbranch hrmInf hrmFin
  · have hvrN : vr = none := hvalR.symm.trans ((magWord_val_is_inf_iff hwfR).mpr hrmInf)
    refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
    exact ⟨R, hm, fun m1 hm1 => by
      fsteps_straight; exact hQ none m1 (fun _ _ _ h => by cases h) (fun _ => rfl) hm1⟩
  obtain ⟨rq, rfl⟩ : ∃ rq, vr = some rq := by
    cases hvr : vr with
    | none => exfalso; exact hrmFin ((magWord_val_is_inf_iff hwfR).mp (hvalR.trans hvr))
    | some q => exact ⟨q, rfl⟩
  have hrqNn : 0 ≤ rq := magVal_nonneg hwfR hvalR
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨re, hldr1, ?_⟩
  fbranch hreLe0 hrePos
  · have hrqLt1 : rq < 1 := magWord_lt_one_of_exp_le_zero hwfR hrmFin (Or.inr hreLe0) hvalR
    refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
    refine ⟨rm, re, R, hldr0, hldr1, hwfR, hm, fun vres m1 hgeom hm1 => ?_⟩
    dsimp only; rw [hvalR] at hgeom; fsteps_straight
    refine hQ vres m1 (fun q' e h1 h2 => ?_) (fun h => by cases h) hm1
    cases h1; subst h2
    simp only [magGeomOpt, hrqLt1, magLe] at hgeom
    have hgeom' : rq / (1 - rq) ≤ e := by
      by_cases h0 : rq = 0
      · simp only [h0, ↓reduceIte] at hgeom; rw [h0, ex_rat_sub_zero, Rat.div_def, Rat.zero_mul]
        exact hgeom
      · simp only [h0, ↓reduceIte] at hgeom
        rw [show (1 : BitVec 64).toNat = 1 from rfl, Rat.pow_one] at hgeom; exact hgeom
    exact CReal.le_trans (cExp_ofRat_sub_one_le_geom hrqNn hrqLt1)
      ((CReal.ofRat_le_iff _ _).mpr hgeom')
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨re, hldr1, ?_⟩
  fbranch hreGt30 hreLe30
  · refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
    exact ⟨R, hm, fun m1 hm1 => by
      fsteps_straight; exact hQ none m1 (fun _ _ _ h => by cases h) (fun _ => rfl) hm1⟩
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨re, hldr1, ?_⟩
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨rm, hldr0, ?_⟩
  refine wp_call_spec hMagSetUi ?_; dsimp only [vals, Arg.val]
  refine ⟨R, hm, fun v3 m1 h3 _ hm1 => ?_⟩; dsimp only
  obtain ⟨m3, e3, hwf3, hval3, hld30, hld31⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm1 : (MagAt res v3 ⋆ _) m1))
  refine wp_call_spec hMagPowUi ?_; dsimp only [vals, Arg.val]
  refine ⟨m3, e3, R, hld30, hld31, hwf3,
    toMagSlotE (fperm% hm1 : (MagAt res v3 ⋆ _) m1),
    fun vres m2 hpow hm2 => ?_⟩
  dsimp only; rw [hval3] at hpow; fsteps_straight
  refine hQ vres m2 (fun q' e h1 h2 => ?_) (fun h => by cases h) hm2
  cases h1; subst h2
  let c : BitVec 64 := (rm >>> ((30#64 - re).toNat % 64)) + 1#64
  have hrc : rq ≤ (c.toNat : Rat) := arb_mag_expm1_pow3_bound hwfR hvalR hrmNz hrmFin hrePos hreLe30
  have hcPos : c.toNat ≠ 0 := by
    dsimp only [c]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hnb := magWord_wf_normal_e hwfR hrmNz hrmFin
    have hsh : (rm >>> ((30#64 - re).toNat % 64)).toNat ≤ rm.toNat := by
      rw [bv64_shr_toNat_eq]; exact Nat.div_le_self _ _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_trans hsh (Nat.le_of_lt (by unfold magLimbTop at hnb; exact hnb.2.1))) 1)
      (by decide))]
    exact Nat.succ_ne_zero _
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
            (Rat.mul_le_mul_of_nonneg_left h3'
              (Rat.pow_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 3) h3')))
      exact Rat.le_trans hmono hpow'
  exact CReal.le_trans (cExp_ofRat_sub_one_le_pow3 hrqNn hrc) ((CReal.ofRat_le_iff _ _).mpr h3pow)

end

/-! ## 2. `arb_exp_wp` (`41`) Private Helpers -/

private def expRelWidenExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx mw tb sum : V i64) (radIsR : Bool) (radBase : V i64) (J : L []) : Expr V L [i64] :=
  .load i64 (Arg.var ctx) fun pl => eIdx mw 3 16 fun m3a => eC3 "arf_get_mag" pl m3a sum <|
  eIdx mw 3 16 fun m3b => eIdx mw 3 16 fun m3c => eAdd sum 24 fun s24a =>
  eC3 "mag_add" m3b m3c s24a <| eIdx mw 4 16 fun m4a =>
  let tail := eIdx mw 3 16 fun m3d => eIdx mw 4 16 fun m4b => eC3 "mag_mul" tb m3d m4b <|
    eAdd sum 24 fun s24b => eAdd sum 24 fun s24c => eC3 "mag_add" s24b s24c tb <| .jump J ()
  if radIsR then eAdd radBase 24 fun r24 => eC2 "arb_mag_expm1_upper" m4a r24 tail
  else eC2 "arb_mag_expm1_upper" m4a radBase tail
private def expFinalizeExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw prec s0 c0 xrad tb sum k ok3 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]])
    (fun _ => .cons (fun r => eRestRet ctx s0 c0 (Arg.var r.1)) .nil) fun Jf =>
  eJnzNe0 ok3 (eC3 "arb_mul_2exp_si" sum sum k <|
    .group (sig := [[i64]]) (fun _ => .cons (fun r => .jump Jf.1 (Arg.var r.1, ())) .nil) fun Jf2 =>
    eC1r "arb_is_finite" sum fun rf => eJnzEq0 rf
      (eC1 "arb_indeterminate" res <| .jump Jf2.1 (Arg.var ok3, ()))
      (.group (sig := [[]]) (fun _ => .cons (fun _ => eC4r "arb_set_round" ctx res sum prec
         fun r => .jump Jf2.1 (Arg.var r, ())) .nil) fun Jxw =>
       eC1r "mag_is_zero" xrad fun rz => eJnzEq0 rz
         (expRelWidenExpr ctx mw tb sum false xrad Jxw.1) (.jump Jxw.1 ())))
    (.jump Jf.1 (Arg.var ok3, ()))
private def expRWidenSqExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw prec s0 c0 xrad tb r sum wp_ k ok2 sHalv : V i64) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[i64, i64]]) (fun L => .cons (fun vs =>
      .group (sig := [[]]) (fun _ =>
        .cons (fun _ => expFinalizeExpr ctx res mw prec s0 c0 xrad tb sum k vs.1) .nil) fun Jex =>
      .let_ { code := .cmp .ult i64 .bool rfl
              args := (Arg.var vs.2.1, Arg.var sHalv, ()) } fun c1 =>
      .jnz (Arg.var c1.1) (eJnzNe0 vs.1 (eC5r "arb_mul" ctx sum sum sum wp_ fun r1 =>
        eAdd vs.2.1 1 fun sn => .jump L.1 (Arg.var r1, Arg.var sn, ())) (.jump Jex.1 ()))
        (.jump Jex.1 ())) .nil) fun L => .jump L.1 (Arg.var ok2, Arg.imm 0, ())) .nil) fun Jrw =>
  eJnzNe0 ok2 (eAdd r 24 fun r24 => eC1r "mag_is_zero" r24 fun rz =>
    eJnzEq0 rz (expRelWidenExpr ctx mw tb sum true r Jrw.1) (.jump Jrw.1 ())) (.jump Jrw.1 ())
private def expTaylorBodyExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx w tb term sum wp_ stopExp maxJ : V i64) (Jbrk Jloop : L [i64, i64]) (ok j : V i64) :
    Expr V L [i64] :=
  eJnzNe0 ok (eIdx w 5 40 fun w5 => eC5r "arb_mul" ctx term term w5 wp_ fun r1 =>
    eJnzEq0 r1 (.jump Jbrk (Arg.imm 0, Arg.var j, ()))
      (eC5r "arb_div_si" ctx term term j wp_ fun r2 =>
       eJnzEq0 r2 (.jump Jbrk (Arg.imm 0, Arg.var j, ()))
         (.load i64 (Arg.var ctx) fun pl => eC3 "arf_get_mag" pl tb term <|
          eAdd term 24 fun t24 => eC3 "mag_add" tb tb t24 <|
          .group (sig := [[]]) (fun _ => .cons (fun _ => eSext 1 fun s1 =>
            eC3 "mag_mul_2exp_si" tb tb s1 <| eAdd sum 24 fun s24a => eAdd sum 24 fun s24b =>
            eC3 "mag_add" s24a s24b tb <| .jump Jbrk (Arg.var ok, Arg.var j, ())) .nil) fun Js =>
          .load i64 (Arg.var tb) fun m => eJnzEq0 m (.jump Js.1 ())
            (eAdd tb 8 fun tb8 => .load i64 (Arg.var tb8) fun e =>
             .let_ { code := .cmp .sle i64 .bool rfl
                     args := (Arg.var e, Arg.var stopExp, ()) } fun c1 =>
             .jnz (Arg.var c1.1) (.jump Js.1 ())
               (.let_ { code := .cmp .uge i64 .bool rfl
                        args := (Arg.var j, Arg.var maxJ, ()) } fun c2 =>
                .jnz (Arg.var c2.1) (.jump Js.1 ())
                  (eC5r "arb_add" ctx sum sum term wp_ fun r3 => eAdd j 1 fun jn =>
                   .jump Jloop (Arg.var r3, Arg.var jn, ())))))))
    (.jump Jbrk (Arg.var ok, Arg.var j, ()))
private def expHalveAfterExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw w s0 c0 tb r term sum wp_ ok1 : V i64) (Jtay : L [i64, i64]) (sHalv : V i64) :
    Expr V L [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    eIdx w 5 40 fun w5a => eC2 "arf_set" w5a r <|
    eIdx w 5 40 fun w5b => eAdd w5b 24 fun w5_24 => eC1 "mag_zero" w5_24 <|
    eC1 "arb_one" sum <| eC1 "arb_one" term <| eAdd wp_ 8 fun p8 => eSext 0 fun z0 =>
    .let_ { code := .sub i64, args := (Arg.var z0, Arg.var p8, ()) } fun stopExp =>
    eAdd wp_ 64 fun maxJ =>
    .group (sig := [[i64, i64]]) (fun _ =>
      .cons (fun r => .jump Jtay (Arg.var r.1, Arg.var sHalv, ())) .nil) fun Jbrk =>
    .group (sig := [[i64, i64]]) (fun L => .cons (fun vs =>
      expTaylorBodyExpr ctx w tb term sum wp_ stopExp.1 maxJ Jbrk.1 L.1 vs.1 vs.2.1) .nil)
      fun L => .jump L.1 (Arg.var ok1, Arg.imm 1, ())) .nil) fun Jok =>
  .load i64 (Arg.var mw) fun am => eJnzNe0 am (eAdd mw 8 fun mw8 =>
    .load i64 (Arg.var mw8) fun ae =>
    eSext 0 fun z0 => .let_ { code := .cmp .sgt i64 .bool rfl
                              args := (Arg.var ae, Arg.var z0, ()) } fun c =>
    .jnz (Arg.var c.1) (eC1 "arb_indeterminate" res <| eRestRet ctx s0 c0 (Arg.imm 1))
      (.jump Jok.1 ())) (.jump Jok.1 ())
private def expHalveLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx mw r : V i64) (kAfter : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .load i64 (Arg.var ctx) fun pl => eC3 "arf_get_mag" pl mw r <|
  .group (sig := [[i64]]) (fun L => .cons (fun vs =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => kAfter vs.1) .nil) fun Jex =>
    .load i64 (Arg.var mw) fun vm => eJnzNe0 vm (eAdd mw 8 fun mw8 =>
      .load i64 (Arg.var mw8) fun ve =>
      eNegSext 4 fun n4 => .let_ { code := .cmp .sgt i64 .bool rfl
                                   args := (Arg.var ve, Arg.var n4, ()) } fun c2 =>
      .jnz (Arg.var c2.1) (.let_ { code := .cmp .ult i64 .bool rfl
                                   args := (Arg.var vs.1, Arg.imm 16, ()) } fun c3 =>
        .jnz (Arg.var c3.1) (eNegSext 1 fun n1 => eC3 "arb_mul_2exp_si" r r n1 <|
          .load i64 (Arg.var ctx) fun pl2 => eC3 "arf_get_mag" pl2 mw r <|
          eAdd vs.1 1 fun sn => .jump L.1 (Arg.var sn, ())) (.jump Jex.1 ())) (.jump Jex.1 ()))
      (.jump Jex.1 ())) .nil) fun L => .jump L.1 (Arg.imm 0, ())
private def expStage2Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw w prec s0 c0 xrad tb r term sum wp_ k ok1 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun _ => .cons (fun p =>
    expRWidenSqExpr ctx res mw prec s0 c0 xrad tb r sum wp_ k p.1 p.2.1) .nil) fun Jtay =>
  eJnzNe0 ok1 (expHalveLoopExpr ctx mw r fun sHalv =>
    expHalveAfterExpr ctx res mw w s0 c0 tb r term sum wp_ ok1 Jtay.1 sHalv)
    (.jump Jtay.1 (Arg.var ok1, Arg.imm 0, ()))
private def expKRedExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx mw w r wp_ z0 : V i64) (Jk : L [i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun ib =>
    .let_ { code := .add i64, args := (Arg.var wp_, Arg.var ib.1, ()) } fun a1 =>
    eAdd a1.1 20 fun l0 => .group (sig := [[i64]]) (fun _ => .cons (fun lp =>
      eIdx w 3 40 fun w3a => eC1 "arb_one" w3a <| eIdx w 3 40 fun w3b => eIdx w 3 40 fun w3c =>
      eNegSext 1 fun n1 => eC3 "arb_mul_2exp_si" w3b w3c n1 <|
      .group (sig := [[i64]]) (fun _ => .cons (fun rOk =>
        .group (sig := [[i64, i64]])
          (fun _ => .cons (fun p => .jump Jk (Arg.var p.1, Arg.var p.2.1, ()))
          .nil) fun Jk' => eJnzNe0 rOk.1 (.load i64 (Arg.var ctx) fun pl => eIdx w 2 40 fun w2a =>
          eC2r "arf_get_si_floor" pl w2a fun rk =>
          .group (sig := [[i64]])
            (fun _ => .cons (fun r2 => .jump Jk'.1 (Arg.var rk, Arg.var r2.1, ()))
            .nil) fun Jb => eIdx w 2 40 fun w2b => eIdx w 1 40 fun w1b =>
          eC5r "arb_mul_si" ctx w2b w1b rk lp.1 fun rm => eJnzEq0 rm (.jump Jb.1 (Arg.imm 0, ()))
            (eIdx w 2 40 fun w2c => eC5r "arb_sub" ctx r w w2c wp_ fun rs =>
             eJnzEq0 rs (.jump Jb.1 (Arg.imm 0, ())) (.jump Jb.1 (Arg.var rOk.1, ()))))
          (.jump Jk'.1 (Arg.var z0, Arg.var rOk.1, ()))) .nil) fun Ja =>
      eIdx w 1 40 fun w1a => eC3r "arb_const_log2" ctx w1a lp.1 fun rl2 =>
      eJnzEq0 rl2 (.jump Ja.1 (Arg.imm 0, ())) (eIdx w 2 40 fun w2a => eIdx w 1 40 fun w1b =>
        eAdd ib.1 64 fun p64a => eC5r "arb_div" ctx w2a w w1b p64a fun rd =>
        eJnzEq0 rd (.jump Ja.1 (Arg.imm 0, ())) (eIdx w 2 40 fun w2b => eIdx w 2 40 fun w2c =>
          eIdx w 3 40 fun w3d => eAdd ib.1 64 fun p64b => eC5r "arb_add" ctx w2b w2c w3d p64b
            fun ra => eJnzEq0 ra (.jump Ja.1 (Arg.imm 0, ())) (.jump Ja.1 (Arg.imm 1, ()))))) .nil)
      fun Jlp => .let_ { code := .cmp .ugt i64 .bool rfl
                         args := (Arg.var l0, Arg.imm 65536, ()) } fun c =>
      .jnz (Arg.var c.1) (.jump Jlp.1 (Arg.imm 65536, ())) (.jump Jlp.1 (Arg.var l0, ()))) .nil)
    fun Jib => eAdd mw 8 fun a8 => .load i64 (Arg.var a8) fun ve => eSext 0 fun z =>
    .let_ { code := .cmp .sgt i64 .bool rfl, args := (Arg.var ve, Arg.var z, ()) } fun c =>
    .jnz (Arg.var c.1) (eAdd mw 8 fun a8' => .load i64 (Arg.var a8') fun ve' =>
      .jump Jib.1 (Arg.var ve', ())) (.jump Jib.1 (Arg.imm 0, ()))
private def expAfterAllocExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w prec s0 c0 : V i64) : Expr V L [i64] :=
  eIdx mw 1 16 fun xrad => eIdx mw 2 16 fun tb => eIdx w 4 40 fun r => eIdx w 6 40 fun term =>
  eIdx w 7 40 fun sum => eAdd x 24 fun x24 => eC2 "mag_set" xrad x24 <|
  .load i64 (Arg.var ctx) fun pl => eC3 "arf_get_mag" pl mw x <|
  .group (sig := [[]]) (fun _ => .cons (fun _ => eAdd prec 32 fun wp_ => eC2 "arf_set" w x <|
    eAdd w 24 fun w24 => eC1 "mag_zero" w24 <| eSext 0 fun z0 =>
    .group (sig := [[i64, i64]]) (fun _ => .cons (fun p =>
      expStage2Expr ctx res mw w prec s0 c0 xrad tb r term sum wp_ p.1 p.2.1) .nil) fun Jk =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => eC2 "arb_set" r w <|
      .jump Jk.1 (Arg.var z0, Arg.imm 1, ())) .nil) fun Je =>
    .load i64 (Arg.var mw) fun am => eJnzNe0 am (eAdd mw 8 fun m8 =>
      .load i64 (Arg.var m8) fun ae =>
      eNegSext 2 fun n2 => .let_ { code := .cmp .sgt i64 .bool rfl
                                   args := (Arg.var ae, Arg.var n2, ()) } fun c =>
      .jnz (Arg.var c.1) (expKRedExpr ctx mw w r wp_ z0 Jk.1) (.jump Je.1 ())) (.jump Je.1 ()))
    .nil) fun Jgo => .load i64 (Arg.var mw) fun am => eJnzNe0 am (eAdd mw 8 fun m8 =>
    .load i64 (Arg.var m8) fun ae => eSext 54 fun s54 =>
    .let_ { code := .cmp .sgt i64 .bool rfl, args := (Arg.var ae, Arg.var s54, ()) } fun c =>
    .jnz (Arg.var c.1) (eC1 "arb_indeterminate" res <| eRestRet ctx s0 c0 (Arg.imm 1))
      (.jump Jgo.1 ())) (.jump Jgo.1 ())
private def expTopExpr {V : Ty → Type} {L : List Ty → Type} (ctx res x prec : V i64) :
    Expr V L [i64] :=
  eC1r "arb_is_finite" x fun f => eJnzEq0 f (eC1 "arb_indeterminate" res <| .ret (Arg.imm 1, ()))
    (eC1r "arb_is_zero" x fun z => eJnzNe0 z (eC1 "arb_one" res <| .ret (Arg.imm 1, ()))
      (eAdd ctx 8 fun a8 => .load i64 (Arg.var a8) fun s0 =>
       eAdd ctx 16 fun a16 => .load i64 (Arg.var a16) fun c0 =>
       .let_ { code := .mul i64, args := (Arg.imm 5, Arg.imm 16, ()) } fun sz1 =>
       eC2r "arb_ctx_alloc" ctx sz1.1 fun mw =>
       .let_ { code := .mul i64, args := (Arg.imm 8, Arg.imm 40, ()) } fun sz2 =>
       eC2r "arb_ctx_alloc" ctx sz2.1 fun w =>
       .group (sig := [[]])
         (fun _ => .cons (fun _ => eRestRet ctx s0 c0 (Arg.imm 0)) .nil) fun Jf =>
       eJnzEq0 mw (.jump Jf.1 ()) (eJnzEq0 w (.jump Jf.1 ())
         (expAfterAllocExpr ctx res x mw w prec s0 c0))))
private theorem ex_bv_add1_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt h) 1) (by decide))]
private theorem ex_int_neg_sub1 (n : Nat) : -(n : Int) + -1 = -((n + 1 : Nat) : Int) := by
  rw [Int.natCast_add, Int.natCast_one, Int.neg_add]
private theorem ex_int_sub_add1 (a b : Nat) :
    ((a : Int) - (b : Int)) + 1 = (((a + 1 : Nat) : Int) - (b : Int)) := by
  rw [Int.natCast_add, Int.natCast_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
    Int.add_comm (-(b : Int)) 1, ← Int.add_assoc]
private theorem ex_rat_add_self (a : Rat) : a + a = a * 2 := by
  rw [show (2 : Rat) = ((1 + 1 : Nat) : Rat) from rfl, Rat.natCast_add,
    show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_add, Rat.mul_one]
private def ExpEnv (Γ : Env) : Prop :=
  Γ.Has "arb_is_finite" arbIsFiniteFullSpec ∧ Γ.Has "arb_indeterminate" arbIndeterminateSpec ∧
  Γ.Has "arb_one" arbOneSpec ∧ Γ.Has "mag_set" magSetSpec ∧
  Γ.Has "arf_get_mag" arfGetMagReadsSpec ∧ Γ.Has "arf_set" arfSetAliasSpec ∧
  Γ.Has "mag_zero" magZeroSpec ∧ Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec ∧
  Γ.Has "arb_const_log2" arbConstLog2FullSpec ∧ Γ.Has "arb_div" arbDivFullSpec ∧
  Γ.Has "arb_add" arbAddFullSpec ∧ Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec ∧
  Γ.Has "arb_mul_si" arbMulSiFullSpec ∧ Γ.Has "arb_sub" arbSubFullSpec ∧
  Γ.Has "arb_set" arbSetFullSpec ∧ Γ.Has "arb_mul" arbMulFullSpec ∧
  Γ.Has "arb_div_si" arbDivSiFullSpec ∧ Γ.Has "mag_add" magAddSpec ∧
  Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec ∧ Γ.Has "mag_is_zero" magIsZeroSpec ∧
  Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec ∧ Γ.Has "mag_mul" magMulSpec ∧
  Γ.Has "arb_set_round" arbSetRoundFullSpec
private def ExpScrOk (scrPtr : BitVec 64) (scrCap : Nat) : Prop :=
  scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ 80 + 320 ≤ scrCap ∧
  scrCap - 400 < 2 ^ 58 ∧ 0 < (scrPtr + 400#64).toNat ∧
  (scrPtr + 400#64).toNat + (scrCap - 400) < 2 ^ 64

private theorem wp_arb_exp_rel_widen {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr sumPtr radBase : BitVec 64} {radIsR : Bool}
    {vsum : ArbVal} {vr : Option Rat} {x0 : CReal} {P : CReal → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hExpm1 : Γ.Has "arb_mag_expm1_upper" arbMagExpm1UpperFullSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hwf : st.Wf) (hsum : vsum.contains (cExp x0))
    (hxy : ∀ (y0 : CReal) (r : Rat), P y0 → vr = some r → 0 ≤ r →
      CReal.ofRat (-r) ≤ y0 - x0 ∧ y0 - x0 ≤ CReal.ofRat r)
    (hm : (cell64 ctx poolPtr ⋆ BiPool.At poolPtr st ⋆ ArbAt st sumPtr vsum ⋆
      MagAt (if radIsR then radBase + 24#64 else radBase) vr ⋆
      MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ R) m)
    {J : Cont []}
    (hJ : ∀ vsum' m', (∀ y0, P y0 → vsum'.contains (cExp y0)) →
      (cell64 ctx poolPtr ⋆ BiPool.At poolPtr st ⋆ ArbAt st sumPtr vsum' ⋆
        MagAt (if radIsR then radBase + 24#64 else radBase) vr ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ R) m' →
      J () m') :
    wp Γ Q X (expRelWidenExpr ctx scrPtr (scrPtr + 32#64) sumPtr radIsR radBase J) m := by
  dsimp only [expRelWidenExpr, eSext, eAdd, eIdx, eC2, eC3]
  have hm3_16 : (3#64 : BitVec 64) * 16 = 48#64 := rfl
  have hm4_16 : (4#64 : BitVec 64) * 16 = 64#64 := rfl
  obtain ⟨mv, rv, hrel, hrf, _⟩ := ArbReads.of_arbAt (fperm% hm : (ArbAt st sumPtr vsum ⋆ _) m)
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨poolPtr, loadVal_cell64 (fperm% hm), ?_⟩
  fsteps_straight; rw [hm3_16]; refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, _, hwf, hrf, fperm% hm, fun vm m1 hmag _ hm1 => ?_⟩
  dsimp only; fsteps_straight; rw [hm3_16]
  obtain ⟨_, _, hrel1, _, hrm1⟩ := ArbReads.of_arbAt (fperm% hm1 : (ArbAt st sumPtr vsum ⋆ _) m1)
  refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by fperm hm1)) hrm1
    (toMagSlotE (by fperm hm1 : (MagAt (scrPtr + 48#64) vm ⋆ _) m1)) fun vem m2 haddM hm2 => ?_
  have hr2 := MagReads.of_magAt (fperm% hm2 :
    (MagAt (if radIsR then radBase + 24#64 else radBase) vr ⋆ _) m2)
  obtain ⟨rm, re, hwfr, hvalr, _, _⟩ := MagReads.load_pair hr2
  have hcont : ∀ (vexpm1 : Option Rat) (m3 : Mem 64),
      (∀ rq e, vr = some rq → vexpm1 = some e → cExp (CReal.ofRat rq) - 1 ≤ CReal.ofRat e) →
      (vr = none → vexpm1 = none) →
      (MagAt (scrPtr + 64#64) vexpm1 ⋆ cell64 ctx poolPtr ⋆ BiPool.At poolPtr st ⋆
        ArbAt st sumPtr vsum ⋆ MagAt (if radIsR then radBase + 24#64 else radBase) vr ⋆
        MagAt (scrPtr + 48#64) vem ⋆ MagSlot (scrPtr + 32#64) ⋆ R) m3 →
      wp Γ Q X (eIdx scrPtr 3 16 fun m3d => eIdx scrPtr 4 16 fun m4b =>
        eC3 "mag_mul" (scrPtr + 32#64) m3d m4b <| eAdd sumPtr 24 fun s24b =>
        eAdd sumPtr 24 fun s24c => eC3 "mag_add" s24b s24c (scrPtr + 32#64) <| .jump J ()) m3 := by
    intro vexpm1 m3 hexpm1 hnoneE hm3
    dsimp only [eSext, eAdd, eIdx, eC3]; fsteps_straight; rw [hm3_16, hm4_16]
    refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by fperm hm3))
      (MagReads.of_magAt (by fperm hm3)) (by fperm hm3) fun vtb m4 htb hm4 => ?_
    fsteps_straight
    refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by fperm hm4))
      (by fperm hm4) fun vsum' m5 hadd hnone hind hm5 => ?_
    fsep_apply [toMagSlotE (p := scrPtr + 48#64), toMagSlotE (p := scrPtr + 64#64),
      toMagSlotE (p := scrPtr + 32#64)] at hm5
    fsteps_straight; refine hJ vsum' m5 (fun y0 hy0 => ?_) (fperm% hm5)
    cases vr with
    | none =>
      cases vsum with
      | indet => rw [hind rfl]; trivial
      | ball b =>
        have hsumPos : (0 : CReal) < cExp x0 := cExp_pos x0
        have hbmPos : 0 < b.mid.abs + b.rad := Classical.byContradiction fun hle => by
          have h0 := ex_rat_abs_add_eq_zero b.rad_nonneg hle
          exact hsumPos.2 (ArbVal.isZero_eq_zero rfl h0.1 h0.2 hsum).symm
        have hveN : vexpm1 = none := hnoneE rfl; subst hveN
        have htbN : vtb = none := by
          obtain ⟨rfl, _⟩ := hrel; obtain ⟨_, rfl⟩ := hrel1
          have h1 := magLe_add_trans_e hmag haddM
          cases vem with
          | none => cases vtb <;> simp [magMulOpt, magLe] at htb ⊢
          | some qem =>
            simp only [ArfVal.absMagOpt, magAddOpt, magLe] at h1
            have hqemNz : qem ≠ 0 := Rat.ne_of_gt (ex_rat_lt_of_lt_of_le hbmPos h1)
            cases vtb <;> simp [magMulOpt, hqemNz, magLe] at htb ⊢
        rw [hnone htbN]; trivial
    | some qr =>
      have hqrNn : 0 ≤ qr := magVal_nonneg hwfr hvalr
      refine exp_rel_widen hsum hqrNn (hxy y0 qr hy0 rfl hqrNn) (fun b hb => ?_)
        (hexpm1 qr · rfl) htb hadd hnone hind
      subst hb; obtain ⟨rfl, _⟩ := hrel; obtain ⟨_, rfl⟩ := hrel1
      have h1 := magLe_add_trans_e hmag haddM
      simp only [ArfVal.absMagOpt, magAddOpt] at h1; exact h1
  cases radIsR <;> simp only [↓reduceIte, Bool.false_eq_true] at hm2 hr2 hcont ⊢
  · fsteps_straight; rw [hm4_16]; refine wp_call_spec hExpm1 ?_; dsimp only [vals, Arg.val]
    refine ⟨vr, _, hr2, fperm% hm2, fun vexpm1 m3 hexpm1 hnoneE hm3 =>
      hcont vexpm1 m3 hexpm1 hnoneE (fperm% hm3)⟩
  · fsteps_straight; rw [hm4_16]; refine wp_call_spec hExpm1 ?_; dsimp only [vals, Arg.val]
    refine ⟨vr, _, hr2, fperm% hm2, fun vexpm1 m3 hexpm1 hnoneE hm3 =>
      hcont vexpm1 m3 hexpm1 hnoneE (fperm% hm3)⟩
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
private theorem exp_k_reduce_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      Jk (k, ok1, ()) mA) :
    wp Γ Q X (expKRedExpr ctx scrPtr w (w + 160#64) wp_
      (BitVec.signExtend 64 (0 : BitVec 32)) Jk) m5 := by
  dsimp only [expKRedExpr, eSext, eNegSext, eAdd, eIdx, eJnzEq0, eJnzNe0,
    eC1, eC2r, eC3, eC3r, eC5r]
  have hw1 : (1#64 : BitVec 64) * 40 = 40#64 := rfl
  have hw2 : (2#64 : BitVec 64) * 40 = 80#64 := rfl
  have hw3 : (3#64 : BitVec 64) * 40 = 120#64 := rfl
  obtain ⟨_, amE5, _, _, _, hld51⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm5 : (MagAt scrPtr vam ⋆ _) m5))
  fjoin_vars (inv := fun ib m6 => m5 = m6); rotate_left
  · fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE5, hld51, ?_⟩
    fbranch hePos heLe
    · fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE5, hld51, ?_⟩
      fsteps_straight; exact hJ _ m5 rfl
    · fsteps_straight; exact hJ _ m5 rfl
  rintro rfl; fsteps_straight
  fjoin_vars (inv := fun lprec m6 => m5 = m6 ∧ lprec.toNat ≤ 2 ^ 27); rotate_left
  · fsteps_straight; fbranch hgt hle
    · fsteps_straight; exact hJ 65536#64 m5 ⟨rfl, by decide⟩
    · have h65 : (65536#64 : BitVec 64).toNat = 65536 := by decide
      fsteps_straight; exact hJ _ m5 ⟨rfl, Nat.le_trans (h65 ▸ hle) (by decide)⟩
  rintro ⟨rfl, hlprecLe⟩
  fsteps_straight; rw [hw3]; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, fperm% hm5, fun m6 hm6 => ?_⟩; dsimp only
  fsteps_straight; rw [hw3]
  have hmU3 := arbUnaryPre_of_eq (fperm% hm6 : (ArbAt st (w + 120#64) _ ⋆ _) m6)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball (RatBall.point 1), _, hwf, hmU3, fun vhalf m7 _ _ _ hm7 => ?_⟩; dsimp only
  have h := restEqE (fperm% hm7 : (ArbUnaryRest st (w + 120#64) _ _ ⋆ _) m7)
  have hm7m := toMagSlotE (fperm% h : (MagAt scrPtr _ ⋆ _) m7)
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
      fsteps_straight; exact hJa 0#64 mF ⟨stF, .indet, .indet, hwfF, hExtF, Or.inl rfl,
        fun h => absurd h ex_ne01, by
          simp only [ex_ne01, ↓reduceIte]; have hc := expSlots_to_region scrPtr w mF (fperm% hmF)
          fperm hc⟩
    fsteps_straight; rw [hw1]; refine wp_call_spec hLog2 ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, st, scrCap - 400, _, hwf, hlprecLe,
      fperm% hm7m, fun okA1 stA1 vln2 m8a _ hwfA1 hExtA1 => ⟨?_, ?_⟩⟩
    · intro h1 hl2 hm8a; subst h1; dsimp only; fguard
      fsep_apply [monoArbE hExtA1 (p := w), monoArbE hExtA1 (p := w + 120#64),
        monoRestE hExtA1] at hm8a
      have hw20 : w + 80#64 ≠ w := ex_bv_add_ne0 (by decide)
      have hw21 : w + 80#64 ≠ w + 40#64 := ex_bv_ne_add (by decide)
      have hw01 : w ≠ w + 40#64 := (ex_bv_add_ne0 (by decide)).symm
      have hmDiv := ex_binPre_disj hw20 hw21 hw01
        (fperm% hm8a : (ArbSlot (w + 80#64) ⋆ ArbAt stA1 w _ ⋆ ArbAt stA1 (w + 40#64) _ ⋆ _) m8a)
      fsteps_straight; rw [hw2, hw1]; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 400#64, stA1, scrCap - 400, .ball (RatBall.point bx.mid), vln2, _,
        hwfA1, fperm% hmDiv, fun okA2 stA2 vq1 m8b _ hwfA2 hExtA2 => ⟨?_, ?_⟩⟩
      · intro h1 _ _ hm8b; subst h1; dsimp only; fguard
        have h := binDisjE hw20 hw21 hw01 (fperm% hm8b : (ArbBinRest stA2 _ _ _ _ _ ⋆ _) m8b)
        fsep_apply [monoArbE hExtA2 (p := w + 120#64), monoRestE hExtA2] at h
        have hw23 : w + 80#64 ≠ w + 120#64 := ex_bv_ne_add (by decide)
        have hmAdd := ex_binPre_left hw23
          (fperm% h : (ArbAt stA2 (w + 80#64) _ ⋆ ArbAt stA2 (w + 120#64) _ ⋆ _) m8b)
        fsteps_straight; rw [hw2, hw3]; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 400#64, stA2, scrCap - 400, vq1, vhalf, _, hwfA2,
          fperm% hmAdd, fun okA stA vq m8 _ hwfA hExtA => ⟨?_, ?_⟩⟩
        · intro h1 _ _ hm8; subst h1; dsimp only; fguard
          have h := binLeftE hw23 (fperm% hm8 : (ArbBinRest stA _ _ _ _ _ ⋆ _) m8)
          fsep_apply [monoArbE hExtA (p := w), monoArbE hExtA (p := w + 40#64), monoRestE hExtA,
            toArbSlotE (p := w + 120#64)] at h
          fsteps_straight; exact hJa 1#64 m8 ⟨stA, vln2, vq, hwfA,
            .trans hExtA1 (.trans hExtA2 hExtA), Or.inr rfl, fun _ => hl2,
            by simp only [↓reduceIte]; fperm h⟩
        · intro h0 hm8; subst h0; dsimp only; fguard
          have h := binLeftE hw23 (fperm% hm8 : (ArbBinRest stA _ _ _ _ _ ⋆ _) m8)
          fsep_apply [monoRestE hExtA, toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w),
            toArbSlotE (p := w + 40#64), toArbSlotE (p := w + 120#64)] at h
          exact hFailA stA m8 hwfA (.trans hExtA1 (.trans hExtA2 hExtA)) (fperm% h)
      · intro h0 hm8b; subst h0; dsimp only; fguard
        have h := binDisjE hw20 hw21 hw01 (fperm% hm8b : (ArbBinRest stA2 _ _ _ _ _ ⋆ _) m8b)
        fsep_apply [monoRestE hExtA2, toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w),
          toArbSlotE (p := w + 40#64), toArbSlotE (p := w + 120#64)] at h
        exact hFailA stA2 m8b hwfA2 (.trans hExtA1 hExtA2) (fperm% h)
    · intro h0 hm8a; subst h0; dsimp only; fguard
      fsep_apply [monoRestE hExtA1, toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w),
        toArbSlotE (p := w + 120#64)] at hm8a
      exact hFailA stA1 m8a hwfA1 hExtA1 (fperm% hm8a)
  intro _ okA m8 ⟨stA, vln2, vq, hwfA, hExtA, hokA01, hvln2, hm8⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars2 (ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R)
    (fun _ k ok1 mA hP => by
      dsimp only [Blocks.get_here]; fsteps_straight; exact hJk k ok1 mA hP) ?_
  intro Jk' hJk'; fbranch hokANz hokA0; rotate_left
  · change okA = 0#64 at hokA0; subst hokA0; simp only [ex_ne01, ↓reduceIte] at hm8
    fsteps_straight; exact hJk' _ 0#64 m8 ⟨stA, .indet, hwfA, hExtA, Or.inl rfl,
      fun h => absurd h ex_ne01, by simp only [ex_ne01, ↓reduceIte]; exact hm8⟩
  have hokA1 : okA = 1#64 := hokA01.resolve_left hokANz; subst hokA1; simp only [↓reduceIte] at hm8
  obtain ⟨_, _, _, hm8U⟩ := arbCtxPtrs_unpack (fperm% hm8)
  obtain ⟨mvq, _, _, hrfq, _⟩ := ArbReads.of_arbAt (fperm% hm8U : (ArbAt stA (w + 80#64) vq ⋆ _) m8)
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨poolPtr, loadVal_cell64 (fperm% hm8U), ?_⟩
  fsteps_straight; rw [hw2]; refine wp_call_spec hGetFloor ?_; dsimp only [vals, Arg.val]
  refine ⟨stA, mvq, _, hwfA, hrfq, fperm% hm8U, fun k stB m9 hwfB hExtB hm9 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 => ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R k ok1)
    (fun _ ok1 mA hP => by dsimp only [Blocks.get_here]; fsteps_straight; exact hJk' k ok1 mA hP) ?_
  intro Jb hJb; have hExtAB := PoolState.Extends.trans hExtA hExtB
  have hm9C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hm9 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
      BiPool.At poolPtr stB ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) m9)
  fsep_apply [monoArbE hExtB (p := w), monoArbE hExtB (p := w + 40#64),
    toArbSlotE (p := w + 80#64), monoRestE hExtB] at hm9C
  have hw21 : w + 80#64 ≠ w + 40#64 := ex_bv_ne_add (by decide)
  have hmUM := arbUnaryPre_of_disj hw21
    (fperm% hm9C : (ArbSlot (w + 80#64) ⋆ ArbAt stB (w + 40#64) vln2 ⋆ _) m9)
  have hFailB : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆
        ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Jb (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    fsteps_straight; exact hJb 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h ex_ne01, by
        simp only [ex_ne01, ↓reduceIte]; have hc := expSlots_to_region scrPtr w mF (fperm% hmF)
        fperm hc⟩
  fsteps_straight; rw [hw2, hw1]; refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, stB, scrCap - 400, vln2, _, hwfB,
    fperm% hmUM, fun okB1 stB1 vkln2 m10 _ hwfB1 hExtB1 => ⟨?_, ?_⟩⟩
  · intro h1 hmulK hm10; subst h1; dsimp only; fguard
    have h := restDisjE hw21 (fperm% hm10 : (ArbUnaryRest stB1 _ _ _ ⋆ _) m10)
    fsep_apply [monoArbE hExtB1 (p := w), monoRestE hExtB1] at h
    have hw40 : w + 160#64 ≠ w := ex_bv_add_ne0 (by decide)
    have hw42 : w + 160#64 ≠ w + 80#64 := ex_bv_ne_add (by decide)
    have hw02 : w ≠ w + 80#64 := (ex_bv_add_ne0 (by decide)).symm
    have hmSub := ex_binPre_disj hw40 hw42 hw02
      (fperm% h : (ArbSlot (w + 160#64) ⋆ ArbAt stB1 w _ ⋆ ArbAt stB1 (w + 80#64) _ ⋆ _) m10)
    fsteps_straight; rw [hw2]; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, stB1, scrCap - 400, .ball (RatBall.point bx.mid), vkln2, _,
      hwfB1, fperm% hmSub, fun ok1 st1 vr m11 _ hwf1 hExt1 => ⟨?_, ?_⟩⟩
    · intro h1 hsub _ hm11; subst h1; dsimp only; fguard
      have h := binDisjE hw40 hw42 hw02 (fperm% hm11 : (ArbBinRest st1 _ _ _ _ _ ⋆ _) m11)
      fsep_apply [monoRestE hExt1, toArbSlotE (p := w), toArbSlotE (p := w + 40#64),
        toArbSlotE (p := w + 80#64)] at h
      have hkln2 : vkln2.contains (CReal.ofRat (k.toInt : Rat) * cLog2) := by
        have h' := hmulK _ (hvln2 rfl); rwa [CReal.mul_comm] at h'
      fsteps_straight; exact hJb 1#64 m11 ⟨st1, vr, hwf1, .trans hExtAB (.trans hExtB1 hExt1),
        Or.inr rfl, fun _ => hsub _ _ (CReal.inBall_point bx.mid) hkln2 trivial,
        by simp only [↓reduceIte]; fperm h⟩
    · intro h0 hm11; subst h0; dsimp only; fguard
      have h := binDisjE hw40 hw42 hw02 (fperm% hm11 : (ArbBinRest st1 _ _ _ _ _ ⋆ _) m11)
      fsep_apply [monoRestE hExt1, toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w),
        toArbSlotE (p := w + 40#64), toArbSlotE (p := w + 80#64)] at h
      exact hFailB st1 m11 hwf1 (.trans hExtAB (.trans hExtB1 hExt1)) (fperm% h)
  · intro h0 hm10; subst h0; dsimp only; fguard
    have h := restDisjE hw21 (fperm% hm10 : (ArbUnaryRest stB1 _ _ _ ⋆ _) m10)
    fsep_apply [monoRestE hExtB1, toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w),
      toArbSlotE (p := w + 40#64)] at h
    exact hFailB stB1 m10 hwfB1 (.trans hExtAB hExtB1) (fperm% h)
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
private theorem exp_halve_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
    {kAfter : Val i64 → Expr Val Cont [i64]}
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
      wp Γ Q X (kAfter sHalv) mH) :
    wp Γ Q X (expHalveLoopExpr ctx scrPtr (w + 160#64) kAfter) mA := by
  dsimp only [expHalveLoopExpr, eNegSext, eAdd, eJnzNe0, eC3]
  obtain ⟨_, _, _, hmAU⟩ := arbCtxPtrs_unpack (fperm% hmA)
  obtain ⟨mv0, rv0, hrel0, hmAu⟩ :=
    arb_at_unpack (fperm% hmAU : (ArbAt st1 (w + 160#64) vr0 ⋆ _) mA)
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨poolPtr, loadVal_cell64 (fperm% hmAu), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, mv0, _, hwf1, ArfReads.of_arfAt (fperm% hmAu), fperm% hmAu,
    fun vam0 mA1 hmag0 hovf0 hmA1 => ?_⟩; dsimp only
  have hmA1C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hmA1 :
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
      (MagReads.of_magAt (fperm% hml : (MagAt scrPtr vam ⋆ _) ml))
    refine wp_join0_same True (fun _ _ => by
      dsimp only [Blocks.get_here]
      exact hAfter sh ml vr mv rv vam hshLe hrel hvrIn hmag hovf hml) ?_
    intro _ hJex; fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM, hld0, ?_⟩
    fbranch hmNz hm0; rotate_left; · exact hJex trivial
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE, hld1, ?_⟩
    fbranch heGt heLe; rotate_left; · exact hJex trivial
    fbranch hshLt hshGe; rotate_left; · exact hJex trivial
    have hmlA := arb_at_pack hrel (fperm% hml :
      (ArfAt st1 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ _) ml)
    have hmU := arbUnaryPre_of_eq (fperm% hmlA : (ArbAt st1 (w + 160#64) vr ⋆ _) ml)
    refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vr, _, hwf1, hmU, fun vr' mL1 hsc _ _ hmL1 => ?_⟩; dsimp only
    have hmL1u' := restEqE (fperm% hmL1 : (ArbUnaryRest st1 (w + 160#64) _ vr ⋆ _) mL1)
    obtain ⟨mv', rv', hrel', hmL1u⟩ :=
      arb_at_unpack (fperm% hmL1u' : (ArbAt st1 (w + 160#64) vr' ⋆ _) mL1)
    obtain ⟨_, _, _, hmL1U⟩ := arbCtxPtrs_unpack (fperm% hmL1u)
    have hmL1s := toMagSlotE (fperm% hmL1U : (MagAt scrPtr _ ⋆ _) mL1)
    fsteps_straight; refine wp_load64 (v := poolPtr) (fperm% hmL1s) ?_; fsteps_straight
    refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, mv', _, hwf1, ArfReads.of_arfAt (fperm% hmL1s), fperm% hmL1s,
      fun vam' mL2 hmag' hovf' hmL2 => ?_⟩; dsimp only
    have hmL2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hmL2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL2)
    have hshLt16 : sh.toNat < 16 := hshLt
    have hsh1 : (sh + 1#64).toNat = sh.toNat + 1 :=
      ex_bv_add1_toNat (Nat.lt_of_lt_of_le hshLt16 (by decide))
    fsteps_straight; refine hBack (16 - (sh + 1#64).toNat) (sh + 1#64, ()) mL2
      (by rw [hsh1]; exact Nat.sub_lt_sub_left hshLt16 (Nat.lt_succ_self _))
      ⟨rfl, by dsimp only; rw [hsh1]; exact hshLt16, vr', mv', rv', vam',
        by cases vr' <;> exact hrel', ?_, hmag', hovf', fperm% hmL2C⟩
    have h := hsc _ hvrIn
    have hneg1 : (BitVec.signExtend 64 (-1#32)).toInt = -1 := by decide
    dsimp only [lift1] at h ⊢
    rwa [CReal.mul_assoc, ← CReal.ofRat_mul, hneg1, dyadicVal_mul, Int.mul_one,
      ex_int_neg_sub1, ← hsh1] at h
  · intro _ hL; fsteps_straight
    refine hL 16 (0#64, ()) mA1 ⟨by decide, by decide, vr0, mv0, rv0, vam0,
      by cases vr0 <;> exact hrel0,
      by simpa [dyadicVal_one_zero, CReal.ofRat_one, CReal.mul_one] using hvr0In,
      hmag0, hovf0, fperm% hmA1C⟩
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
private theorem exp_taylor_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st1 stL : PoolState} {ctx poolPtr scrPtr w res x prec wp_ sHalv ok j maxJ stopExp : BitVec 64}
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
    (hok01 : ok = 0#64 ∨ ok = 1#64) (hj1 : 1 ≤ j.toNat) (hjLe : j.toNat ≤ maxJ.toNat + 1)
    (hrel : ArbValRelE vr mv rv) (hrelU : ArbValRelE vu mv (some 0))
    (hvrIn : vr.contains (r0Target * CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))))
    (hmvSmallOrHuge : ∀ u : Rat, mv = .finite u →
      u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs)
    (hinvL : ok = 1#64 →
      (∀ u : Rat, mv = .finite u →
        vterm.contains (CReal.ofRat (u ^ (j.toNat - 1) / (natFact (j.toNat - 1) : Rat))) ∧
        vsum.contains (CReal.ofRat (expPartialSum u j.toNat))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vterm.contains 1))
    (hml : ((if ok = 1#64 then
        ArfAt stL (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt stL (w + 200#64) vu ⋆ ArbAt stL (w + 240#64) vterm ⋆ ArbAt stL (w + 280#64) vsum ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
      else region scrPtr 80 ⋆ region w 320) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml)
    {Jbrk L : Cont [i64, i64]}
    (hJbrk : ∀ okB jB mB, ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R
      sHalv okB mB → Jbrk (okB, jB, ()) mB)
    (hBack : ∀ meas' vs ml', meas' < maxJ.toNat + 1 - j.toNat →
      ExpTaylorLoop ctx poolPtr scrPtr w res x maxJ st1 scrCap bx mv rv vu R meas' vs ml' →
      L vs ml') :
    wp Γ Q X (expTaylorBodyExpr ctx w (scrPtr + 32#64) (w + 240#64) (w + 280#64) wp_
      stopExp maxJ Jbrk L ok j) ml := by
  dsimp only [expTaylorBodyExpr, eSext, eAdd, eIdx, eJnzEq0, eJnzNe0, eC3, eC5r]
  have hw5 : (5#64 : BitVec 64) * 40 = 200#64 := rfl
  have hfailT : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st1.Extends stF →
      (region scrPtr 80 ⋆ region w 320 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Jbrk (Arg.imm 0#64, Arg.var j, ())) mF := fun stF mF hwfF hExtF hmF => by
    fsteps_straight; exact hJbrk 0#64 j mF ⟨stF, vr, .indet, mv, rv, hwfF, hExtF, Or.inl rfl,
      hshLe, hrel, fun h => absurd h ex_ne01, by simp only [ex_ne01, ↓reduceIte]; exact hmF⟩
  fbranch hokNz hok0; rotate_left
  · change ok = 0#64 at hok0; subst hok0; simp only [ex_ne01, ↓reduceIte] at hml
    fsteps_straight; exact hJbrk 0#64 j ml ⟨stL, vr, .indet, mv, rv, hwfL, hExtL, Or.inl rfl,
      hshLe, hrel, fun h => absurd h ex_ne01, by simp only [ex_ne01, ↓reduceIte]; exact hml⟩
  have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1
  simp only [↓reduceIte] at hml; have hinvL := hinvL rfl
  have h65 : w + 240#64 ≠ w + 200#64 := ex_bv_ne_add (by decide)
  have hmMul := ex_binPre_left h65 (fperm% hml :
    (ArbAt stL (w + 240#64) vterm ⋆ ArbAt stL (w + 200#64) vu ⋆ _) ml)
  fsteps_straight; rw [hw5]; refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, stL, scrCap - 400, vterm, vu, _, hwfL,
    fperm% hmMul, fun ok1a st1a vterm1 mL1 _ hwf1a hExt1a => ⟨?_, ?_⟩⟩
  · intro h1 hmulT _ hmL1; subst h1; dsimp only; fguard
    have h := binLeftE h65 (fperm% hmL1 : (ArbBinRest st1a _ _ _ _ _ ⋆ _) mL1)
    fsep_apply [monoArfE hExt1a (p := w + 160#64), monoArbE hExt1a (p := w + 280#64),
      monoRestE hExt1a] at h
    have hmUD := arbUnaryPre_of_eq (fperm% h : (ArbAt st1a (w + 240#64) _ ⋆ _) mL1)
    refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, st1a, scrCap - 400, vterm1, _, hwf1a,
      fperm% hmUD, fun ok1b st1b vterm2 mL2 _ hwf1b hExt1b => ?_⟩
    have hExtL2 := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1a hExt1b)
    constructor
    · intro h1 hdivT hmL2; subst h1; dsimp only; fguard
      have h := restEqE (fperm% hmL2 : (ArbUnaryRest st1b (w + 240#64) _ _ ⋆ _) mL2)
      fsep_apply [monoArfE hExt1b (p := w + 160#64), monoArbE hExt1b (p := w + 200#64),
        monoArbE hExt1b (p := w + 280#64), monoRestE hExt1b] at h
      have hjLe30 : j.toNat ≤ 2 ^ 30 := Nat.le_trans (hmaxJN ▸ hjLe)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hprec 96) 1) (by decide))
      have hjLt63 : j.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hjLe30 (by decide)
      have hjI : j.toInt = (j.toNat : Int) := bv64_toInt_eq_toNat_of_lt hjLt63
      have hjNzI : j.toInt ≠ 0 := by rw [hjI]; exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hj1)
      have ht2Fin : ∀ u : Rat, mv = .finite u →
          vterm2.contains (CReal.ofRat (u ^ j.toNat / (natFact j.toNat : Rat))) := fun u hmu => by
        have hvu : vu.contains (CReal.ofRat u) := by
          cases vu with | indet => trivial | ball bu =>
            obtain ⟨h1', h2'⟩ := hrelU; rw [hmu] at h1'
            have hbu := (ArfVal.finite.inj h1').symm
            have hbr := (Option.some.inj h2').symm
            dsimp only [ArbVal.contains, CReal.inBall]; rw [hbu, hbr, ex_rat_sub_zero, Rat.add_zero]
            exact ⟨CReal.le_refl _, CReal.le_refl _⟩
        have h1' := hmulT _ _ (hinvL.1 u hmu).1 hvu trivial; dsimp only at h1'
        have h2' := hdivT _ h1' hjNzI
        rw [hjI, Rat.intCast_natCast, ← CReal.ofRat_mul, ← CReal.ofRat_div] at h2'
        have hstep := exp_term_step u (j.toNat - 1)
        rw [Nat.sub_add_cancel hj1] at hstep; simpa [hstep] using h2'
      have ht2NonFin : (∀ u : Rat, mv ≠ .finite u) → vterm2 = .indet := fun hnf => by
        have hvuI : vu = .indet := by
          cases vu with | indet => rfl | ball bu => exact absurd hrelU.1 (hnf bu.mid)
        refine arbVal_eq_indet_of_all_e fun r => ?_
        have hjt : CReal.ofRat (j.toInt : Rat) ≠ 0 := by
          rw [hjI]; intro h0
          have hq : ((j.toNat : Int) : Rat) = 0 :=
            CReal.ofRat_inj.mp (h0.trans CReal.ofRat_zero.symm)
          exact Rat.ne_of_gt (Rat.intCast_pos.mpr (Int.ofNat_lt.mpr hj1)) hq
        have h1' : vterm1.contains (r * CReal.ofRat (j.toInt : Rat)) := by
          have h := hmulT 1 (r * CReal.ofRat (j.toInt : Rat)) (hinvL.2 hnf)
            (by rw [hvuI]; trivial) trivial
          dsimp only at h; rwa [CReal.one_mul] at h
        have h2' := hdivT _ h1' hjNzI
        rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hjt, CReal.mul_one] at h2'
      obtain ⟨_, _, _, hmL2U⟩ := arbCtxPtrs_unpack (fperm% h)
      obtain ⟨mvt2, rvt2, hrelT2_raw, hmL2sp⟩ :=
        arb_at_unpack (fperm% hmL2U : (ArbAt st1b (w + 240#64) vterm2 ⋆ _) mL2)
      have hrelT2 : ArbValRelE vterm2 mvt2 rvt2 := by cases vterm2 <;> exact hrelT2_raw
      rw [wp_load]; dsimp only [Arg.val]; refine ⟨poolPtr, loadVal_cell64 (fperm% hmL2sp), ?_⟩
      refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨st1b, mvt2, _, hwf1b, ArfReads.of_arfAt (fperm% hmL2sp), fperm% hmL2sp,
        fun vtm mL3 hmagT _ hmL3 => ?_⟩; dsimp only; fsteps_straight
      refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by fperm hmL3))
        (MagReads.of_magAt (by fperm hmL3))
        (toMagSlotE (by fperm hmL3 : (MagAt (scrPtr + 32#64) vtm ⋆ _) mL3))
        fun vtb mL4 htbAdd hmL4 => ?_
      have hmL4p := arb_at_pack (v := vterm2) (by cases vterm2 <;> exact hrelT2)
        (fperm% hmL4 :
          (ArfAt st1b (w + 240#64) mvt2 ⋆ MagAt (w + 240#64 + 24#64) rvt2 ⋆ _) mL4)
      have hmL4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hmL4p :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
          BiPool.At poolPtr st1b ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mL4)
      obtain ⟨tbm, tbe, hwfTb, hvalTb, hldTb0, hldTb1⟩ := MagReads.load_pair
        (MagReads.of_magAt (fperm% hmL4C : (MagAt (scrPtr + 32#64) vtb ⋆ _) mL4))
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
      refine wp_join0_same (tbm = 0#64 ∨ tbe.toInt ≤ stopExp.toInt ∨ maxJ.toNat ≤ j.toNat) ?_ ?_
      · intro _ hStopCond; dsimp only [Blocks.get_here]; fsteps_straight
        refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
        refine ⟨tbm, tbe, _, hldTb0, hldTb1, hwfTb,
          toMagSlotE (fperm% hmL4C : (MagAt (scrPtr + 32#64) _ ⋆ _) mL4),
          fun vtb2 mL5 htb2 hmL5 => ?_⟩
        dsimp only; rw [hvalTb] at htb2; fsteps_straight
        refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by fperm hmL5))
          (by fperm hmL5) fun vsum' mL6 hadd hnone hind hmL6 => ?_
        fsep_apply [toMagSlotE (p := scrPtr + 32#64), toArbSlotE (p := w + 200#64),
          toArbSlotE (p := w + 240#64)] at hmL6
        fsteps_straight
        refine hJbrk 1#64 j mL6 ⟨st1b, vr, vsum', mv, rv, hwf1b, hExtL2, Or.inr rfl,
          hshLe, hrel, fun _ => ⟨hvrIn, fun u hmu => ?_, fun hnf => ?_⟩,
          by simp only [↓reduceIte]; fperm hmL6⟩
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
                    have hu0 : u.abs ^ j.toNat / (natFact j.toNat : Rat) = 0 :=
                      Rat.le_antisymm (hqt0 ▸ h1) hnn
                    rw [hu0, Rat.mul_zero]; simp only [hqt0, ↓reduceIte] at htb2; exact htb2
                  · have hd2 : dyadicVal 1 (1#64 : BitVec 64).toInt = 2 := by
                      rw [show (1#64 : BitVec 64).toInt = 1 from rfl]
                      unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
                    simp only [hqt0, ↓reduceIte] at htb2; rw [hd2] at htb2; simp only [magLe]
                    exact Rat.le_trans (by
                      rw [Rat.mul_comm]
                      exact Rat.mul_le_mul_of_nonneg_right h1 (by decide)) htb2
            have h := arb_widen_ball_rad (hinvL.1 u hmu).2 hadd hnone hind
              (δ := cExp (CReal.ofRat u) - CReal.ofRat (expPartialSum u j.toNat))
              (fun e he => by
                rw [he] at h2tb; simp only [magLe] at h2tb
                obtain ⟨ht1, ht2⟩ := htail; rw [CReal.ofRat_sub] at ht1; rw [CReal.ofRat_add] at ht2
                have hle := (CReal.ofRat_le_iff _ _).mpr h2tb
                have ⟨hb1, hb2⟩ := ex_creal_sub_bounds ht1 ht2
                exact ⟨by rw [CReal.ofRat_neg]; exact CReal.le_trans (ex_creal_neg_le_neg hle) hb1,
                  CReal.le_trans hb2 hle⟩)
            rwa [arbTrans_creal_add_sub] at h
          · have htbNone : vtb = none := by
              by_cases hj2 : 2 ≤ j.toNat
              · have hge : magLe (some (dyadicVal 1 magExpBound))
                    (some (u.abs ^ j.toNat / (natFact j.toNat : Rat))) :=
                  taylor_term_ge_expBound huHuge hj2 hjLe30
                have h := magLe_trans hge (htbFin u hmu)
                exact hvalTb.symm.trans (magWord_eq_none_of_ge_expBound hwfTb (hvalTb.symm ▸ h))
              · have hjEq1 : j.toNat = 1 :=
                  Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hj2)) hj1
                cases hvt : vtb with
                | none => rfl
                | some qt =>
                  exfalso
                  have h1 := htbFin u hmu; rw [hjEq1, hvt] at h1
                  simp only [natFact, Nat.zero_add, Nat.mul_one, Rat.pow_one, Rat.div_def] at h1
                  rw [show ((1 : Nat) : Rat) = 1 from rfl, ex_rat_inv_one, Rat.mul_one] at h1
                  have ⟨hmNz, hexpGe⟩ :=
                    magWord_exp_ge_bound_of_ge hwfTb (hvalTb.trans hvt) (Rat.le_trans huHuge h1)
                  rcases hStopCond with h0 | hle | hge
                  · exact hmNz h0
                  · exact Int.not_lt.mpr
                      (Int.le_trans (by decide : (0 : Int) ≤ magExpBound)
                        (Int.le_trans hexpGe hle)) hstopNeg
                  · rw [hmaxJN, hjEq1] at hge
                    exact Nat.not_le.mpr
                      (Nat.lt_of_lt_of_le (by decide : 1 < 96) (Nat.le_add_left 96 prec.toNat)) hge
            have htb2None : vtb2 = none := by
              rw [htbNone] at htb2; cases vtb2 <;> simp [magMul2ExpOpt, magLe] at htb2 ⊢
            rw [hnone htb2None]; trivial
        · have htb2None : vtb2 = none := by
            rw [htbNonFin hnf] at htb2; cases vtb2 <;> simp [magMul2ExpOpt, magLe] at htb2 ⊢
          exact hnone htb2None
      intro _ hJstop; fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
      refine ⟨tbm, hldTb0, ?_⟩; fbranch hm0 _hmNz
      · fsteps_straight; exact hJstop (Or.inl hm0)
      fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
      refine ⟨tbe, hldTb1, ?_⟩; fbranch heLe _heGt
      · fsteps_straight; exact hJstop (Or.inr (Or.inl heLe))
      fbranch hjGe hjLt
      · fsteps_straight; exact hJstop (Or.inr (Or.inr hjGe))
      have h76 : w + 280#64 ≠ w + 240#64 := ex_bv_ne_add (by decide)
      have hmAdd := ex_binPre_left h76 (fperm% hmL4C :
        (ArbAt st1b (w + 280#64) _ ⋆ ArbAt st1b (w + 240#64) _ ⋆ _) mL4)
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 400#64, st1b, scrCap - 400, vsum, vterm2, _, hwf1b,
        fperm% hmAdd, fun ok2 st2 vsum' mL5 _ hwf2 hExt2 => ?_⟩
      have hExtL3 := PoolState.Extends.trans hExtL2 hExt2
      have hj1N : (j + 1#64).toNat = j.toNat + 1 := ex_bv_add1_toNat hjLt63
      have hjDec : maxJ.toNat + 1 - (j + 1#64).toNat < maxJ.toNat + 1 - j.toNat := by
        rw [hj1N]; exact Nat.sub_lt_sub_left (Nat.lt_succ_of_lt hjLt) (Nat.lt_succ_self _)
      constructor
      · intro h1 haddS _ hmL5; subst h1; dsimp only
        have h := binLeftE h76 (fperm% hmL5 : (ArbBinRest st2 _ _ _ _ _ ⋆ _) mL5)
        fsep_apply [monoArfE hExt2 (p := w + 160#64), monoArbE hExt2 (p := w + 200#64),
          monoRestE hExt2, toMagSlotE (p := scrPtr + 32#64)] at h
        fsteps_straight; refine hBack (maxJ.toNat + 1 - (j + 1#64).toNat) (1#64, j + 1#64, ()) mL5
          hjDec ⟨st2, vterm2, vsum', hwf2, hExtL3, Or.inr rfl,
            by dsimp only; rw [hj1N]; exact Nat.succ_pos _,
            by dsimp only; rw [hj1N]; exact Nat.le_succ_of_le hjLt, rfl,
            fun _ => ⟨fun u hmu =>
              ⟨by dsimp only; rw [hj1N, Nat.add_sub_cancel]; exact ht2Fin u hmu,
               by dsimp only; rw [hj1N, expPartialSum_succ, CReal.ofRat_add]
                  exact haddS _ _ (hinvL.1 u hmu).2 (ht2Fin u hmu) trivial⟩,
              fun hnf => by rw [ht2NonFin hnf]; trivial⟩,
            by simp only [↓reduceIte]; fperm h⟩
      · intro h0 hmL5; subst h0; dsimp only
        have h := binLeftE h76 (fperm% hmL5 : (ArbBinRest st2 _ _ _ _ _ ⋆ _) mL5)
        have h := monoRestE hExt2 (fperm% h : (ArbUnaryRest st1b res x _ ⋆ _) mL5)
        have h := expUnpackArb_to_slot (by
          fperm h : (ArfAt st1b (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL5)
        fsep_apply [toMagSlotE (p := scrPtr + 16#64), toMagSlotE (p := scrPtr + 32#64),
          toArbSlotE (p := w + 200#64), toArbSlotE (p := w + 240#64)] at h
        fsteps_straight; exact hBack (maxJ.toNat + 1 - (j + 1#64).toNat) (0#64, j + 1#64, ()) mL5
          hjDec ⟨st2, .indet, .indet, hwf2, hExtL3, Or.inl rfl,
            by dsimp only; rw [hj1N]; exact Nat.succ_pos _,
            by dsimp only; rw [hj1N]; exact Nat.le_succ_of_le hjLt, rfl,
            fun h => by dsimp only at h; exact absurd h ex_ne01, by
              dsimp only; simp only [ex_ne01, ↓reduceIte]
              have hc := expSlots_to_region scrPtr w mL5 (fperm% h); fperm hc⟩
    · intro h0 hmL2; subst h0; dsimp only; fguard
      have h := restEqE (fperm% hmL2 : (ArbUnaryRest st1b (w + 240#64) _ _ ⋆ _) mL2)
      have h := monoRestE hExt1b (fperm% h : (ArbUnaryRest st1a res x _ ⋆ _) mL2)
      have h := expUnpackArb_to_slot
        (fperm% h : (ArfAt st1a (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL2)
      fsep_apply [toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w + 200#64),
        toArbSlotE (p := w + 280#64)] at h
      exact hfailT st1b mL2 hwf1b hExtL2 (by
        have hc := expSlots_to_region scrPtr w mL2 (fperm% h); fperm hc)
  · intro h0 hmL1; subst h0; dsimp only; fguard
    have h := binLeftE h65 (fperm% hmL1 : (ArbBinRest st1a _ _ _ _ _ ⋆ _) mL1)
    have h := monoRestE hExt1a (fperm% h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have h := expUnpackArb_to_slot
      (fperm% h : (ArfAt stL (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mL1)
    fsep_apply [toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w + 200#64),
      toArbSlotE (p := w + 280#64)] at h
    exact hfailT st1a mL1 hwf1a (PoolState.Extends.trans hExtL hExt1a) (by
      have hc := expSlots_to_region scrPtr w mL1 (fperm% h); fperm hc)
private theorem exp_finalize_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st3 : PoolState} {ctx poolPtr scrPtr w res x prec k ok3 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vsum2 : ArbVal} {R : Mem 64 → Prop} {mD : Mem 64}
    (hE : ExpEnv Γ) (hw : w = scrPtr + 80#64) (hScr : ExpScrOk scrPtr scrCap)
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
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (expFinalizeExpr ctx res scrPtr prec scrPtr (BitVec.ofNat 64 scrCap)
      (scrPtr + 16#64) (scrPtr + 32#64) (w + 280#64) k ok3) mD := by
  have ⟨hFin, hIndet, _, _, hGetMag, _, _, hMul2, _, _, _, _, _, _, _, _, _, hMagAdd, _,
    hMagIsZero, hExpm1, hMagMul, hSetRnd⟩ := hE
  have ⟨hcap58, hscrPos, hscrFit, h400Le, hcap2, hpos2, hfit2⟩ := hScr
  dsimp only [expFinalizeExpr, eAdd, eJnzEq0, eJnzNe0, eRestRet, eC1, eC1r, eC3, eC4r]
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st3.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cExp r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        region scrPtr 80 ⋆ region w 320 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
        hcap58 hscrPos hscrFit h400Le (fperm% hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
            region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt13 hExtF
      refine wp_store2 hok1 hok2 ?_; fsteps_straight
      rcases hokF01 with rfl | rfl
      · simp only [ex_ne01, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (fperm% hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => hinc rfl r hr) (fun _ _ _ _ => trivial) (fperm% hctxF)) ?_
  intro _ hJf; fbranch hok3Nz hok30; rotate_left
  · change ok3 = 0#64 at hok30; subst hok30; simp only [ex_ne01, ↓reduceIte] at hmD
    fsteps_straight; exact hJf 0#64 mD ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inl rfl,
      fun h => absurd h ex_ne01, by simp only [ex_ne01, ↓reduceIte]; fperm hmD⟩
  have h3 := hok301.resolve_left hok3Nz; subst h3; simp only [↓reduceIte] at hmD
  have hmU7 := arbUnaryPre_of_eq (fperm% hmD : (ArbAt st3 (w + 280#64) vsum2 ⋆ _) mD)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vsum2, _, hwf3, hmU7, fun vsum3 mE hsc3 _ _ hmE => ?_⟩; dsimp only
  have hmEu := restEqE (fperm% hmE : (ArbUnaryRest st3 (w + 280#64) _ vsum2 ⋆ _) mE)
  have hvsum3 : vsum3.contains (cExp (CReal.ofRat bx.mid)) := by
    have h := hsc3 _ (hvsum2 rfl)
    have heq := cExp_mul_pow2_int k.toInt (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2)
    rw [arbTrans_creal_add_sub] at heq; rwa [← heq] at h
  refine wp_join_vars1 _ (fun _ okF mF hPost => by
    dsimp only [Blocks.get_here]; fsteps_straight; exact hJf okF mF hPost) ?_
  intro _ hJf
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vsum3, hwf3, ArbReads.of_arbAt (fperm% hmEu), ?_⟩; dsimp only
  fbranch hnf3 hf3
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, fperm% hmEu, fun mF hmF => by
      dsimp only
      fsep_apply [toMagSlotE (p := scrPtr + 16#64), toArbSlotE (p := w + 280#64)] at hmF
      fsteps_straight; exact hJf 1#64 mF ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inr rfl,
        fun _ _ _ => trivial, by
          simp only [↓reduceIte]; have hc := expSlots_to_region scrPtr w mF (fperm% hmF); fperm hc⟩⟩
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
    refine ⟨some bx.rad, _, fperm% hmEu, ?_⟩; dsimp only; fbranch hxz0 hxzNz
    · obtain ⟨_, _, _, hmEU⟩ := arbCtxPtrs_unpack (fperm% hmEu)
      refine wp_arb_exp_rel_widen (radIsR := false) (radBase := scrPtr + 16#64)
        (vr := some bx.rad) (x0 := CReal.ofRat bx.mid) (P := fun r => CReal.inBall r bx)
        hGetMag hMagAdd hExpm1 hMagMul hwf3 hvsum3
        (fun r qr hr hqr _ => by
          cases hqr; obtain ⟨h1, h2⟩ := hr; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
          have ⟨hb1, hb2⟩ := ex_creal_sub_bounds h1 h2
          exact ⟨by rw [CReal.ofRat_neg]; exact hb1, hb2⟩)
        (by simp only [Bool.false_eq_true, ↓reduceIte]; fperm hmEU) fun vsum4 mE5 hvsum4 hmE5 => by
          simp only [Bool.false_eq_true, ↓reduceIte] at hmE5
          have hmE5C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hmE5 :
            (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
              cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
              BiPool.At poolPtr st3 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mE5)
          exact hJxw mE5 ⟨vsum4, hvsum4, fperm% hmE5C⟩
    · have hrad0 : bx.rad = 0 := by
        by_cases h : bx.rad = 0; · exact h
        · simp only [Option.some.injEq, h, ↓reduceIte] at hxzNz; exact absurd rfl hxzNz
      fsteps_straight; refine hJxw mE ⟨vsum3, fun r hr => ?_, fperm% hmEu⟩
      have hrEq : r = CReal.ofRat bx.mid := by
        obtain ⟨h1, h2⟩ := hr; rw [hrad0, ex_rat_sub_zero] at h1; rw [hrad0, Rat.add_zero] at h2
        exact CReal.le_antisymm h2 h1
      rw [hrEq]; exact hvsum3
  intro _ mE1 ⟨vsum4, hvsum4, hmE1⟩; dsimp only [Blocks.get_here]
  have hresNeS : res ≠ w + 280#64 := arbSlot_ne_arbAt_e
    (fperm% hmE1 : (ArbSlot res ⋆ ArbAt st3 (w + 280#64) vsum4 ⋆ _) mE1)
  have hmU := arbUnaryPre_of_disj hresNeS
    (fperm% hmE1 : (ArbSlot res ⋆ ArbAt st3 (w + 280#64) vsum4 ⋆ _) mE1)
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 400#64, st3, scrCap - 400, vsum4, _, hwf3,
    fperm% hmU, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hPackF : ∀ {P : Mem 64 → Prop},
      (P ⋆ ArbUnaryRest stF res (w + 280#64) vsum4 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
        ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mF →
      (P ⋆ ArbCtxPtrs ctx poolPtr stF (scrPtr + 400#64) (scrCap - 400) ⋆
        region scrPtr 80 ⋆ region w 320 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF := fun hm => by
    have h := restDisjE hresNeS (fperm% hm : (ArbUnaryRest stF res (w + 280#64) vsum4 ⋆ _) mF)
    fsep_apply [monoRestE hExtF, toMagSlotE (p := scrPtr + 16#64),
      toArbSlotE (p := w + 280#64)] at h
    have hc := expSlots_to_region scrPtr w mF (fperm% h); fperm hc
  constructor
  · intro h1 hrnd _ hmF; subst h1; fsteps_straight
    exact hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl, fun _ r hr => hrnd _ (hvsum4 r hr),
      by simp only [↓reduceIte]; exact hPackF (fperm% hmF)⟩
  · intro h0 hmF; subst h0; fsteps_straight
    exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl, fun h => absurd h ex_ne01, by
      simp only [ex_ne01, ↓reduceIte]; exact hPackF (fperm% hmF)⟩
private theorem exp_r_widen_and_sq_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st2 : PoolState} {ctx poolPtr scrPtr w res x prec wp_ k sHalv ok2 : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vr vsum0 : ArbVal} {mv : ArfVal} {rv : Option Rat}
    {R : Mem 64 → Prop} {mB : Mem 64}
    (hE : ExpEnv Γ) (hw : w = scrPtr + 80#64) (hScr : ExpScrOk scrPtr scrCap)
    (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (hok201 : ok2 = 0#64 ∨ ok2 = 1#64)
    (hshLe : sHalv.toNat ≤ 16) (hrel : ArbValRelE vr mv rv)
    (hsum0Spec : ok2 = 1#64 →
      vr.contains ((CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2) *
        CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))) ∧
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
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (expRWidenSqExpr ctx res scrPtr prec scrPtr (BitVec.ofNat 64 scrCap)
      (scrPtr + 16#64) (scrPtr + 32#64) (w + 160#64) (w + 280#64) wp_ k ok2 sHalv) mB := by
  have ⟨_, _, _, _, hGetMag, _, _, _, _, _, _, _, _, _, _, hMul, _, hMagAdd, _, hMagIsZero,
    hExpm1, hMagMul, _⟩ := hE
  have ⟨_, _, _, _, hcap2, hpos2, hfit2⟩ := hScr
  dsimp only [expRWidenSqExpr, eAdd, eJnzEq0, eJnzNe0, eC1r, eC5r]
  let r0Target : CReal := CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2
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
    · change ok2 = 0#64 at hok20; subst hok20; simp only [ex_ne01, ↓reduceIte] at hmB
      fsteps_straight; exact hJrw mB ⟨.indet, fun h => absurd h ex_ne01,
        by simp only [ex_ne01, ↓reduceIte]; exact hmB⟩
    have h2 := hok201.resolve_left hok2Nz; subst h2; simp only [↓reduceIte] at hmB
    fsteps_straight; refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨rv, _, fperm% hmB, ?_⟩; dsimp only; fbranch hrz0 hrzNz
    · obtain ⟨_, _, _, hmBU⟩ := arbCtxPtrs_unpack (fperm% hmB)
      have hDoneW : ∀ (vsum1 : ArbVal) (mC : Mem 64),
          (∀ y, y = rHalvTarget → vsum1.contains (cExp y)) →
          (cell64 ctx poolPtr ⋆ BiPool.At poolPtr st2 ⋆ ArbAt st2 (w + 280#64) vsum1 ⋆
            MagAt (if true then w + 160#64 + 24#64 else w + 160#64) rv ⋆
            MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
            cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
            region (scrPtr + 400#64) (scrCap - 400) ⋆ ArfAt st2 (w + 160#64) mv ⋆
            MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ ArbSlot w ⋆
            ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
            ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot res ⋆
            ArbUnaryRest st2 res x (.ball bx) ⋆ R) mC → Jrw () mC := fun vsum1 mC hvsum1 hmC => by
        simp only [↓reduceIte] at hmC
        have hmCC := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hmC :
          (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
            BiPool.At poolPtr st2 ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) mC)
        have h := expUnpackArb_to_slot (by
          fperm hmCC : (ArfAt st2 (w + 160#64) _ ⋆ MagAt (w + 160#64 + 24#64) _ ⋆ _) mC)
        exact hJrw mC ⟨vsum1, fun _ => hvsum1 _ rfl, by simp only [↓reduceIte]; fperm h⟩
      cases hmv : mv with
      | finite u =>
        refine wp_arb_exp_rel_widen (radIsR := true) (radBase := w + 160#64) (vr := rv)
          (x0 := CReal.ofRat u) (P := fun y => y = rHalvTarget)
          hGetMag hMagAdd hExpm1 hMagMul hwf2 ((hsum0Spec rfl).2.1 u hmv)
          (fun y qr hy hqr _ => by
            subst hy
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
              have ⟨hb1, hb2⟩ := ex_creal_sub_bounds hlo hhi
              exact ⟨by rw [CReal.ofRat_neg]; exact hb1, hb2⟩)
          (by simp only [↓reduceIte]; fperm hmBU) fun vsum1 mC hvsum1 hmC =>
            hDoneW vsum1 mC hvsum1 (by fperm hmC)
      | posInf | negInf | nan =>
        have hv0I : vsum0 = .indet := (hsum0Spec rfl).2.2 (fun _ h => by rw [hmv] at h; cases h)
        refine wp_arb_exp_rel_widen (radIsR := true) (radBase := w + 160#64) (vsum := vsum0)
          (vr := rv) (x0 := rHalvTarget) (P := fun y => y = rHalvTarget)
          hGetMag hMagAdd hExpm1 hMagMul hwf2 (by rw [hv0I]; trivial)
          (fun y qr hy _ hrnn => by
            subst hy; rw [CReal.sub_self, ← CReal.ofRat_zero]
            exact ⟨(CReal.ofRat_le_iff _ 0).mpr (ex_rat_neg_le_zero hrnn),
              (CReal.ofRat_le_iff 0 _).mpr hrnn⟩)
          (by simp only [↓reduceIte]; fperm hmBU) fun vsum1 mC hvsum1 hmC =>
            hDoneW vsum1 mC hvsum1 (by fperm hmC)
    · have hrv0 : rv = some 0 := by
        by_cases h : rv = some 0; · exact h
        · simp only [h, ↓reduceIte] at hrzNz; exact absurd rfl hrzNz
      fsep_apply [toArfSlotE (p := w + 160#64), toMagSlotE (p := w + 160#64 + 24#64)] at hmB
      have h := arb_slot_pack (fperm% hmB :
        (ArfSlot (w + 160#64) ⋆ MagSlot (w + 160#64 + 24#64) ⋆ _) mB)
      fsteps_straight; refine hJrw mB ⟨vsum0, fun _ => ?_, by simp only [↓reduceIte]; fperm h⟩
      cases vr with
      | indet =>
        rcases hrel with hnf | hrn
        · rw [(hsum0Spec rfl).2.2 hnf]; trivial
        · rw [hrv0] at hrn; cases hrn
      | ball br =>
        obtain ⟨rfl, hbr0⟩ := hrel
        have hrad0 : br.rad = 0 := Option.some.inj (hbr0.symm.trans hrv0)
        have hrEq : rHalvTarget = CReal.ofRat br.mid := by
          obtain ⟨h1, h2⟩ := (hsum0Spec rfl).1
          rw [hrad0, ex_rat_sub_zero] at h1; rw [hrad0, Rat.add_zero] at h2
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
      refine exp_finalize_wp hE hw hScr hwfL (PoolState.Extends.trans hExt12 hExtL) hok01
        (fun h1 => ?_) hml hQ
      have hge : sHalv.toNat ≤ si.toNat := hEx.resolve_left (by rw [h1]; exact ex_ne01.symm)
      have h := hvsIn h1
      rwa [Nat.le_antisymm hsiLe hge, Int.sub_self, dyadicVal_one_zero, CReal.ofRat_one,
        CReal.mul_one] at h) ?_
    intro _ hJex; fbranch hsiLt hsiGe; rotate_left
    · fsteps_straight; exact hJex (Or.inr hsiGe)
    fbranch hokNz hok0; rotate_left
    · change ok = 0#64 at hok0; fsteps_straight; exact hJex (Or.inl hok0)
    have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hml
    have hmSq := arbUnaryPre_to_binPre_self (resPtr := w + 280#64) (xPtr := w + 280#64)
      (arbUnaryPre_of_eq (fperm% hml : (ArbAt stL (w + 280#64) vs_ ⋆ _) ml))
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 400#64, stL, scrCap - 400, vs_, vs_, _, hwfL,
      fperm% hmSq, fun ok' st' vs' mL1 _ hwf' hExt' => ?_⟩
    have hsi1 : (si + 1#64).toNat = si.toNat + 1 :=
      ex_bv_add1_toNat (Nat.lt_of_lt_of_le hsiLt (Nat.le_trans hshLe (by decide)))
    have hsiDec : sHalv.toNat - (si + 1#64).toNat < sHalv.toNat - si.toNat := by
      rw [hsi1]; exact Nat.sub_lt_sub_left hsiLt (Nat.lt_succ_self _)
    constructor
    · intro h1 hmul _ hmL1; subst h1; dsimp only
      rw [arbBinRest_self_eq_unaryRest] at hmL1
      have h := restEqE (fperm% hmL1 : (ArbUnaryRest st' (w + 280#64) _ vs_ ⋆ _) mL1)
      have h := monoRestE hExt' (fperm% h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
      fsteps_straight; refine hBack (sHalv.toNat - (si + 1#64).toNat) (1#64, si + 1#64, ()) mL1
        hsiDec ⟨st', vs', hwf', PoolState.Extends.trans hExtL hExt', Or.inr rfl,
          by dsimp only; rw [hsi1]; exact hsiLt, rfl, fun _ => ?_,
          by simp only [↓reduceIte]; fperm h⟩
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
            rw [← Rat.zpow_add (by decide), hsi1, ex_int_sub_add1]
          have h2' : (2 : Rat) ^ (1 : Int) = 2 := rfl
          rw [h2'] at h2; rw [← h2]; exact ex_rat_add_self _
        rw [← CReal.mul_add, ← CReal.ofRat_add, hd]
      rwa [hsum] at h'
    · intro h0 hmL1; subst h0; dsimp only
      rw [arbBinRest_self_eq_unaryRest] at hmL1
      have h := restEqE (fperm% hmL1 : (ArbUnaryRest st' (w + 280#64) _ vs_ ⋆ _) mL1)
      fsep_apply [monoRestE hExt', toMagSlotE (p := scrPtr + 16#64)] at h
      fsteps_straight; exact hBack (sHalv.toNat - (si + 1#64).toNat) (0#64, si + 1#64, ()) mL1
        hsiDec ⟨st', .indet, hwf', PoolState.Extends.trans hExtL hExt', Or.inl rfl,
          by dsimp only; rw [hsi1]; exact hsiLt, rfl,
          fun h => by dsimp only at h; exact absurd h ex_ne01, by
            dsimp only; simp only [ex_ne01, ↓reduceIte]
            have hc := expSlots_to_region scrPtr w mL1 (fperm% h); fperm hc⟩
  · intro _ hL; fsteps_straight
    refine hL sHalv.toNat (ok2, 0#64, ()) mC ⟨st2, vsum1, hwf2, PoolState.Extends.refl st2, hok201,
      by dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _,
      by dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; exact (Nat.sub_zero _).symm,
      fun h1 => by
        dsimp only; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
        simpa [rHalvTarget] using hvsum1 h1, hmC⟩
private theorem rat_one_div_fact0 : (1 : Rat) / (natFact 0 : Rat) = 1 := by
  unfold natFact; rw [Rat.div_def, show ((1 : Nat) : Rat) = 1 from rfl, ex_rat_inv_one, Rat.mul_one]

private theorem exp_halve_after_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st1 : PoolState} {ctx poolPtr scrPtr w res x prec k sHalv : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vr : ArbVal} {mv : ArfVal} {rv vam : Option Rat} {R : Mem 64 → Prop}
    {mH : Mem 64}
    (hE : ExpEnv Γ) (hw : w = scrPtr + 80#64) (hScr : ExpScrOk scrPtr scrCap)
    (hprec : prec.toNat ≤ 2 ^ 28) (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hshLe : sHalv.toNat ≤ 16) (hrel : ArbValRelE vr mv rv)
    (hvrIn : vr.contains ((CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2) *
      CReal.ofRat (dyadicVal 1 (-(sHalv.toNat : Int)))))
    (hmag : magLe mv.absMagOpt vam)
    (hovf : ∀ q : Rat, mv = .finite q → vam = none → dyadicVal 1 (magExpBound - 1) ≤ q.abs)
    (hmH : (ArfAt st1 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ MagAt scrPtr vam ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mH)
    {Jtay : Cont [i64, i64]}
    (hJtay : ∀ ok2 sH mB, ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx
      (CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2) R sH ok2 mB →
      Jtay (ok2, sH, ()) mB)
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (expHalveAfterExpr ctx res scrPtr w scrPtr (BitVec.ofNat 64 scrCap) (scrPtr + 32#64)
      (w + 160#64) (w + 240#64) (w + 280#64) (prec + 32#64) 1#64 Jtay sHalv) mH := by
  have ⟨_, hIndet, hOne, _, hGetMag, hArfSet, hMagZero, _, _, _, hAdd, _, _, _, _, hMul, hDivSi,
    hMagAdd, hMagMul2, _, _, _, _⟩ := hE
  have ⟨hcap58, hscrPos, hscrFit, h400Le, hcap2, hpos2, hfit2⟩ := hScr
  dsimp only [expHalveAfterExpr, eSext, eAdd, eIdx, eJnzNe0, eRestRet, eC1, eC2]
  have hw5 : (5#64 : BitVec 64) * 40 = 200#64 := rfl
  let r0Target : CReal := CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2
  obtain ⟨amM, amE, hwfAm, hvalAm, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hmH : (MagAt scrPtr vam ⋆ _) mH))
  refine wp_join0_same (amM = 0#64 ∨ amE.toInt ≤ 0) ?_ ?_; rotate_left
  · intro _ hJok
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM, hldAm0, ?_⟩
    fbranch hmNz hm0; rotate_left; · fsteps_straight; exact hJok (Or.inl hm0)
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE, hldAm1, ?_⟩
    fsteps_straight; fbranch hePos heLe0; rotate_left; · fsteps_straight; exact hJok (Or.inr heLe0)
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, fperm% hmH, fun mI hmI => by
      dsimp only
      fsep_apply [toArfSlotE (p := w + 160#64), toMagSlotE (p := w + 160#64 + 24#64),
        toMagSlotE (p := scrPtr), toMagSlotE (p := scrPtr + 16#64)] at hmI
      have h := arb_slot_pack (fperm% hmI :
        (ArfSlot (w + 160#64) ⋆ MagSlot (w + 160#64 + 24#64) ⋆ _) mI)
      have hmIR := expSlots_to_region scrPtr w mI (fperm% h); rw [hw] at hmIR
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
        hcap58 hscrPos hscrFit h400Le (fperm% hmIR :
          (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
            region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) mI)
      refine wp_store2 hok1 hok2 ?_; fsteps_straight
      exact (hQ 1#64 st1 .indet _ (Or.inr rfl) hwf1 hExt1).1
        rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fperm% hctxF)⟩
  intro _ hAmOk; dsimp only [Blocks.get_here]
  have hmvSmallOrHuge : ∀ u : Rat, mv = .finite u →
      u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs := fun u hmu => by
    cases hvam : vam with
    | none => exact Or.inr (hovf u hmu hvam)
    | some qam =>
      left
      have hfin : amM ≠ magInfMan := fun h => by
        have := (magWord_val_is_inf_iff hwfAm).mpr h; rw [hvalAm, hvam] at this; cases this
      have hlt1 := magWord_lt_one_of_exp_le_zero hwfAm hfin hAmOk (hvalAm.trans hvam)
      rw [hmu, hvam] at hmag; simp only [ArfVal.absMagOpt, magLe] at hmag
      exact ex_rat_lt_of_le_of_lt hmag hlt1
  have hmHms := toMagSlotE (fperm% hmH : (MagAt scrPtr _ ⋆ _) mH)
  have hw54 : w + 200#64 ≠ w + 160#64 := ex_bv_ne_add (by decide)
  have hmH5 := arb_slot_unpack (p := w + 200#64) (fperm% hmHms)
  have hmHpre : (ArfUnaryPre st1 (w + 200#64) (w + 160#64) mv ⋆
      MagSlot (w + 200#64 + 24#64) ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ ArbSlot w ⋆
      ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 400#64) (scrCap - 400) ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mH := by
    unfold ArfUnaryPre; simp only [hw54, ↓reduceIte]; fperm hmH5
  fsteps_straight; rw [hw5]; refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, mv, _, hwf1, fperm% hmHpre, fun mT0 hmT0 => ?_⟩; dsimp only
  unfold ArfUnaryRest at hmT0; simp only [hw54, ↓reduceIte] at hmT0
  fsteps_straight; rw [hw5]; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, fperm% hmT0, fun mT1 hmT1 => ?_⟩; dsimp only
  obtain ⟨vu, hrelU, hmT1u⟩ := arbAt_pack_auto (fperm% hmT1 :
    (ArfAt st1 (w + 200#64) mv ⋆ MagAt (w + 200#64 + 24#64) (some 0) ⋆ _) mT1)
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, _, hwf1, fperm% hmT1u, fun mT2 hmT2 => ?_⟩; dsimp only
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, _, hwf1, fperm% hmT2, fun mT3 hmT3 => ?_⟩; dsimp only
  let maxJ : BitVec 64 := prec + 32#64 + 64#64
  have hp32 : (prec + 32#64).toNat = prec.toNat + 32 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hprec 32) (by decide))]
  have hmaxJN : maxJ.toNat = prec.toNat + 96 := by
    dsimp only [maxJ]; rw [BitVec.toNat_add, hp32, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.add_le_add_right hprec 32) 64) (by decide)), Nat.add_assoc]
  have hp40 : (prec + 32#64 + 8#64).toNat = prec.toNat + 40 := by
    rw [BitVec.toNat_add, hp32, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.add_le_add_right hprec 32) 8) (by decide)), Nat.add_assoc]
  have hp40Le : prec.toNat + 40 ≤ 2 ^ 28 + 40 := Nat.add_le_add_right hprec 40
  have ha : (prec + 32#64 + 8#64).toInt = ((prec.toNat + 40 : Nat) : Int) := by
    rw [bv64_toInt_eq_toNat_of_lt (by rw [hp40]; exact Nat.lt_of_le_of_lt hp40Le (by decide)), hp40]
  have hstopNeg : (0#64 - (prec + 32#64 + 8#64)).toInt < 0 := by
    have hlo : -(2 ^ 62 : Int) ≤ (0#64 : BitVec 64).toInt - (prec + 32#64 + 8#64).toInt := by
      rw [bv64_zero_toInt, ha, Int.zero_sub]
      exact Int.neg_le_neg (Int.ofNat_le.mpr (Nat.le_trans hp40Le (by decide)))
    have hhi : (0#64 : BitVec 64).toInt - (prec + 32#64 + 8#64).toInt < (2 ^ 63 : Int) := by
      rw [bv64_zero_toInt, ha, Int.zero_sub]
      exact Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (by decide)
    rw [bv64_toInt_sub_small hlo hhi, bv64_zero_toInt, ha, Int.zero_sub]
    exact Int.neg_neg_of_pos (Int.ofNat_lt.mpr (Nat.add_pos_right _ (by decide)))
  fsteps_straight
  refine wp_join_vars2 (fun okB _ mB =>
      ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R sHalv okB mB)
    (fun _ okB _ mB hP => by
      dsimp only [Blocks.get_here]; fsteps_straight; exact hJtay okB sHalv mB hP) ?_
  intro Jbrk hJbrk
  refine wp_loop_group (ExpTaylorLoop ctx poolPtr scrPtr w res x maxJ st1 scrCap bx mv rv vu R)
    ?_ ?_
  · rintro L _ ⟨ok, j, ⟨⟩⟩ ml hBack
      ⟨stL, vterm, vsum, hwfL, hExtL, hok01, hj1, hjLe, rfl, hinvL, hml⟩
    dsimp only [Blocks.get_here]
    exact exp_taylor_iter_wp (w := w) (wp_ := prec + 32#64) (sHalv := sHalv) (j := j)
      (stopExp := 0#64 - (prec + 32#64 + 8#64))
      hMul hDivSi hGetMag hMagAdd hMagMul2 hAdd hprec hcap2 hpos2 hfit2 hshLe hmaxJN hstopNeg
      hwfL hExtL hok01 hj1 hjLe hrel hrelU hvrIn hmvSmallOrHuge hinvL hml hJbrk hBack
  · intro _ hL; fsteps_straight
    refine hL maxJ.toNat (1#64, 1#64, ()) mT3
      ⟨st1, .ball (RatBall.point 1), .ball (RatBall.point 1),
      hwf1, PoolState.Extends.refl st1, Or.inr rfl, by decide,
      by dsimp only; rw [hmaxJN, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_assoc]
         exact Nat.le_trans (by decide : 1 ≤ 97) (Nat.le_add_left 97 prec.toNat),
      by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_sub_cancel],
      fun _ => ⟨fun u _ => ⟨by
          dsimp only; rw [show (1#64 : BitVec 64).toNat - 1 = 0 by decide, Rat.pow_zero,
            rat_one_div_fact0]; exact CReal.inBall_point 1,
        by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, expPartialSum_one]
           exact CReal.inBall_point 1⟩,
        fun _ => by rw [← CReal.ofRat_one]; exact CReal.inBall_point 1⟩,
      by simp only [↓reduceIte]; fperm hmT3⟩
private theorem exp_stage2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x prec k ok1 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {mA : Mem 64}
    (hE : ExpEnv Γ) (hw : w = scrPtr + 80#64) (hScr : ExpScrOk scrPtr scrCap)
    (hprec : prec.toNat ≤ 2 ^ 28)
    (hP : ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R k ok1 mA)
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (expStage2Expr ctx res scrPtr w prec scrPtr (BitVec.ofNat 64 scrCap)
      (scrPtr + 16#64) (scrPtr + 32#64) (w + 160#64) (w + 240#64) (w + 280#64)
      (prec + 32#64) k ok1) mA := by
  have ⟨_, _, _, _, hGetMag, _, _, hMul2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hE
  have ⟨_, _, _, _, hcap2, hpos2, hfit2⟩ := hScr
  obtain ⟨st1, vr0, hwf1, hExt1, hok101, hvr0In, hmA⟩ := hP
  dsimp only [expStage2Expr, eJnzNe0]
  let r0Target : CReal := CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * cLog2
  refine wp_join_vars2 (fun ok2 sHalv mB =>
      ExpTaylorPost ctx poolPtr scrPtr w res x st1 scrCap bx r0Target R sHalv ok2 mB) ?_ ?_
  rotate_left
  · intro Jtay hJtay; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10; simp only [ex_ne01, ↓reduceIte] at hmA
      fsteps_straight; exact hJtay 0#64 0#64 mA ⟨st1, .indet, .indet, .nan, none, hwf1,
        PoolState.Extends.refl st1, Or.inl rfl, by decide, Or.inr rfl,
        fun h => absurd h ex_ne01, by simp only [ex_ne01, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    exact exp_halve_loop_wp (w := w) hGetMag hMul2 hcap2 hpos2 hfit2 hwf1 (hvr0In rfl)
      (fperm% hmA) fun sHalv mH vr mv rv vam hshLe hrel hvrIn hmag hovf hmH =>
        exp_halve_after_wp hE hw hScr hprec hwf1 hExt1 hshLe hrel hvrIn hmag hovf hmH hJtay hQ
  intro _ ok2 sHalv mB ⟨st2, vr, vsum0, mv, rv, hwf2, hExt2, hok201, hshLe, hrel, hsum0Spec, hmB⟩
  dsimp only [Blocks.get_here]
  exact exp_r_widen_and_sq_wp hE hw hScr hwf2 (PoolState.Extends.trans hExt1 hExt2)
    hok201 hshLe hrel hsum0Spec hmB hQ
private theorem exp_after_alloc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr res x prec : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hE : ExpEnv Γ) (hScr : ExpScrOk scrPtr scrCap) (hprec : prec.toNat ≤ 2 ^ 28) (hwf : st.Wf)
    (hm2 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 400#64) (scrCap - 400) ⋆
      region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆
      ArbUnaryPre st res x (.ball bx) ⋆ R) m2)
    (hQ : ExpPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (expAfterAllocExpr ctx res x scrPtr (scrPtr + 80#64) prec scrPtr
      (BitVec.ofNat 64 scrCap)) m2 := by
  have ⟨_, hIndet, hOne, hMagSet, hGetMag, hArfSet, hMagZero, hMul2, hLog2, hDiv, hAdd,
    hGetFloor, hMulSi, hSub, hSet, _, _, _, _, _, _, _, _⟩ := hE
  have ⟨hcap58, hscrPos, hscrFit, h400Le, hcap2, hpos2, hfit2⟩ := hScr
  dsimp only [expAfterAllocExpr, eSext, eNegSext, eAdd, eIdx, eJnzNe0, eRestRet, eC1, eC2, eC3]
  let w := scrPtr + 80#64
  have hm2M := arbTrans_region_to_magSlots_sep 5 (by decide)
    (fperm% hm2 : (region scrPtr 80 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 8 (by decide) (fperm% hm2M : (region w 320 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2A)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩, _⟩ := arbUnaryPre_extract (fperm% hm2U)
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx2
  have hm1_16 : (1#64 : BitVec 64) * 16 = 16#64 := rfl
  have hm2_16 : (2#64 : BitVec 64) * 16 = 32#64 := rfl
  have hw4_40 : (4#64 : BitVec 64) * 40 = 160#64 := rfl
  have hw6_40 : (6#64 : BitVec 64) * 40 = 240#64 := rfl
  have hw7_40 : (7#64 : BitVec 64) * 40 = 280#64 := rfl
  fsteps_straight; rw [hm1_16, hm2_16, hw4_40, hw6_40, hw7_40]
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, fperm% hm2U, fun m3 hm3 => ?_⟩
  dsimp only; rw [hvalR] at hm3
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx3, _⟩, _⟩ := arbUnaryPre_extract (fperm% hm3)
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨poolPtr, loadVal_cell64 (fperm% hm3), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx3, fperm% hm3, fun vam m4 _ _ hm4 => ?_⟩; dsimp only
  have hm4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hm4 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 400#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 400)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆ _) m4)
  obtain ⟨amM, amE, _, _, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm4C : (MagAt scrPtr vam ⋆ _) m4))
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJgo
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM, hldAm0, ?_⟩
    fbranch hmNz hm0; rotate_left; · fsteps_straight; exact hJgo trivial
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE, hldAm1, ?_⟩
    fbranch heGt heLe; rotate_left; · fsteps_straight; exact hJgo trivial
    have hm4S := (arbUnaryPre_extract (fperm% hm4C)).2
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwf, fperm% hm4S, fun m5 hm5 => by
      dsimp only
      fsep_apply [toMagSlotE (p := scrPtr), toMagSlotE (p := scrPtr + 16#64)] at hm5
      have hm5R := expSlots_to_region scrPtr w m5 (fperm% hm5)
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 80) (sz2 := 320)
        hcap58 hscrPos hscrFit h400Le (fperm% hm5R :
          (ArbCtxPtrs ctx poolPtr st (scrPtr + 400#64) (scrCap - 400) ⋆
            region scrPtr 80 ⋆ region (scrPtr + 80#64) 320 ⋆ _) m5)
      refine wp_store2 hok1 hok2 ?_; fsteps_straight
      exact (hQ 1#64 st .indet _ (Or.inr rfl) hwf
        (PoolState.Extends.refl st)).1 rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (fperm% hctxF)⟩
  intro _ _; dsimp only [Blocks.get_here]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf (by fperm hm4C) fun m5 hm5 => ?_
  rw [wp_let_sext_eq]; dsimp only [Arg.val, lift1]
  refine wp_join_vars2 (ExpKRedPost ctx poolPtr scrPtr w res x st scrCap bx R) ?_ ?_; rotate_left
  · intro Jk hJk
    have hElseRun : wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
        (Arg.var (w + 160#64), Arg.var w, ()) fun _ =>
        .jump Jk (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 1#64, ())) m5 := by
      have hw40 : w + 160#64 ≠ w := ex_bv_add_ne0 (by decide)
      have hmU := arbUnaryPre_of_disj hw40
        (fperm% hm5 : (ArbSlot (w + 160#64) ⋆ ArbAt st w _ ⋆ _) m5)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .ball (RatBall.point bx.mid), _, hwf, fperm% hmU, fun m6 hm6 => ?_⟩; dsimp only
      have h := restDisjE hw40 (fperm% hm6 : (ArbUnaryRest st (w + 160#64) w _ ⋆ _) m6)
      fsep_apply [toMagSlotE (p := scrPtr), toArbSlotE (p := w)] at h
      fsteps_straight; refine hJk _ 1#64 m6 ⟨st, .ball (RatBall.point bx.mid), hwf,
        PoolState.Extends.refl st, Or.inr rfl, fun _ => ?_, by simp only [↓reduceIte]; fperm h⟩
      rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide, Rat.intCast_zero,
        CReal.ofRat_zero, CReal.zero_mul, CReal.sub_zero]; exact CReal.inBall_point bx.mid
    obtain ⟨amM5, amE5, _, _, hld50, hld51⟩ := MagReads.load_pair
      (MagReads.of_magAt (fperm% hm5 : (MagAt scrPtr vam ⋆ _) m5))
    refine wp_join0_same True (fun _ _ => by dsimp only [Blocks.get_here]; exact hElseRun) ?_
    intro _ hJelse; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM5, hld50, ?_⟩
    fbranch hmNz hm0; rotate_left; · fsteps_straight; exact hJelse trivial
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE5, hld51, ?_⟩
    fbranch heGt heLe; rotate_left; · fsteps_straight; exact hJelse trivial
    exact exp_k_reduce_wp (w := w) (wp_ := prec + 32#64)
      hOne hMul2 hLog2 hDiv hAdd hGetFloor hMulSi hSub hcap2 hpos2 hfit2 hwf (fperm% hm5) hJk
  intro _ k ok1 mA hP; dsimp only [Blocks.get_here]
  exact exp_stage2_wp hE rfl hScr hprec hP hQ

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
  have hE : ExpEnv Γ := ⟨hFin, hIndet, hOne, hMagSet, hGetMag, hArfSet, hMagZero, hMul2, hLog2,
    hDiv, hAdd, hGetFloor, hMulSi, hSub, hSet, hMul, hDivSi, hMagAdd, hMagMul2, hMagIsZero,
    hExpm1, hMagMul, hSetRnd⟩
  change wp Γ Q X (expTopExpr ctx res x prec) m
  dsimp only [expTopExpr, eAdd, eJnzEq0, eJnzNe0, eRestRet, eC1, eC1r, eC2r]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract (fperm% hm)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fperm% hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hz1 hnz1
  · have hrc1 : rc = 1#64 := h01.resolve_left hz1
    obtain ⟨b, hb, h1, h2⟩ := h1iff.mp hrc1; cases hb
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x _ ⋆ R,
      hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight
        refine (hQ 1#64 st (.ball (RatBall.point 1)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun r hr _ => ?_) (fun _ _ _ _ => trivial)
          (fperm% hm1)
        rw [ArbVal.isZero_eq_zero rfl h1 h2 hr, cExp_zero_staged, ← CReal.ofRat_one]
        exact CReal.inBall_point 1⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 80) (sz2 := 320) (n2 := 8#64) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fperm% hm) ?_ ?_
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (fperm% hmF)).2
    fsteps_straight; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (fperm% hmS)
  intro m2 _ _ _ h400Le _ _ hm2
  obtain ⟨hcap2, hpos2, hfit2, _⟩ := arbCtxPtrs_unpack (fperm% hm2)
  exact exp_after_alloc_wp hE ⟨hcap58, hscrPos, hscrFit, h400Le, hcap2, hpos2, hfit2⟩ hprec hwf
    (fperm% hm2) hQ

/-! ## 3. Shared Pure & Frame Helpers Exported for `ArbTransTrig` -/

theorem arbTrans_monoScRest {st st' : PoolState} {s c x : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st')
    (hm : (ArbSinCosRest st s c x v ⋆ R) m) : (ArbSinCosRest st' s c x v ⋆ R) m :=
  sep_mono (P' := ArbSinCosRest st' s c x v) (fun _ h => ArbSinCosRest.mono he h) hm
theorem arbTrans_monoOptArb {st st' : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (he : st.Extends st') (hm : (OptArbAt st p v ⋆ R) m) :
    (OptArbAt st' p v ⋆ R) m :=
  sep_mono (P' := OptArbAt st' p v) (fun _ h => OptArbAt.mono he h) hm
theorem arbTrans_rat_zero_sub_one : (0 : Rat) - 1 = -1 := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
theorem arbTrans_rat_inv_one : (1 : Rat)⁻¹ = 1 := ex_rat_inv_one
theorem arbTrans_sc_tail_sub {s t : Rat} {target : CReal}
    (h : CReal.ofRat (s - t) ≤ target ∧ target ≤ CReal.ofRat (s + t)) :
    CReal.ofRat (-t) ≤ target - CReal.ofRat s ∧ target - CReal.ofRat s ≤ CReal.ofRat t := by
  obtain ⟨h1, h2⟩ := h; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  rw [CReal.ofRat_neg]; exact ex_creal_sub_bounds h1 h2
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
  unfold sinPartialSum; simp only [ratSum]; split
  · rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul, Rat.div_def, Rat.div_def, Rat.neg_mul]
  · rw [Rat.one_mul]
theorem arbTrans_cosPartialSum_succ (u : Rat) (j : Nat) :
    cosPartialSum u (j + 1) =
      if j % 2 = 1 then cosPartialSum u j - u ^ (2 * j) / (natFact (2 * j) : Rat)
      else cosPartialSum u j + u ^ (2 * j) / (natFact (2 * j) : Rat) := by
  unfold cosPartialSum; simp only [ratSum]; split
  · rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul, Rat.div_def, Rat.div_def, Rat.neg_mul]
  · rw [Rat.one_mul]
theorem arbTrans_sin_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    u ^ (2 * j - 1) / (natFact (2 * j - 1) : Rat) * (u * u) /
      (((2 * j) * (2 * j + 1) : Nat) : Rat) =
      u ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat) := by
  have h2j1 : 1 ≤ 2 * j := Nat.le_trans hj (Nat.le_mul_of_pos_left j (by decide))
  have h2jEq : 2 * j = (2 * j - 1) + 1 := (Nat.sub_add_cancel h2j1).symm
  have hpow : u ^ (2 * j - 1) * (u * u) = u ^ (2 * j + 1) := by
    conv => rhs; rw [show 2 * j + 1 = (2 * j - 1) + 1 + 1 from congrArg (· + 1) h2jEq,
      Rat.pow_succ, Rat.pow_succ]
    ac_rfl
  have hfact : natFact (2 * j + 1) = ((2 * j) * (2 * j + 1)) * natFact (2 * j - 1) := by
    conv => lhs; rw [show 2 * j + 1 = 2 * j + 1 from rfl, natFact, h2jEq, natFact]
    rw [← Nat.mul_assoc]; congr 1; rw [← h2jEq, Nat.mul_comm]
  rw [Rat.div_def, Rat.div_def, Rat.div_def, hfact,
    Rat.natCast_mul (a := (2 * j) * (2 * j + 1)), Rat.inv_mul_rev]
  rw [show u ^ (2 * j - 1) * (natFact (2 * j - 1) : Rat)⁻¹ * (u * u) =
    (u ^ (2 * j - 1) * (u * u)) * (natFact (2 * j - 1) : Rat)⁻¹ by ac_rfl, hpow]; ac_rfl
theorem arbTrans_cos_term_step (u : Rat) (j : Nat) (hj : 1 ≤ j) :
    u ^ (2 * j - 2) / (natFact (2 * j - 2) : Rat) * (u * u) /
      (((2 * j - 1) * (2 * j) : Nat) : Rat) =
      u ^ (2 * j) / (natFact (2 * j) : Rat) := by
  have h2j2 : 2 ≤ 2 * j := Nat.mul_le_mul_left 2 hj
  have h1 : 2 * j = (2 * j - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide) h2j2)).symm
  have h2 : 2 * j - 1 = (2 * j - 2) + 1 := by
    have h := Nat.sub_add_cancel h2j2
    exact Nat.add_right_cancel (h1.symm.trans h.symm)
  have hpow : u ^ (2 * j - 2) * (u * u) = u ^ (2 * j) := by
    conv => rhs; rw [show 2 * j = (2 * j - 2) + 1 + 1 from h1.trans (congrArg (· + 1) h2),
      Rat.pow_succ, Rat.pow_succ]
    ac_rfl
  have hfact : natFact (2 * j) = ((2 * j - 1) * (2 * j)) * natFact (2 * j - 2) := by
    conv => lhs; rw [h1, natFact, h2, natFact]
    rw [← Nat.mul_assoc]; congr 1; rw [← h2, ← h1, Nat.mul_comm]
  rw [Rat.div_def, Rat.div_def, Rat.div_def, hfact,
    Rat.natCast_mul (a := (2 * j - 1) * (2 * j)), Rat.inv_mul_rev]
  rw [show u ^ (2 * j - 2) * (natFact (2 * j - 2) : Rat)⁻¹ * (u * u) =
    (u ^ (2 * j - 2) * (u * u)) * (natFact (2 * j - 2) : Rat)⁻¹ by ac_rfl, hpow]; ac_rfl
theorem arbTrans_bv64_and3_eq_emod4 (k : BitVec 64) :
    ((k &&& 3#64).toNat : Int) = k.toInt.emod 4 := by
  have hand : (k &&& 3#64).toNat = k.toNat % 4 := by
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hmodEq : ∀ x : Int, x.emod 4 = x % 4 := fun _ => rfl
  rw [hand, hmodEq]; have hcond := k.toInt_eq_toNat_cond
  split at hcond
  · rw [hcond]; rfl
  · rw [hcond, Int.sub_emod, show ((2 ^ 64 : Nat) : Int) % 4 = 0 by decide,
      Int.sub_zero, Int.emod_emod]; rfl
theorem arbTrans_sin_denom_toInt {j : BitVec 64} (hhi : j.toNat ≤ 2 ^ 29 + 1) :
    ((2#64 * j) * (2#64 * j + 1#64)).toInt =
      (((2 * j.toNat) * (2 * j.toNat + 1) : Nat) : Int) := by
  have h2jLe : 2 * j.toNat ≤ 2 ^ 31 := Nat.le_trans (Nat.mul_le_mul_left 2 hhi) (by decide)
  have h2j1Le : 2 * j.toNat + 1 ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhi) 1) (by decide)
  have h2j : (2#64 * j).toNat = 2 * j.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2jLe (by decide))]
  have h2j1 : (2#64 * j + 1#64).toNat = 2 * j.toNat + 1 := by
    rw [BitVec.toNat_add, h2j, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2j1Le (by decide))]
  have hlt : (2 * j.toNat) * (2 * j.toNat + 1) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul h2jLe h2j1Le) (by decide)
  have hN : ((2#64 * j) * (2#64 * j + 1#64)).toNat = (2 * j.toNat) * (2 * j.toNat + 1) := by
    rw [BitVec.toNat_mul, h2j, h2j1, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  rw [bv64_toInt_eq_toNat_of_lt (by rw [hN]; exact hlt), hN]
theorem arbTrans_cos_denom_toInt {j : BitVec 64} (hj : 1 ≤ j.toNat) (hhi : j.toNat ≤ 2 ^ 29 + 1) :
    ((2#64 * j - 1#64) * (2#64 * j)).toInt =
      (((2 * j.toNat - 1) * (2 * j.toNat) : Nat) : Int) := by
  have h2jLe : 2 * j.toNat ≤ 2 ^ 31 := Nat.le_trans (Nat.mul_le_mul_left 2 hhi) (by decide)
  have h2j : (2#64 * j).toNat = 2 * j.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2jLe (by decide))]
  have h2jm : (2#64 * j - 1#64).toNat = 2 * j.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [h2j, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact Nat.le_trans hj (Nat.le_mul_of_pos_left _ (by decide)))), h2j]; rfl
  have hlt : (2 * j.toNat - 1) * (2 * j.toNat) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ 1) h2jLe) h2jLe) (by decide)
  have hN : ((2#64 * j - 1#64) * (2#64 * j)).toNat = (2 * j.toNat - 1) * (2 * j.toNat) := by
    rw [BitVec.toNat_mul, h2jm, h2j, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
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
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (ex_rat_neg_le_neg htbGe)) ht.1,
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
