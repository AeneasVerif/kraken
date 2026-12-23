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
# FrameCalc WP Proofs for `arb_atanh_small`, `arb_const_log2`, & `arb_log` (`3` Fns)
(`Proofs/ArbTransLog.lean`)
`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_atanh_small`, `arb_const_log2`, and `arb_log`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.Arb LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext
/-! ## Private `atanh` & `log` Pure Bounds Helpers -/
private abbrev toArbL := @arbTrans_arbAt_to_slot_sep
private abbrev toMagL := @arbTrans_magAt_to_slot_sep
private abbrev mnArbL := @arbTrans_arbAt_mono_sep
private abbrev mnRestL := @arbTrans_arbUnaryRest_mono_sep
private abbrev restDisjL := @arbTrans_arbUnaryRest_disj_sep
private abbrev restEqL := @arbTrans_arbUnaryRest_eq_sep
private abbrev binDisjL := @arbTrans_arbBinRest_disj_sep
private abbrev binLeftL := @arbTrans_arbBinRest_self_left_sep
private theorem atl_ne01 : (0#64 : BitVec 64) ≠ 1#64 := by decide
private theorem bv_ne_add {w a b : BitVec 64} (h : a ≠ b) : w + a ≠ w + b := fun he =>
  h (by have h' := congrArg (· - w) he; rw [BitVec.add_comm w a, BitVec.add_sub_cancel,
    BitVec.add_comm w b, BitVec.add_sub_cancel] at h'; exact h')
private theorem bv_add_ne0 {w a : BitVec 64} (h : a ≠ 0#64) : w + a ≠ w := by
  simpa only [BitVec.add_zero] using bv_ne_add (w := w) h
private theorem atl_binPre_disj {st : PoolState} {res a b : BitVec 64} {va vb : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hra : res ≠ a) (hrb : res ≠ b) (hab : a ≠ b)
    (hm : (ArbSlot res ⋆ ArbAt st a va ⋆ ArbAt st b vb ⋆ R) m) :
    (ArbBinPre st res a b va vb ⋆ R) m := by
  unfold ArbBinPre; simp only [hra, hrb, hab, ↓reduceIte]; fperm hm
private theorem atl_binPre_left {st : PoolState} {a b : BitVec 64} {va vb : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hab : a ≠ b)
    (hm : (ArbAt st a va ⋆ ArbAt st b vb ⋆ R) m) :
    (ArbBinPre st a a b va vb ⋆ R) m := by
  unfold ArbBinPre; simp only [hab, ↓reduceIte]; fperm hm
private def eSext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (n : Nat)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  .let_ { code := .sext 32 64, args := (Arg.imm (BitVec.ofNat 32 n), ()) } fun p => k p.1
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
private def eC2r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) f (Arg.var a, Arg.var b, ()) fun r => k r.1
private def eC4r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c d : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) f
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) fun r => k r.1
private def eC5r {V : Ty → Type} {L : List Ty → Type} (f : String) (a b c d e : V i64)
    (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) f
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) fun r => k r.1
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private theorem ratSub0 (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem rat0Sub (a : Rat) : (0 : Rat) - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem ratLtLe {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) fun he => Rat.not_lt.mpr (he ▸ h2) h1
private theorem ratLeLt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) fun he => Rat.not_lt.mpr (he ▸ h1) h2
private theorem ratNegLe {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (Rat.add_le_add_right (c := -a + -b)).mpr h
  rwa [show a + (-a + -b) = -b + (a + -a) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero,
    show b + (-a + -b) = -a + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem ratNegLt {a b : Rat} (h : a < b) : -b < -a := by
  have h1 := (Rat.add_lt_add_right (c := -a + -b)).mpr h
  rwa [show a + (-a + -b) = -b + (a + -a) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero,
    show b + (-a + -b) = -a + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem ratSubPos {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 := (Rat.add_lt_add_right (c := -a)).mpr h;
    rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem ratLtSub {a b : Rat} (h : 0 < b - a) : a < b := by
  have h1 := (Rat.add_lt_add_right (c := a)).mpr h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem ratSubLe {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.le_trans ((Rat.add_le_add_right (c := -c)).mpr h1)
    ((Rat.add_le_add_left (c := b)).mpr (ratNegLe h2))
private theorem ratSubSelf (a : Rat) {b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  simpa only [ratSub0] using ratSubLe (Rat.le_refl (a := a)) hb
private theorem ratLeAdd (a : Rat) {b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := a)).mpr hb
private theorem ratInv1 : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul 1⁻¹, Rat.mul_inv_cancel 1 (by decide)]
private theorem ratDivPos {a : Rat} (ha : (0 : Rat) < a) : (0 : Rat) < 1 / a := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr ha
private theorem ratDivLt1 {a : Rat} (h1 : (1 : Rat) < a) : (1 : Rat) / a < 1 := by
  have ha : (0 : Rat) < a := ratLtLe (by decide : (0 : Rat) < 1) (Rat.le_of_lt h1)
  rw [Rat.div_def, Rat.one_mul]
  have h := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr ha)
  rwa [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)] at h
private theorem atl_rat_half_mul_half : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := by
  have h4 : (4 : Rat) = 2 * 2 := by
    rw [show (4 : Rat) = ((2 * 2 : Nat) : Rat) from rfl, Rat.natCast_mul]; rfl
  have h1 : (4 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) = 1 := by
    rw [h4, show (2 * 2 : Rat) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) =
      2 * (2 * (2 : Rat)⁻¹) * (2 : Rat)⁻¹ by rw [Rat.mul_assoc, Rat.mul_assoc,
      ← Rat.mul_assoc 2 (2 : Rat)⁻¹], Rat.mul_inv_cancel 2 (by decide), Rat.mul_one,
      Rat.mul_inv_cancel 2 (by decide)]
  have h2 := congrArg ((4 : Rat)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel 4 (by decide), Rat.one_mul, Rat.mul_one] at h2
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, h2]
private theorem ratAbsLe {x b : Rat} (h : x.abs ≤ b) : -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs at h; split at h
  · rename_i hxnn
    have hnb : -b ≤ 0 := by
      have h1 := ratNegLe (Rat.le_trans hxnn h); rwa [Rat.neg_zero] at h1
    exact ⟨Rat.le_trans hnb hxnn, h⟩
  · rename_i hneg; have hlt : x < 0 := Rat.not_le.mp hneg
    have h1 := ratNegLe h; rw [Rat.neg_neg] at h1
    have hnn : 0 ≤ b := Rat.le_trans (Rat.le_of_lt
      (by have h2 := ratNegLt hlt; rwa [Rat.neg_zero] at h2)) h
    exact ⟨h1, Rat.le_trans (Rat.le_of_lt hlt) hnn⟩
private theorem ratAbsSq (m : Rat) : m.abs * m.abs = m * m := by
  unfold Rat.abs; split; · rfl
  · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem atl_rat_eq_zero_of_abs_le_zero {m : Rat} (h : m.abs ≤ 0) : m = 0 := by
  have ⟨h1, h2⟩ := ratAbsLe h; rw [Rat.neg_zero] at h1; exact Rat.le_antisymm h2 h1
private theorem ratInvLe {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := ratLtLe ha hab
  have h1 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr ha))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt ha)] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  rwa [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hb), Rat.mul_one] at h2
private theorem crNegLe {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  have h1 := CReal.add_le_add_left (c := -a + -b) h
  rwa [show -a + -b + a = -b + (a + -a) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero,
    show -a + -b + b = -a + (b + -b) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem crSubBnd {a d r : CReal} (h1 : a - d ≤ r) (h2 : r ≤ a + d) :
    -d ≤ r - a ∧ r - a ≤ d := by
  refine ⟨?_, ?_⟩
  · have h := CReal.add_le_add_left (c := -a) h1
    rwa [CReal.sub_eq_add_neg, show -a + (a + -d) = -d + (-a + a) by ac_rfl,
      CReal.neg_add_cancel, CReal.add_zero, CReal.add_comm (-a) r, ← CReal.sub_eq_add_neg] at h
  · have h := CReal.add_le_add_left (c := -a) h2
    rwa [show -a + (a + d) = d + (-a + a) by ac_rfl, CReal.neg_add_cancel, CReal.add_zero,
      CReal.add_comm (-a) r, ← CReal.sub_eq_add_neg] at h
private theorem crAddPos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a + b := by
  refine ⟨by simpa only [CReal.add_zero] using creal_add_le_add ha.1 hb.1,
    fun h0 => hb.2 (CReal.le_antisymm hb.1 ?_)⟩
  have h := CReal.add_le_add_left (c := b) ha.1
  rwa [CReal.add_zero, CReal.add_comm b a, ← h0] at h
private theorem atl_creal_div_m1_p1_dom {yR : CReal} (hyPos : (0 : CReal) < yR) :
    yR + 1 ≠ 0 ∧ -(1 : CReal) < (yR - 1) / (yR + 1) ∧ (yR - 1) / (yR + 1) < 1 := by
  have hyp1Pos : (0 : CReal) < yR + 1 := crAddPos hyPos CReal.zero_lt_one
  have hyp1Ne : yR + 1 ≠ 0 := fun h0 => hyp1Pos.2 h0.symm
  have hinvPos : (0 : CReal) < (yR + 1)⁻¹ := by
    rcases CReal.le_total 0 (yR + 1)⁻¹ with hle | hge
    · refine ⟨hle, fun h0 => CReal.one_ne_zero (by
        have h := CReal.mul_inv_cancel hyp1Ne; rw [← h0, CReal.mul_zero] at h; exact h.symm)⟩
    · have h := CReal.mul_le_mul_of_nonneg_left hge hyp1Pos.1
      rw [CReal.mul_inv_cancel hyp1Ne, CReal.mul_zero] at h
      exact absurd (CReal.le_antisymm CReal.zero_lt_one.1 h) CReal.zero_lt_one.2
  let u : CReal := (yR - 1) / (yR + 1)
  have h1 : (0 : CReal) < u + 1 := by
    have heq : u + 1 = (yR + yR) * (yR + 1)⁻¹ :=
      calc u + 1 = (yR - 1) * (yR + 1)⁻¹ + (yR + 1) * (yR + 1)⁻¹ := by
            dsimp only [u]; rw [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hyp1Ne]
        _ = (yR + yR) * (yR + 1)⁻¹ := by
            rw [← CReal.add_mul, CReal.sub_eq_add_neg,
              show yR + -1 + (yR + 1) = (yR + yR) + (1 + -1) by ac_rfl,
              CReal.add_neg_cancel, CReal.add_zero]
    rw [heq]; exact creal_mul_pos (crAddPos hyPos hyPos) hinvPos
  have h2 : (0 : CReal) < 1 - u := by
    have heq : 1 - u = (1 + 1) * (yR + 1)⁻¹ :=
      calc 1 - u = (yR + 1) * (yR + 1)⁻¹ + -((yR - 1) * (yR + 1)⁻¹) := by
            dsimp only [u]
            rw [CReal.sub_eq_add_neg, CReal.div_eq_mul_inv, CReal.mul_inv_cancel hyp1Ne]
        _ = (1 + 1) * (yR + 1)⁻¹ := by
            rw [← CReal.neg_mul, ← CReal.add_mul, CReal.sub_eq_add_neg, CReal.neg_add,
              CReal.neg_neg, show yR + 1 + (-yR + 1) = (1 + 1) + (yR + -yR) by ac_rfl,
              CReal.add_neg_cancel, CReal.add_zero]
    rw [heq]; exact creal_mul_pos (crAddPos CReal.zero_lt_one CReal.zero_lt_one) hinvPos
  refine ⟨hyp1Ne, ?_, ?_⟩
  · have hle := CReal.add_le_add_left (c := -(1 : CReal)) h1.1
    rw [CReal.add_zero, show -(1 : CReal) + (u + 1) = u + (-(1 : CReal) + 1) by ac_rfl,
      CReal.neg_add_cancel, CReal.add_zero] at hle
    exact ⟨hle, fun heq => h1.2 (by dsimp only [u]; rw [← heq, CReal.neg_add_cancel])⟩
  · have hle := CReal.add_le_add_left (c := u) h2.1
    rw [CReal.add_zero, CReal.sub_eq_add_neg, show u + (1 + -u) = 1 + (u + -u) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero] at hle
    exact ⟨hle, fun heq => h2.2 (by dsimp only [u]; rw [heq, CReal.sub_self])⟩
private theorem atl_maxK_toNat {prec : BitVec 64} (hprec : prec.toNat ≤ 2 ^ 28) :
    (2#64 * prec + 32#64).toNat = 2 * prec.toNat + 32 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (32#64 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hprec) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hprec) 32) (by decide))]
private theorem atl_2p32_lt56 {n : Nat} (h : n ≤ 2 ^ 28) : 2 * n + 32 < 2 ^ 56 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 32) (by decide)
private theorem atl_2k1_bv64 {prec k maxK : BitVec 64} (hprec : prec.toNat ≤ 2 ^ 28)
    (hmaxKN : maxK.toNat = 2 * prec.toNat + 32) (hkLe : k.toNat ≤ maxK.toNat + 1) :
    (2#64 * k + 1#64).toNat = 2 * k.toNat + 1 ∧
    (2#64 * k + 1#64).toInt = (2 * k.toNat + 1 : Int) := by
  have hkB : k.toNat ≤ 2 * 2 ^ 28 + 33 :=
    Nat.le_trans hkLe (hmaxKN ▸ Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hprec) 32) 1)
  have h2k1Lt63 : 2 * k.toNat + 1 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hkB) 1) (by decide)
  have hN : (2#64 * k + 1#64).toNat = 2 * k.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hkB) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h2k1Lt63 (by decide))]
  refine ⟨hN, ?_⟩; rw [bv64_toInt_eq_toNat_of_lt (hN ▸ h2k1Lt63), hN]
  simp only [Int.natCast_add, Int.natCast_mul]; rfl
private theorem atl_add24_le28 {prec : BitVec 64} (hprec : prec.toNat ≤ 2 ^ 27) :
    (prec + 24#64).toNat ≤ 2 ^ 28 := by
  have h1 : prec.toNat + 24 ≤ 2 ^ 28 := Nat.le_trans (Nat.add_le_add_right hprec 24) (by decide)
  rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide))]; exact h1
private theorem atl_log_hl2Prec {prec uk : BitVec 64} (hprec : prec.toNat ≤ 2 ^ 26) :
    (prec + 24#64 + (64#64 - uk.clz) + 16#64).toNat ≤ 2 ^ 27 := by
  have hclz : uk.clz.toNat ≤ 64 := by
    rw [BitVec.toNat_clz]; split
    · exact Nat.le_refl 64
    · exact Nat.sub_le _ _
  have hsub : (64#64 - uk.clz).toNat ≤ 64 := by
    rw [BitVec.toNat_sub, show (64#64 : BitVec 64).toNat = 64 from rfl]
    have h64 : uk.clz.toNat ≤ 2 ^ 64 := Nat.le_trans hclz (by decide)
    rw [show 2 ^ 64 - uk.clz.toNat + 64 = 2 ^ 64 + (64 - uk.clz.toNat) by
      rw [← Nat.sub_add_comm h64, Nat.add_sub_assoc hclz], Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 64 _) (by decide))]
    exact Nat.sub_le 64 _
  have h3 : prec.toNat + 24 + (64#64 - uk.clz).toNat + 16 ≤ 2 ^ 27 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hprec 24) hsub) 16)
      (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    show (24#64 : BitVec 64).toNat = 24 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hprec 24) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right hprec 24) hsub)
      (by decide)), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h3 (by decide))]; exact h3
private theorem atl_log_exp_bounds {xe : BitVec 64} {zx : Int}
    (helo : -arfExpBound ≤ xe.toInt) (hehi : xe.toInt ≤ arfExpBound)
    (hnaMax : biLimbs zx < biMaxLimbs) :
    -(2 ^ 60 : Int) ≤ (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt ∧
    (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt ≤ 2 ^ 60 ∧
    -(2 ^ 60 : Int) ≤ (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64 + 1#64).toInt ∧
    (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64 + 1#64).toInt ≤ 2 ^ 60 := by
  have hblLt : natBitLen zx.natAbs < 64 * biMaxLimbs :=
    Nat.lt_of_le_of_lt (natBitLen_le_64_mul_biLimbs zx)
      (Nat.mul_lt_mul_of_pos_left hnaMax (by decide))
  have hbl63 : natBitLen zx.natAbs < 2 ^ 63 := Nat.lt_trans hblLt (by unfold biMaxLimbs; decide)
  have hblN : (BitVec.ofNat 64 (natBitLen zx.natAbs)).toNat = natBitLen zx.natAbs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hbl63 (by decide))]
  have hblI : (BitVec.ofNat 64 (natBitLen zx.natAbs)).toInt = (natBitLen zx.natAbs : Int) := by
    rw [bv64_toInt_eq_toNat_of_lt (hblN.symm ▸ hbl63), hblN]
  have hblI_hi : (natBitLen zx.natAbs : Int) ≤ (64 * biMaxLimbs : Int) :=
    Int.ofNat_le.mpr (Nat.le_of_lt hblLt)
  have hlo1 : -(2 ^ 62 : Int) ≤ xe.toInt + (natBitLen zx.natAbs : Int) :=
    Int.le_trans (by unfold arfExpBound; decide) (Int.add_le_add helo (Int.natCast_nonneg _))
  have hhi1 : xe.toInt + (natBitLen zx.natAbs : Int) < 2 ^ 63 :=
    Int.lt_of_le_of_lt (Int.add_le_add hehi hblI_hi) (by unfold arfExpBound biMaxLimbs; decide)
  have h1 : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs)).toInt =
      xe.toInt + (natBitLen zx.natAbs : Int) := by
    rw [bv64_toInt_add_small (hblI ▸ hlo1) (hblI ▸ hhi1), hblI]
  have h1I : (1#64 : BitVec 64).toInt = 1 := by decide
  have hlo2 : -(2 ^ 62 : Int) ≤ (xe.toInt + (natBitLen zx.natAbs : Int)) - 1 :=
    Int.le_trans (by unfold arfExpBound; decide)
      (Int.sub_le_sub_right (Int.add_le_add helo (Int.natCast_nonneg _)) 1)
  have hhi2 : (xe.toInt + (natBitLen zx.natAbs : Int)) - 1 < 2 ^ 63 :=
    Int.lt_of_le_of_lt (Int.sub_le_sub_right (Int.add_le_add hehi hblI_hi) 1)
      (by unfold arfExpBound biMaxLimbs; decide)
  have h2 : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt =
      (xe.toInt + (natBitLen zx.natAbs : Int)) - 1 := by
    rw [bv64_toInt_sub_small (by rw [h1, h1I]; exact hlo2) (by rw [h1, h1I]; exact hhi2), h1, h1I]
  have hk0Lo : -(2 ^ 59 : Int) ≤ (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt := by
    rw [h2]; exact Int.le_trans (by unfold arfExpBound; decide)
      (Int.sub_le_sub_right (Int.add_le_add helo (Int.natCast_nonneg _)) 1)
  have hk0Hi : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt ≤ 2 ^ 59 := by
    rw [h2]; exact Int.le_trans (Int.sub_le_sub_right (Int.add_le_add hehi hblI_hi) 1)
      (by unfold arfExpBound biMaxLimbs; decide)
  have h3 : (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64 + 1#64).toInt =
      (xe + BitVec.ofNat 64 (natBitLen zx.natAbs) - 1#64).toInt + 1 := by
    rw [bv64_toInt_add_small
      (by rw [h1I]; exact Int.le_trans (by decide) (Int.add_le_add_right hk0Lo 1))
      (by rw [h1I]; exact Int.lt_of_le_of_lt (Int.add_le_add_right hk0Hi 1) (by decide)), h1I]
  exact ⟨Int.le_trans (by decide) hk0Lo, Int.le_trans hk0Hi (by decide),
    h3 ▸ Int.le_trans (by decide) (Int.add_le_add_right hk0Lo 1),
    h3 ▸ Int.le_trans (Int.add_le_add_right hk0Hi 1) (by decide)⟩
private theorem atl_neg_k_toInt {k : BitVec 64}
    (hkLo : -(2 ^ 60 : Int) ≤ k.toInt) (hkHi : k.toInt ≤ 2 ^ 60) : (0#64 - k).toInt = -k.toInt := by
  have hlo : -(2 ^ 62 : Int) ≤ (0#64 : BitVec 64).toInt - k.toInt := by
    rw [bv64_zero_toInt, Int.zero_sub]; exact Int.le_trans (by decide) (Int.neg_le_neg hkHi)
  have hhi : (0#64 : BitVec 64).toInt - k.toInt < 2 ^ 63 := by
    rw [bv64_zero_toInt, Int.zero_sub]; exact Int.lt_of_le_of_lt (Int.neg_le_neg hkLo) (by decide)
  rw [bv64_toInt_sub_small hlo hhi, bv64_zero_toInt, Int.zero_sub]
private theorem slotNeAtL {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq; have hs := arb_slot_unpack (fperm% hm)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (fperm% hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨u0, _, _, hu⟩ := arfSlot_unpack (fperm% ha : (ArfSlot p ⋆ _) m)
  obtain ⟨v0, _, _, _, hv⟩ := arfAt_unpack (fperm% hu : (ArfAt st p _ ⋆ _) m)
  exact arbTrans_sep_cell64_disjoint (fperm% hv : (cell64 p u0 ⋆ cell64 p v0 ⋆ _) m)
private theorem atNeAtL {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q :=
  slotNeAtL (fperm% (toArbL (fperm% hm : (ArbAt st p vp ⋆ _) m)))
private theorem atanhPartialSum_one (m : Rat) : atanhPartialSum m 1 = m := by
  unfold atanhPartialSum; simp only [ratSum, Nat.mul_zero, Nat.zero_add, Rat.pow_one]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.zero_add, Rat.div_def, ratInv1, Rat.mul_one]
private theorem atanhPartialSum_succ (m : Rat) (k : Nat) :
    atanhPartialSum m (k + 1) =
      atanhPartialSum m k + m ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := by
  unfold atanhPartialSum; simp [ratSum]
private theorem rat_pow_add_two_l (m : Rat) {k : Nat} (hk : 1 ≤ k) :
    m ^ (2 * k - 1) * (m * m) = m ^ (2 * k + 1) := by
  rw [← Rat.mul_assoc, ← Rat.pow_succ, ← Rat.pow_succ,
    Nat.sub_add_cancel (Nat.le_trans hk (Nat.le_mul_of_pos_left k (by decide)))]
private theorem atanh_small_dom_and_lip {bx : RatBall} {qam : Rat}
    {vbhi vb2 vgs0 vrprop : Option Rat}
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hbhi : magLe (magAddOpt (some qam) (some bx.rad)) vbhi)
    (hb2 : magLe (magMulOpt vbhi vbhi) vb2) (hgs0 : magLe (magGeomOpt vb2 0) vgs0)
    (hrprop : magLe (magMulOpt (some bx.rad) vgs0) vrprop)
    (hbhiNn : ∀ q, vbhi = some q → 0 ≤ q) {qr : Rat} (hqr : vrprop = some qr) (hqrNn : 0 ≤ qr) :
    (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
    (∀ r : CReal, CReal.inBall r bx →
      CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
      cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr) := by
  by_cases hrad0 : bx.rad = 0
  · have hEq : ∀ r : CReal, CReal.inBall r bx → r = CReal.ofRat bx.mid := fun r ⟨h1, h2⟩ => by
      rw [hrad0, ratSub0] at h1; rw [hrad0, Rat.add_zero] at h2; exact CReal.le_antisymm h2 h1
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [hEq r hr]; have ⟨hmlo, hmhi⟩ := ratAbsLe hmidHalf
      have hh : (1 / 2 : Rat) < 1 := ratDivLt1 (by decide : (1 : Rat) < 2)
      exact ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
                exact (CReal.ofRat_lt_iff _ _).mpr (ratLtLe (ratNegLt hh) hmlo),
        by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr (ratLeLt hmhi hh)⟩
    · rw [hEq r hr, CReal.sub_self, ← CReal.ofRat_zero]
      exact ⟨(CReal.ofRat_le_iff _ 0).mpr (by simpa only [Rat.neg_zero] using ratNegLe hqrNn),
        (CReal.ofRat_le_iff 0 _).mpr hqrNn⟩
  · subst hqr; cases vgs0 with
    | none => simp [magMulOpt, hrad0, magLe] at hrprop
    | some qgs => cases vb2 with
      | none => simp [magGeomOpt, magLe] at hgs0
      | some qb2 =>
        have hqb2Lt : qb2 < 1 := by
          by_cases h : qb2 < 1; · exact h
          · simp [magGeomOpt, h, show qb2 ≠ 0 from fun h0 => h (h0 ▸ (by decide : (0 : Rat) < 1)),
              magLe] at hgs0
        cases vbhi with
        | none => simp [magMulOpt, magLe] at hb2
        | some qbhi =>
          simp only [magAddOpt, magMulOpt, magLe, magGeomOpt, hqb2Lt, ↓reduceIte]
            at hbhi hb2 hgs0 hrprop
          have hgs0' : 1 / (1 - qb2) ≤ qgs := by
            by_cases h0 : qb2 = 0
            · simp only [h0, ↓reduceIte] at hgs0
              rwa [h0, ratSub0, Rat.div_def, Rat.one_mul, ratInv1]
            · simp only [h0, ↓reduceIte, Rat.pow_zero] at hgs0; exact hgs0
          have hBnn : 0 ≤ qbhi := hbhiNn qbhi rfl
          have hBLt : qbhi < 1 := by
            by_cases h : qbhi < 1; · exact h
            · have h1 : (1 : Rat) ≤ qbhi := Rat.not_lt.mp h
              have hm1 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 1)
              have hm2 := Rat.mul_le_mul_of_nonneg_right h1 hBnn
              rw [Rat.one_mul, Rat.one_mul] at hm1; rw [Rat.one_mul] at hm2
              exact absurd hqb2Lt (Rat.not_lt.mpr (Rat.le_trans (Rat.le_trans hm1 hm2) hb2))
          have ⟨hamLo, hamHi⟩ := ratAbsLe ham
          have hdom : ∀ r : CReal, CReal.inBall r bx →
              CReal.ofRat (-qbhi) ≤ r ∧ r ≤ CReal.ofRat qbhi := fun r ⟨h1, h2⟩ => by
            have hneg := ratNegLe hbhi; rw [Rat.neg_add, ← Rat.sub_eq_add_neg] at hneg
            exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr
              (Rat.le_trans hneg (ratSubLe hamLo (Rat.le_refl (a := bx.rad))))) h1,
              CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr
                (Rat.le_trans ((Rat.add_le_add_right (c := bx.rad)).mpr hamHi) hbhi))⟩
          have hmidB := hdom (CReal.ofRat bx.mid) (CReal.inBall_ofRat.mpr
            ⟨ratSubSelf bx.mid bx.rad_nonneg, ratLeAdd bx.mid bx.rad_nonneg⟩)
          refine ⟨fun r hr => ?_, fun r hr => ?_⟩
          · obtain ⟨h1, h2⟩ := hdom r hr
            have hlo : -(1 : CReal) < CReal.ofRat (-qbhi) := by
              rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
              exact (CReal.ofRat_lt_iff _ _).mpr (ratNegLt hBLt)
            have hhi : CReal.ofRat qbhi < (1 : CReal) := by
              rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr hBLt
            exact ⟨⟨CReal.le_trans hlo.1 h1, fun he => hlo.2 (CReal.le_antisymm hlo.1 (he ▸ h1))⟩,
              ⟨CReal.le_trans h2 hhi.1, fun he => hhi.2 (CReal.le_antisymm hhi.1 (he ▸ h2))⟩⟩
          · have hlip := cAtanh_lipschitz_staged hBnn hBLt bx.rad_nonneg (hdom r hr) hmidB (by
              obtain ⟨h1, h2⟩ := hr; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
              have ⟨hl, hu⟩ := crSubBnd h1 h2; exact ⟨by rwa [CReal.ofRat_neg], hu⟩)
            have hinvLe := ratInvLe (ratSubPos hqb2Lt)
              (ratSubLe (Rat.le_refl (a := 1)) hb2)
            rw [Rat.div_def, Rat.one_mul] at hgs0'
            have hbound : bx.rad / (1 - qbhi * qbhi) ≤ qr := by
              rw [Rat.div_def]
              exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hinvLe hgs0')
                bx.rad_nonneg) hrprop
            exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (ratNegLe hbound)) hlip.1,
              CReal.le_trans hlip.2 ((CReal.ofRat_le_iff _ _).mpr hbound)⟩
private theorem atanh_tail_mag_ge {m qam : Rat} {k : Nat}
    {vm2 vgs1 vgs2 vden vgs3 : Option Rat}
    (hmHalf : m.abs ≤ 1 / 2) (ham : m.abs ≤ qam)
    (hm2 : magLe (magMulOpt (some qam) (some qam)) vm2)
    (hgs1 : magLe (magGeomOpt vm2 k) vgs1) (hgs2 : magLe (magMulOpt (some qam) vgs1) vgs2)
    (hden : magLe vden (some ((2 * k + 1 : Nat) : Rat))) (hdenNn : ∀ q, vden = some q → 0 ≤ q)
    (hgs3 : magLe (magDivOpt vgs2 vden) vgs3) :
    magLe (some (m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat))) vgs3 := by
  have hm2Le : m * m ≤ 1 / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hmHalf (Rat.abs_nonneg (x := m)); rw [ratAbsSq] at h1
    exact atl_rat_half_mul_half ▸ Rat.le_trans h1
      (Rat.mul_le_mul_of_nonneg_right hmHalf (Rat.le_of_lt (ratDivPos (by decide))))
  have hm2Nn : 0 ≤ m * m := by
    rw [← ratAbsSq]; exact Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg
  have h1mPos : 0 < 1 - m * m :=
    ratSubPos (ratLeLt hm2Le (ratDivLt1 (by decide)))
  have hnumGe : magLe (some (m.abs * ((m * m) ^ k / (1 - m * m)))) vgs2 := by
    cases vgs2 with
    | none => trivial
    | some q2 => cases vgs1 with
      | none =>
        by_cases h0 : qam = 0
        · have hm0 : m = 0 := atl_rat_eq_zero_of_abs_le_zero (h0 ▸ ham)
          rw [hm0, Rat.abs_zero, Rat.zero_mul]
          simp only [magMulOpt, h0, ↓reduceIte, magLe] at hgs2; exact hgs2
        · simp [magMulOpt, h0, magLe] at hgs2
      | some q1 => cases vm2 with
        | none => simp [magGeomOpt, magLe] at hgs1
        | some qm2 =>
          have hqm2Lt : qm2 < 1 := by
            by_cases h : qm2 < 1; · exact h
            · simp [magGeomOpt, h, show qm2 ≠ 0 from fun h0 => h (h0 ▸ (by decide : (0 : Rat) < 1)),
                magLe] at hgs1
          simp only [magMulOpt, magGeomOpt, hqm2Lt, ↓reduceIte, magLe] at hm2 hgs1 hgs2
          have hmmLe : m * m ≤ qm2 := by
            have h1 := Rat.mul_le_mul_of_nonneg_left ham (Rat.abs_nonneg (x := m))
            rw [ratAbsSq] at h1
            exact Rat.le_trans (Rat.le_trans h1
              (Rat.mul_le_mul_of_nonneg_right ham (Rat.le_trans Rat.abs_nonneg ham))) hm2
          have hpowLe : (m * m) ^ k ≤ qm2 ^ k := by
            clear hden hgs1; induction k with
            | zero => simp [Rat.pow_zero]
            | succ n ih =>
              rw [Rat.pow_succ, Rat.pow_succ]
              exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hm2Nn)
                (Rat.mul_le_mul_of_nonneg_left hmmLe (Rat.pow_nonneg (Rat.le_trans hm2Nn hmmLe)))
          have hinv := ratInvLe (ratSubPos hqm2Lt)
            (ratSubLe (Rat.le_refl (a := 1)) hmmLe)
          have hgs1' : qm2 ^ k / (1 - qm2) ≤ q1 := by
            by_cases h0 : qm2 = 0
            · simp only [h0, ↓reduceIte] at hgs1; rw [h0]; cases k with
              | zero => simp only [↓reduceIte] at hgs1
                        rwa [Rat.pow_zero, ratSub0, Rat.div_def, Rat.one_mul, ratInv1]
              | succ n => simp only [Nat.add_one_ne_zero, ↓reduceIte] at hgs1
                          rwa [Rat.pow_succ, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
            · simp only [h0, ↓reduceIte] at hgs1; exact hgs1
          have hfracLe : (m * m) ^ k / (1 - m * m) ≤ q1 := by
            rw [Rat.div_def] at hgs1' ⊢
            exact Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpowLe
              (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos)))
              (Rat.mul_le_mul_of_nonneg_left hinv
                (Rat.pow_nonneg (Rat.le_trans hm2Nn hmmLe)))) hgs1'
          have hfracNn : 0 ≤ (m * m) ^ k / (1 - m * m) := by
            rw [Rat.div_def]
            exact Rat.mul_nonneg (Rat.pow_nonneg hm2Nn) (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos))
          exact Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ham hfracNn)
            (Rat.mul_le_mul_of_nonneg_left hfracLe (Rat.le_trans Rat.abs_nonneg ham))) hgs2
  have hnumNn : 0 ≤ m.abs * ((m * m) ^ k / (1 - m * m)) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.abs_nonneg
      (Rat.mul_nonneg (Rat.pow_nonneg hm2Nn) (Rat.le_of_lt (Rat.inv_pos.mpr h1mPos)))
  exact magLe_div_ui_lower hnumNn (Nat.succ_pos (2 * k)) hnumGe hden hdenNn hgs3
private def AtlScrOk (scrPtr : BitVec 64) (scrCap sz : Nat) : Prop :=
  scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ sz ≤ scrCap
private def AtlScr2Ok (scrPtr : BitVec 64) (scrCap sz : Nat) : Prop :=
  scrCap - sz < 2 ^ 58 ∧ 0 < (scrPtr + BitVec.ofNat 64 sz).toNat ∧
    (scrPtr + BitVec.ofNat 64 sz).toNat + (scrCap - sz) < 2 ^ 64
private def AtanhEnv (Γ : Env) : Prop :=
  Γ.Has "arb_indeterminate" arbIndeterminateSpec ∧ Γ.Has "arf_get_mag" arfGetMagReadsSpec ∧
  Γ.Has "mag_add" magAddSpec ∧ Γ.Has "mag_mul" magMulSpec ∧
  Γ.Has "mag_geom_series" magGeomSeriesSpec ∧ Γ.Has "arf_is_zero" arfIsZeroReadsSpec ∧
  Γ.Has "arf_zero" arfZeroSpec ∧ Γ.Has "mag_set" magSetSpec ∧
  Γ.Has "arf_set" arfSetAliasSpec ∧ Γ.Has "mag_zero" magZeroSpec ∧
  Γ.Has "arb_mul" arbMulFullSpec ∧ Γ.Has "arb_set" arbSetFullSpec ∧
  Γ.Has "mag_set_ui_lower" magSetUiLowerSpec ∧ Γ.Has "mag_div" magDivSpec ∧
  Γ.Has "arb_div_si" arbDivSiFullSpec ∧ Γ.Has "arb_add" arbAddFullSpec ∧
  Γ.Has "arb_set_round" arbSetRoundFullSpec
private def AtanhCtxU (ctx poolPtr scrPtr : BitVec 64) (st : PoolState) (scrCap : Nat) :
    Mem 64 → Prop :=
  cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
  cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆ BiPool.At poolPtr st ⋆
  region (scrPtr + 328#64) (scrCap - 328)
private def AtanhTailSlots (scrPtr w : BitVec 64) : Mem 64 → Prop :=
  MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
  ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
  ArbSlot (w + 160#64)
private def AtanhLoopDead (scrPtr w : BitVec 64) : Mem 64 → Prop :=
  MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 80#64) ⋆
  MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 120#64)
private def AtanhBrkDead (scrPtr w : BitVec 64) : Mem 64 → Prop :=
  MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
  MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
  MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
  ArbSlot (w + 120#64)
private theorem atlASlots (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      MagSlot (mw + 64#64) ⋆ MagSlot (mw + 80#64) ⋆ MagSlot (mw + 96#64) ⋆
      MagSlot (mw + 112#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ P) m') :
    (region mw 128 ⋆ region w 200 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 8 (by decide) (by
    simp only [arbTrans_magSlots, BitVec.add_assoc]; fperm hm' : (arbTrans_magSlots mw 8 ⋆ _) m')
  fperm (arbTrans_arbSlots_to_region_sep 5 (by decide) (by
    simp only [arbTrans_arbSlots, BitVec.add_assoc]; fperm h1 : (arbTrans_arbSlots w 5 ⋆ _) m'))
private def AtanhDomLip (bx : RatBall) (vrprop : Option Rat) : Prop :=
  ∀ qr, vrprop = some qr → (∀ r : CReal, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1) ∧
    (∀ r : CReal, CReal.inBall r bx → CReal.ofRat (-qr) ≤ cAtanh r - cAtanh (CReal.ofRat bx.mid) ∧
      cAtanh r - cAtanh (CReal.ofRat bx.mid) ≤ CReal.ofRat qr)
private abbrev AtanhSmallPost (Q : Post [i64]) (ctx poolPtr scrPtr res x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      (∀ r : CReal, ArbVal.contains r (.ball bx) → (-(1 : CReal) < r ∧ r < 1) →
        vres.contains (cAtanh r)) →
      (true = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) →
        -(1 : CReal) < r ∧ r < 1) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')
private abbrev AtanhSmallBreak (ctx poolPtr scrPtr w res x : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (vrprop : Option Rat) (R : Mem 64 → Prop)
    (okB : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (stB : PoolState) (vsum : ArbVal),
    stB.Wf ∧ st0.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧
    (okB = 1#64 → vsum.contains (cAtanh (CReal.ofRat bx.mid))) ∧
    ((if okB = 1#64 then
        ArbAt stB (w + 160#64) vsum ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ AtanhBrkDead scrPtr w
      else region scrPtr 128 ⋆ region w 200) ⋆
      ArbCtxPtrs ctx poolPtr stB (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stB res x (.ball bx) ⋆ R) mB
private abbrev AtanhSmallLoop (ctx poolPtr scrPtr w res x maxK : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (qam : Rat) (vrprop vm2 : Option Rat) (vx2 : ArbVal)
    (R : Mem 64 → Prop) (meas : Nat) (vs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  ∃ (stL : PoolState) (vpwr vsum : ArbVal),
    stL.Wf ∧ st0.Extends stL ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧
    1 ≤ vs.2.1.toNat ∧ vs.2.1.toNat ≤ maxK.toNat + 1 ∧ meas = maxK.toNat + 1 - vs.2.1.toNat ∧
    (vs.1 = 1#64 → vx2.contains (CReal.ofRat (bx.mid * bx.mid)) ∧
      vpwr.contains (CReal.ofRat (bx.mid ^ (2 * vs.2.1.toNat - 1))) ∧
      vsum.contains (CReal.ofRat (atanhPartialSum bx.mid vs.2.1.toNat))) ∧
    ((if vs.1 = 1#64 then
        ArbAt stL (w + 40#64) vx2 ⋆ ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 160#64) vsum ⋆
        MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
        AtanhLoopDead scrPtr w
      else region scrPtr 128 ⋆ region w 200) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml
private def atanhIndetExitExpr {V : Ty → Type} {L : List Ty → Type} (ctx res s0 c0 : V i64) :
    Expr V L [i64] :=
  eC1 "arb_indeterminate" res <| eRestRet ctx s0 c0 (Arg.imm 1)
private def atanhZeroMidExpr {V : Ty → Type} {L : List Ty → Type} (ctx res mw s0 c0 : V i64) :
    Expr V L [i64] :=
  eC1 "arf_zero" res <| eAdd res 24 fun r24 => eIdx mw 3 16 fun mw3 =>
  eC2 "mag_set" r24 mw3 <| eRestRet ctx s0 c0 (Arg.imm 1)
private def atanhExitExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw sum prec s0 c0 okB : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun r => eRestRet ctx s0 c0 (Arg.var r.1)) .nil) fun
    Js =>
  eJnzNe0 okB (eAdd sum 24 fun s24a => eAdd sum 24 fun s24b => eIdx mw 3 16 fun mw3 =>
    eC3 "mag_add" s24a s24b mw3 <| eC4r "arb_set_round" ctx res sum prec fun r =>
    .jump Js.1 (Arg.var r, ())) (.jump Js.1 (Arg.var okB, ()))
private def atanhContStepExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx w pwr sum wp_ d k ok : V i64) (Jloop : L [i64, i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ =>
    .cons (fun r => eAdd k 1 fun kn => .jump Jloop (Arg.var r.1, Arg.var kn, ())) .nil) fun Js =>
  eIdx w 3 40 fun w3 => eC5r "arb_div_si" ctx w3 pwr d wp_ fun r1 =>
  eJnzEq0 r1 (.jump Js.1 (Arg.imm 0, ())) (eIdx w 3 40 fun w3' =>
    eC5r "arb_add" ctx sum sum w3' wp_ fun r2 =>
    eJnzEq0 r2 (.jump Js.1 (Arg.imm 0, ())) (.jump Js.1 (Arg.var ok, ())))
private def atanhStopTailExpr {V : Ty → Type} {L : List Ty → Type} (mw sum d k ok : V i64)
    (Jbrk : L [i64, i64]) : Expr V L [i64] :=
  eIdx mw 6 16 fun mw6a => eIdx mw 4 16 fun mw4 => eC3 "mag_geom_series" mw6a mw4 k <|
  eIdx mw 6 16 fun mw6b => eIdx mw 6 16 fun mw6c => eC3 "mag_mul" mw6b mw mw6c <|
  eIdx mw 7 16 fun mw7a => eC2 "mag_set_ui_lower" mw7a d <|
  eIdx mw 6 16 fun mw6d => eIdx mw 6 16 fun mw6e => eIdx mw 7 16 fun mw7b =>
  eC3 "mag_div" mw6d mw6e mw7b <| eAdd sum 24 fun s24a => eAdd sum 24 fun s24b =>
  eIdx mw 6 16 fun mw6f => eC3 "mag_add" s24a s24b mw6f <| .jump Jbrk (Arg.var ok, Arg.var k, ())
private def atanhLoopBodyExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx mw w pwr sum wp_ stopExp maxK : V i64) (Jbrk Jloop : L [i64, i64]) (ok k : V i64) :
    Expr V L [i64] :=
  eJnzNe0 ok (eIdx w 1 40 fun w1 => eC5r "arb_mul" ctx pwr pwr w1 wp_ fun ok1 =>
    eJnzEq0 ok1 (.jump Jbrk (Arg.var ok1, Arg.var k, ()))
      (.load i64 (Arg.var ctx) fun pool => eIdx mw 5 16 fun mw5a =>
       eC3 "arf_get_mag" pool mw5a pwr <| eIdx mw 5 16 fun mw5b => eIdx mw 5 16 fun mw5c =>
       eAdd pwr 24 fun pwr24 => eC3 "mag_add" mw5b mw5c pwr24 <|
       .let_ { code := .mul i64, args := (Arg.imm 2, Arg.var k, ()) } fun k2 =>
       eAdd k2.1 1 fun d => .group (sig := [[]]) (fun _ =>
         .cons (fun _ => atanhStopTailExpr mw sum d k ok1 Jbrk) .nil) fun Jstop =>
       eIdx mw 5 16 fun mw5d => .load i64 (Arg.var mw5d) fun m5 =>
       eJnzEq0 m5 (.jump Jstop.1 ()) (eIdx mw 5 16 fun mw5e => eAdd mw5e 8 fun mw5e8 =>
         .load i64 (Arg.var mw5e8) fun e5 =>
         .let_ { code := .cmp .sle i64 .bool rfl, args := (Arg.var e5, Arg.var stopExp, ()) }
           fun c1 => .jnz (Arg.var c1.1) (.jump Jstop.1 ())
           (.let_ { code := .cmp .uge i64 .bool rfl, args := (Arg.var k, Arg.var maxK, ()) }
             fun c2 => .jnz (Arg.var c2.1) (.jump Jstop.1 ())
               (atanhContStepExpr ctx w pwr sum wp_ d k ok1 Jloop)))))
    (.jump Jbrk (Arg.var ok, Arg.var k, ()))
private def atanhPostMulExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw w pwr sum prec wp_ s0 c0 ok0 : V i64) : Expr V L [i64] :=
  eIdx mw 4 16 fun mw4 => eC3 "mag_mul" mw4 mw mw <| eC2 "arb_set" sum w <| eC2 "arb_set" pwr w <|
  eAdd prec 12 fun p12 => eSext 0 fun z0 =>
  .let_ { code := .sub i64, args := (Arg.var z0, Arg.var p12, ()) } fun stopExp =>
  .let_ { code := .mul i64, args := (Arg.imm 2, Arg.var prec, ()) } fun p2 =>
  eAdd p2.1 32 fun maxK =>
  .group (sig := [[i64, i64]]) (fun _ =>
    .cons (fun r => atanhExitExpr ctx res mw sum prec s0 c0 r.1) .nil) fun Jbrk =>
  .group (sig := [[i64, i64]]) (fun Jloop =>
    .cons (fun vs =>
      atanhLoopBodyExpr ctx mw w pwr sum wp_ stopExp.1 maxK Jbrk.1 Jloop.1 vs.1 vs.2.1) .nil)
    fun Jloop => .jump Jloop.1 (Arg.var ok0, Arg.imm 1, ())
private def atanhAfterGeomExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w pwr sum prec s0 c0 : V i64) : Expr V L [i64] :=
  eIdx mw 6 16 fun mw6a => eIdx mw 2 16 fun mw2 =>
  .call (as := [i64, i64, i64]) (bs := []) "mag_geom_series"
    (Arg.var mw6a, Arg.var mw2, Arg.imm 0, ()) fun _ =>
  eIdx mw 3 16 fun mw3 => eAdd x 24 fun x24 => eIdx mw 6 16 fun mw6b =>
  eC3 "mag_mul" mw3 x24 mw6b <| .call (as := [i64]) (bs := [i64]) "arf_is_zero" (Arg.var x, ())
    fun z => eJnzNe0 z.1 (atanhZeroMidExpr ctx res mw s0 c0)
    (eAdd prec 20 fun wp_ => eC2 "arf_set" w x <| eAdd w 24 fun w24 => eC1 "mag_zero" w24 <|
      eIdx w 1 40 fun w1 => eC5r "arb_mul" ctx w1 w w wp_ fun ok0 =>
      atanhPostMulExpr ctx res mw w pwr sum prec wp_ s0 c0 ok0)
private def eMagGe1 {V : Ty → Type} {L : List Ty → Type} (mw : V i64) (idx : Nat)
    (Jbig Jok : L []) : Expr V L [i64] :=
  eIdx mw idx 16 fun p => .load i64 (Arg.var p) fun m => eJnzNe0 m
    (eIdx mw idx 16 fun p' => eAdd p' 8 fun p8 => .load i64 (Arg.var p8) fun e => eSext 1 fun o =>
     .let_ { code := .cmp .sge i64 .bool rfl, args := (Arg.var e, Arg.var o, ()) } fun c =>
     .jnz (Arg.var c.1) (.jump Jbig ()) (.jump Jok ())) (.jump Jok ())
private def atanhMidExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w pwr sum prec s0 c0 : V i64) : Expr V L [i64] :=
  eIdx mw 1 16 fun mw1 => eAdd x 24 fun x24 => eC3 "mag_add" mw1 mw x24 <|
  eIdx mw 2 16 fun mw2 => eIdx mw 1 16 fun m1a => eIdx mw 1 16 fun m1b =>
  eC3 "mag_mul" mw2 m1a m1b <|
  .group (sig := [[]]) (fun _ => .cons (fun _ => atanhIndetExitExpr ctx res s0 c0) .nil) fun Jb2 =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[]]) (fun _ =>
      .cons (fun _ => atanhAfterGeomExpr ctx res x mw w pwr sum prec s0 c0) .nil)
      fun Jok2 => eMagGe1 mw 2 Jb2.1 Jok2.1) .nil) fun Jc2 => eMagGe1 mw 1 Jb2.1 Jc2.1
private def atanhAllocExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w prec s0 c0 : V i64) : Expr V L [i64] :=
  eIdx w 2 40 fun pwr => eIdx w 4 40 fun sum => .load i64 (Arg.var ctx) fun pool =>
  eC3 "arf_get_mag" pool mw x <| .group (sig := [[]]) (fun _ =>
    .cons (fun _ => atanhMidExpr ctx res x mw w pwr sum prec s0 c0) .nil) fun Jok =>
  .load i64 (Arg.var mw) fun am => eJnzNe0 am
    (.group (sig := [[]]) (fun _ => .cons (fun _ => atanhIndetExitExpr ctx res s0 c0) .nil)
       fun Jb => eAdd mw 8 fun mw8 => .load i64 (Arg.var mw8) fun e1 => eSext 0 fun z1 =>
     .let_ { code := .cmp .sgt i64 .bool rfl, args := (Arg.var e1, Arg.var z1, ()) } fun c1 =>
     .jnz (Arg.var c1.1) (.jump Jb.1 ()) (eAdd mw 8 fun mw8' => .load i64 (Arg.var mw8')
       fun e2 => eSext 0 fun z2 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var e2, Arg.var z2, ()) }
         fun c2 => .jnz (Arg.var c2.1) (.load i64 (Arg.var mw) fun m2 =>
           .let_ { code := .cmp .ugt i64 .bool rfl
                   args := (Arg.var m2, Arg.imm 536870912, ()) } fun c3 =>
           .jnz (Arg.var c3.1) (.jump Jb.1 ()) (.jump Jok.1 ())) (.jump Jok.1 ())))
    (.jump Jok.1 ())
private def atanhTopExpr {V : Ty → Type} {L : List Ty → Type} (ctx res x prec : V i64) :
    Expr V L [i64] :=
  .call (as := [i64]) (bs := [i64]) "arb_is_finite" (Arg.var x, ()) fun f =>
  eJnzEq0 f.1 (eC1 "arb_indeterminate" res <| .ret (Arg.imm 1, ()))
    (eAdd ctx 8 fun a8 => .load i64 (Arg.var a8) fun s0 =>
     eAdd ctx 16 fun a16 => .load i64 (Arg.var a16) fun c0 =>
     .let_ { code := .mul i64, args := (Arg.imm 8, Arg.imm 16, ()) } fun sz1 =>
     eC2r "arb_ctx_alloc" ctx sz1.1 fun mw =>
     .let_ { code := .mul i64, args := (Arg.imm 5, Arg.imm 40, ()) } fun sz2 =>
     eC2r "arb_ctx_alloc" ctx sz2.1 fun w =>
     .group (sig := [[]]) (fun _ => .cons (fun _ => eRestRet ctx s0 c0 (Arg.imm 0)) .nil) fun Jf =>
     eJnzEq0 mw (.jump Jf.1 ()) (eJnzEq0 w (.jump Jf.1 ())
       (atanhAllocExpr ctx res x mw w prec s0 c0)))
private theorem atanh_small_indet_exit {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hScr : AtlScrOk scrPtr scrCap 328) (hScr2 : AtlScr2Ok scrPtr scrCap 328) (hwf : st.Wf)
    (hm : (AtanhCtxU ctx poolPtr scrPtr st scrCap ⋆ ArbUnaryPre st res x (.ball bx) ⋆
      region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ R) m)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhIndetExitExpr ctx res scrPtr (BitVec.ofNat 64 scrCap)) m := by
  dsimp only [atanhIndetExitExpr, eAdd, eRestRet, eC1]; unfold AtanhCtxU at hm
  have hmC := arbCtxPtrs_pack hScr2.1 hScr2.2.1 hScr2.2.2 (fperm% hm :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m)
  refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, fperm% (arbUnaryPre_extract (fperm% hmC)).2, fun m4 hm4 => by
    dsimp only; obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
      hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hm4 :
        (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
          region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) m4)
    refine wp_store2 hok1 hok2 ?_; fsteps_straight
    exact (hQ 1#64 st .indet _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => trivial) (fun _ h => by cases h) (fperm% hctxF)⟩
private theorem atanh_zero_mid_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vbhi vb2 vgs0 vrprop : Option Rat} {R : Mem 64 → Prop}
    {m7 : Mem 64} (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hw : w = scrPtr + 128#64) (hScr : AtlScrOk scrPtr scrCap 328) (hwf : st.Wf)
    (hbm0 : bx.mid = 0) (hDomLip : AtanhDomLip bx vrprop)
    (hm7C : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbUnaryPre st res x (.ball bx) ⋆ MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 16#64) vbhi ⋆
      MagAt (scrPtr + 32#64) vb2 ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 96#64) vgs0 ⋆
      AtanhTailSlots scrPtr w ⋆ R) m7)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhZeroMidExpr ctx res scrPtr scrPtr (BitVec.ofNat 64 scrCap)) m7 := by
  dsimp only [atanhZeroMidExpr, eSext, eAdd, eIdx, eRestRet, eC1, eC2]
  unfold AtanhTailSlots at hm7C
  have hm7Sp := arb_slot_unpack (p := res) (fperm% (arbUnaryPre_extract (fperm% hm7C)).2)
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, fperm% hm7Sp, fun m8 hm8 => ?_⟩
  dsimp only; fsteps_straight; rw [show (3#64 : BitVec 64) * 16 = 48#64 from rfl]
  obtain ⟨rm8, re8, hwf8, hval8, hld80, hld81⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm8 : (MagAt (scrPtr + 48#64) vrprop ⋆ _) m8))
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨rm8, re8, _, hld80, hld81, hwf8, fperm% hm8, fun m9 hm9 => ?_⟩
  dsimp only; rw [hval8] at hm9
  obtain ⟨vres, hrel, hm9a⟩ := arbAt_pack_auto
    (fperm% hm9 : (ArfAt st res (.finite 0) ⋆ MagAt (res + 24#64) vrprop ⋆ _) m9)
  fsep_apply [toMagL (p := scrPtr), toMagL (p := scrPtr + 16#64),
    toMagL (p := scrPtr + 32#64), toMagL (p := scrPtr + 48#64),
    toMagL (p := scrPtr + 96#64)] at hm9a
  have hm9R := atlASlots scrPtr w m9 (fperm% hm9a); rw [hw] at hm9R
  obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
    hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hm9R :
      (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) m9)
  refine wp_store2 hok1 hok2 ?_; fsteps_straight
  refine (hQ 1#64 st vres _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
    (fun r hr _ => ?_) (fun _ hfin r hr => ?_) (fperm% hctxF)
  · cases vres with
    | indet => trivial
    | ball br =>
      have hlip := (hDomLip br.rad hrel.2).2 r hr
      rw [hbm0, CReal.ofRat_zero, cAtanh_zero, CReal.sub_zero] at hlip
      dsimp only [ArbVal.contains, CReal.inBall]; rw [(ArfVal.finite.inj hrel.1).symm]
      simp only [Rat.zero_add]; rw [rat0Sub]; exact hlip
  · cases vres with
    | indet => cases hfin
    | ball br => exact (hDomLip br.rad hrel.2).1 r hr
private theorem atanh_small_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr w res x prec okB : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vrprop : Option Rat} {R : Mem 64 → Prop} {mB : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 128#64) (hScr : AtlScrOk scrPtr scrCap 328)
    (hExt0 : st.Extends st0) (hDomLip : AtanhDomLip bx vrprop)
    (hBrk : AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhExitExpr ctx res scrPtr (w + 160#64) prec scrPtr (BitVec.ofNat 64 scrCap) okB)
      mB := by
  dsimp only [atanhExitExpr, eSext, eAdd, eIdx, eJnzNe0, eRestRet, eC3, eC4r]
  obtain ⟨stB, vsum, hwfB, hExtB, hokB01, hsumAtanh, hmB⟩ := hBrk
  have hExtAll0 := PoolState.Extends.trans hExt0 hExtB
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ stB.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → (∀ r, CReal.inBall r bx → vres.contains (cAtanh r)) ∧
        (vres.isFinite = true → ∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 128 ⋆ region w 200 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hincDom, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
        hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
            region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExtAll0 hExtF
      refine wp_store2 hok1 hok2 ?_; fsteps_straight; rcases hokF01 with rfl | rfl
      · simp only [atl_ne01, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (fperm% hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => (hincDom rfl).1 r hr) (fun _ hfin r hr => (hincDom rfl).2 hfin r hr)
          (fperm% hctxF)) ?_
  intro Js hJf; fbranch hokNz hok0; rotate_left
  · change okB = 0#64 at hok0; subst hok0; simp only [atl_ne01, ↓reduceIte] at hmB
    fsteps_straight; exact hJf 0#64 mB ⟨stB, .indet, hwfB, PoolState.Extends.refl stB, Or.inl rfl,
      fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; fperm hmB⟩
  have hok1 : okB = 1#64 := hokB01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hmB
  fsteps_straight; rw [show (3#64 : BitVec 64) * 16 = 48#64 from rfl]
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by fperm hmB))
    (by fperm hmB) fun vsumW mC hadd hnone hind hmC => ?_
  have hresNeS : res ≠ w + 160#64 :=
    slotNeAtL (fperm% hmC : (ArbSlot res ⋆ ArbAt stB (w + 160#64) vsumW ⋆ _) mC)
  have hmU :=
    arbUnaryPre_of_disj hresNeS (fperm% hmC : (ArbSlot res ⋆ ArbAt stB (w + 160#64) vsumW ⋆ _) mC)
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, stB, scrCap - 328, vsumW, _, hwfB,
    fperm% hmU, fun okF stF vres mF _ hwfF hExtF => ⟨?_, ?_⟩⟩
  · intro h1 hrnd hfinImp hmF; subst h1; dsimp only
    have h := restDisjL hresNeS (fperm% hmF : (ArbUnaryRest stF res (w + 160#64) vsumW ⋆ _) mF)
    fsep_apply [mnRestL hExtF, toMagL (p := scrPtr + 48#64),
      toArbL (p := w + 160#64)] at h; unfold AtanhBrkDead at h
    fsteps_straight; refine hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl,
      fun _ => ⟨fun r hr => ?_, fun hfin r hr => ?_⟩, by
        simp only [↓reduceIte]; have hc := atlASlots scrPtr w mF (fperm% h); fperm hc⟩
    · refine hrnd _ ?_
      have h' := arb_widen_ball_rad (hsumAtanh rfl) hadd hnone hind
        (δ := cAtanh r - cAtanh (CReal.ofRat bx.mid)) (fun qr hqr => (hDomLip qr hqr).2 r hr)
      rwa [arbTrans_creal_add_sub] at h'
    · have hwFin : vsumW.isFinite = true := hfinImp hfin
      cases hvr : vrprop with
      | none => rw [hnone hvr] at hwFin; cases hwFin
      | some qr => exact (hDomLip qr hvr).1 r hr
  · intro h0 hmF; subst h0; dsimp only
    have h := restDisjL hresNeS (fperm% hmF : (ArbUnaryRest stF res (w + 160#64) vsumW ⋆ _) mF)
    fsep_apply [mnRestL hExtF, toMagL (p := scrPtr + 48#64),
      toArbL (p := w + 160#64)] at h; unfold AtanhBrkDead at h
    fsteps_straight; exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlASlots scrPtr w mF (fperm% h); fperm hc⟩
private theorem atanh_small_cont_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st0 stL st1 : PoolState} {ctx poolPtr scrPtr w res x wp_ k maxK d : BitVec 64}
    {scrCap prec_toNat : Nat} {bx : RatBall} {qam : Rat} {vrprop vm2 vtb : Option Rat}
    {vx2 vpwr1 vsum : ArbVal} {R : Mem 64 → Prop} {mL2 : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hk1 : 1 ≤ k.toNat) (hkLt : k.toNat < maxK.toNat)
    (hmaxKN : maxK.toNat = 2 * prec_toNat + 32) (hprecB : prec_toNat ≤ 2 ^ 28)
    (hdI : d.toInt = (2 * k.toNat + 1 : Int)) (hwf1 : st1.Wf) (hExtL : st0.Extends stL)
    (hExt1 : stL.Extends st1) (hx2In : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))))
    (hsumIn : vsum.contains (CReal.ofRat (atanhPartialSum bx.mid k.toNat)))
    (hmL2C : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st1 (w + 40#64) vx2 ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ ArbAt st1 (w + 160#64) vsum ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
      MagAt (scrPtr + 80#64) vtb ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2)
    {L : Cont [i64, i64]}
    (hBack : ∀ meas' vs ml, meas' < maxK.toNat + 1 - k.toNat →
      AtanhSmallLoop ctx poolPtr scrPtr w res x maxK st0 scrCap bx qam vrprop vm2 vx2 R
        meas' vs ml → L vs ml) :
    wp Γ Q X (atanhContStepExpr ctx w (w + 80#64) (w + 160#64) wp_ d k 1#64 L) mL2 := by
  dsimp only [atanhContStepExpr, eSext, eAdd, eIdx, eJnzEq0, eC5r]
  have hk1Lt : (k + 1#64).toNat = k.toNat + 1 := fk_add1_56 hkLt (hmaxKN ▸ atl_2p32_lt56 hprecB)
  refine wp_join_vars1 (fun okN mN => ∃ (stN : PoolState) (vsum' : ArbVal),
      stN.Wf ∧ st1.Extends stN ∧ (okN = 0#64 ∨ okN = 1#64) ∧
      (okN = 1#64 → vsum'.contains (CReal.ofRat (atanhPartialSum bx.mid (k.toNat + 1)))) ∧
      ((if okN = 1#64 then
          ArbAt stN (w + 40#64) vx2 ⋆ ArbAt stN (w + 80#64) vpwr1 ⋆ ArbAt stN (w + 160#64) vsum' ⋆
          MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
          AtanhLoopDead scrPtr w
        else region scrPtr 128 ⋆ region w 200) ⋆
        ArbCtxPtrs ctx poolPtr stN (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stN res x (.ball bx) ⋆ R) mN)
    (fun _ okN mN ⟨stN, vsum', hwfN, hExtN, hokN01, hsum'In, hmN⟩ => by
      dsimp only [Blocks.get_here]; fsteps_straight
      refine hBack (maxK.toNat + 1 - (k + 1#64).toNat) (okN, k + 1#64, ()) mN
        (by rw [hk1Lt]; exact fk_sub_dec (Nat.lt_succ_of_lt hkLt)) ⟨stN, vpwr1, vsum', hwfN,
          .trans hExtL (.trans hExt1 hExtN), hokN01,
          by dsimp only; rw [hk1Lt]; exact Nat.le_trans hk1 (Nat.le_succ _),
          by dsimp only; rw [hk1Lt]; exact Nat.le_succ_of_le (Nat.succ_le_of_lt hkLt), rfl,
          fun h1 => ⟨hx2In, by dsimp only; rw [hk1Lt, Nat.mul_add, Nat.mul_one,
            Nat.add_sub_assoc (by decide : 1 ≤ 2)]; exact hpwr1In,
            by dsimp only; rw [hk1Lt]; exact hsum'In h1⟩, hmN⟩) ?_
  intro Js hJn; fsteps_straight; rw [show (3#64 : BitVec 64) * 40 = 120#64 from rfl]
  have hw32 : w + 120#64 ≠ w + 80#64 :=
    slotNeAtL (fperm% hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  have hmDivU := arbUnaryPre_of_disj hw32
    (fperm% hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st1, scrCap - 328, vpwr1, _, hwf1,
    fperm% hmDivU, fun ok2 st2 vterm mL3 _ hwf2 hExt2 => ⟨?_, ?_⟩⟩
  · intro h1 hdiv hmL3; subst h1; dsimp only; fguard
    have h := restDisjL hw32 (fperm% hmL3 : (ArbUnaryRest st2 _ _ _ ⋆ _) mL3)
    fsep_apply [mnArbL hExt2 (p := w + 40#64), mnArbL hExt2 (p := w + 160#64), mnRestL hExt2] at h
    have htermIn : vterm.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1) /
        ((2 * k.toNat + 1 : Nat) : Rat))) := by
      have hdN' : d.toInt = ((2 * k.toNat + 1 : Nat) : Int) := by
        rw [hdI]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      have h' := hdiv _ hpwr1In (hdN' ▸ Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [hdN', Rat.intCast_natCast, ← CReal.ofRat_div] at h'; exact h'
    have hw43 : w + 160#64 ≠ w + 120#64 :=
      atNeAtL (fperm% h : (ArbAt st2 (w + 160#64) vsum ⋆ ArbAt st2 (w + 120#64) vterm ⋆ _) mL3)
    have hmBin := atl_binPre_left hw43
      (fperm% h : (ArbAt st2 (w + 160#64) vsum ⋆ ArbAt st2 (w + 120#64) vterm ⋆ _) mL3)
    fsteps_straight; rw [show (3#64 : BitVec 64) * 40 = 120#64 from rfl]
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st2, scrCap - 328, vsum, vterm, _, hwf2,
      fperm% hmBin, fun ok3 st3 vsum' mL4 _ hwf3 hExt3 => ⟨?_, ?_⟩⟩
    · intro h1 hadd _ hmL4; subst h1; dsimp only; fguard
      have h := binLeftL hw43 (fperm% hmL4 :
        (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
      fsep_apply [mnArbL hExt3 (p := w + 40#64), mnArbL hExt3 (p := w + 80#64),
        mnRestL hExt3, toMagL (p := scrPtr + 80#64), toArbL (p := w + 120#64)] at h
      fsteps_straight; refine hJn 1#64 mL4 ⟨st3, vsum', hwf3, .trans hExt2 hExt3, Or.inr rfl,
        fun _ => ?_, by simp only [↓reduceIte]; unfold AtanhLoopDead; fperm h⟩
      rw [atanhPartialSum_succ, CReal.ofRat_add]; exact hadd _ _ hsumIn htermIn trivial
    · intro h0 hmL4; subst h0; dsimp only; fguard
      have h := binLeftL hw43 (fperm% hmL4 :
        (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
      fsep_apply [mnRestL hExt3, toMagL (p := scrPtr), toMagL (p := scrPtr + 48#64),
        toMagL (p := scrPtr + 64#64), toMagL (p := scrPtr + 80#64),
        toArbL (p := w + 40#64), toArbL (p := w + 80#64),
        toArbL (p := w + 120#64)] at h
      fsteps_straight; exact hJn 0#64 mL4 ⟨st3, .indet, hwf3, .trans hExt2 hExt3, Or.inl rfl,
        fun h => absurd h atl_ne01, by
          simp only [atl_ne01, ↓reduceIte]; have hc := atlASlots scrPtr w mL4 (fperm% h); fperm hc⟩
  · intro h0 hmL3; subst h0; dsimp only; fguard
    have h := restDisjL hw32 (fperm% hmL3 : (ArbUnaryRest st2 _ _ _ ⋆ _) mL3)
    fsep_apply [mnRestL hExt2, toMagL (p := scrPtr), toMagL (p := scrPtr + 48#64),
      toMagL (p := scrPtr + 64#64), toMagL (p := scrPtr + 80#64),
      toArbL (p := w + 40#64), toArbL (p := w + 80#64), toArbL (p := w + 160#64)] at h
    fsteps_straight; exact hJn 0#64 mL3 ⟨st2, .indet, hwf2, hExt2, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlASlots scrPtr w mL3 (fperm% h); fperm hc⟩
private theorem atanh_small_stop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st0 stL st1 : PoolState} {ctx poolPtr scrPtr w res x k d : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {qam : Rat} {vrprop vm2 vtb : Option Rat}
    {vx2 vpwr1 vsum : ArbVal} {R : Mem 64 → Prop} {mL2 : Mem 64}
    (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec) (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec) (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hm2 : magLe (magMulOpt (some qam) (some qam)) vm2) (hdN : d.toNat = 2 * k.toNat + 1)
    (hk1 : 1 ≤ k.toNat) (hwf1 : st1.Wf) (hExtL : st0.Extends stL) (hExt1 : stL.Extends st1)
    (hsumIn : vsum.contains (CReal.ofRat (atanhPartialSum bx.mid k.toNat)))
    (hmL2C : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st1 (w + 40#64) vx2 ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ ArbAt st1 (w + 160#64) vsum ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
      MagAt (scrPtr + 80#64) vtb ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆ ArbSlot w ⋆
      ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2)
    {Jbrk : Cont [i64, i64]}
    (hJbrk : ∀ okB kB mB, AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB →
      Jbrk (okB, kB, ()) mB) :
    wp Γ Q X (atanhStopTailExpr scrPtr (w + 160#64) d k 1#64 Jbrk) mL2 := by
  dsimp only [atanhStopTailExpr, eSext, eAdd, eIdx, eC2, eC3]
  have hs4 : (4#64 : BitVec 64) * 16 = 64#64 := rfl;
    have hs6 : (6#64 : BitVec 64) * 16 = 96#64 := rfl
  have hs7 : (7#64 : BitVec 64) * 16 = 112#64 := rfl; fsteps_straight; rw [hs6, hs4]
  obtain ⟨m2m, m2e, hwfM2, hvalM2, hldM20, hldM21⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hmL2C : (MagAt (scrPtr + 64#64) vm2 ⋆ _) mL2))
  refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
  refine ⟨m2m, m2e, _, hldM20, hldM21, hwfM2, fperm% hmL2C, fun vgs1 mL3 hgs1 hmL3 => ?_⟩
  dsimp only; rw [hvalM2] at hgs1; fsteps_straight; rw [hs6]
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by fperm hmL3))
    (MagReads.of_magAt (by fperm hmL3))
    (toMagL (by fperm hmL3 : (MagAt (scrPtr + 96#64) vgs1 ⋆ _) mL3)) fun vgs2 mL4 hgs2 hmL4 => ?_
  fsteps_straight; rw [hs7]; refine wp_call_spec hMagUiLo ?_; dsimp only [vals, Arg.val]
  refine ⟨_, fperm% hmL4, fun vden mL5 hden hmL5 => ?_⟩; dsimp only; fsteps_straight; rw [hs6, hs7]
  have hdenNn := magWord_val_nonneg_opt (fperm% hmL5 : (MagAt (scrPtr + 112#64) vden ⋆ _) mL5)
  refine wp_mag_div_reads hMagDiv (MagReads.of_magAt (by fperm hmL5))
    (MagReads.of_magAt (by fperm hmL5))
    (toMagL (by fperm hmL5 : (MagAt (scrPtr + 96#64) vgs2 ⋆ _) mL5)) fun vgs3 mL6 hgs3 hmL6 => ?_
  fsteps_straight; rw [hs6]
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by fperm hmL6))
    (by fperm hmL6) fun vsum' mL7 hadd hnone hind hmL7 => ?_
  have hremGe := atanh_tail_mag_ge hmidHalf ham hm2 hgs1 hgs2 (by rwa [hdN] at hden) hdenNn hgs3
  have htail := cAtanhHalf_ofRat_tail_staged hmidHalf hk1
  have hsumAtanh : vsum'.contains (cAtanh (CReal.ofRat bx.mid)) := by
    rw [cAtanh_ofRat_half_eq_staged hmidHalf]
    have h := arb_widen_ball_rad hsumIn hadd hnone hind
      (δ := cAtanhHalf (CReal.ofRat bx.mid) - CReal.ofRat (atanhPartialSum bx.mid k.toNat))
      (fun e he => by
        rw [he] at hremGe; simp only [magLe] at hremGe
        obtain ⟨ht1, ht2⟩ := htail; rw [CReal.ofRat_sub] at ht1; rw [CReal.ofRat_add] at ht2
        have ⟨hl, hu⟩ := crSubBnd ht1 ht2; have hle := (CReal.ofRat_le_iff _ _).mpr hremGe
        exact ⟨CReal.le_trans (CReal.ofRat_neg e ▸ crNegLe hle) hl, CReal.le_trans hu hle⟩)
    rwa [arbTrans_creal_add_sub] at h
  fsep_apply [toMagL (p := scrPtr), toMagL (p := scrPtr + 64#64),
    toMagL (p := scrPtr + 80#64), toMagL (p := scrPtr + 96#64),
    toMagL (p := scrPtr + 112#64), toArbL (p := w + 40#64),
    toArbL (p := w + 80#64)] at hmL7; fsteps_straight
  exact hJbrk 1#64 k mL7 ⟨st1, vsum', hwf1, .trans hExtL hExt1, Or.inr rfl, fun _ => hsumAtanh,
    by simp only [↓reduceIte]; unfold AtanhBrkDead; fperm hmL7⟩
private theorem atanh_small_loop_iter {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st0 stL : PoolState} {ctx poolPtr scrPtr w res x prec ok k maxK : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {qam : Rat} {vrprop vm2 : Option Rat}
    {vx2 vpwr vsum : ArbVal} {R : Mem 64 → Prop} {ml : Mem 64} (hE : AtanhEnv Γ)
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hm2 : magLe (magMulOpt (some qam) (some qam)) vm2) (hprec : prec.toNat ≤ 2 ^ 28)
    (hScr2 : AtlScr2Ok scrPtr scrCap 328) (hmaxKN : maxK.toNat = 2 * prec.toNat + 32)
    (hwfL : stL.Wf) (hExtL : st0.Extends stL) (hok01 : ok = 0#64 ∨ ok = 1#64)
    (hk1 : 1 ≤ k.toNat) (hkLe : k.toNat ≤ maxK.toNat + 1)
    (hinvL : ok = 1#64 → vx2.contains (CReal.ofRat (bx.mid * bx.mid)) ∧
      vpwr.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat - 1))) ∧
      vsum.contains (CReal.ofRat (atanhPartialSum bx.mid k.toNat)))
    (hml : ((if ok = 1#64 then
        ArbAt stL (w + 40#64) vx2 ⋆ ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 160#64) vsum ⋆
        MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vm2 ⋆
        AtanhLoopDead scrPtr w
      else region scrPtr 128 ⋆ region w 200) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml)
    {Jbrk L : Cont [i64, i64]}
    (hJbrk : ∀ okB kB mB, AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB →
      Jbrk (okB, kB, ()) mB)
    (hBack : ∀ meas' vs ml', meas' < maxK.toNat + 1 - k.toNat →
      AtanhSmallLoop ctx poolPtr scrPtr w res x maxK st0 scrCap bx qam vrprop vm2 vx2 R
        meas' vs ml' → L vs ml') :
    wp Γ Q X (atanhLoopBodyExpr ctx scrPtr w (w + 80#64) (w + 160#64) (prec + 20#64)
      (0#64 - (prec + 12#64)) maxK Jbrk L ok k) ml := by
  obtain ⟨_, hGetMag, hMagAdd, hMagMul, hMagGeom, _, _, _, _, _, hMul, _, hMagUiLo, hMagDiv,
    hDivSi, hAdd, _⟩ := hE
  dsimp only [atanhLoopBodyExpr, eSext, eAdd, eIdx, eJnzEq0, eJnzNe0, eC3, eC5r]
  fbranch hokNz hok0; rotate_left
  · change ok = 0#64 at hok0; subst hok0; simp only [atl_ne01, ↓reduceIte] at hml
    fsteps_straight; exact hJbrk 0#64 k ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl,
      fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; exact hml⟩
  have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hml
  obtain ⟨hx2In, hpwrIn, hsumIn⟩ := hinvL rfl; unfold AtanhLoopDead at hml
  fsteps_straight; rw [show (1#64 : BitVec 64) * 40 = 40#64 from rfl]
  have hpwNeX2 : w + 80#64 ≠ w + 40#64 :=
    atNeAtL (fperm% hml : (ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 40#64) vx2 ⋆ _) ml)
  have hmMul := atl_binPre_left hpwNeX2
    (fperm% hml : (ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 40#64) vx2 ⋆ _) ml)
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, stL, scrCap - 328, vpwr, vx2, _, hwfL,
    fperm% hmMul, fun ok1 st1 vpwr1 mL1 _ hwf1 hExt1 => ⟨?_, ?_⟩⟩
  · intro h1 hmulP _ hmL1; subst h1; dsimp only; fguard
    have h := binLeftL hpwNeX2 (fperm% hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    fsep_apply [mnArbL hExt1 (p := w + 160#64), mnRestL hExt1] at h
    have hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))) := by
      have h' := hmulP _ _ hpwrIn hx2In trivial; dsimp only at h'
      rw [← CReal.ofRat_mul, rat_pow_add_two_l bx.mid hk1] at h'; exact h'
    obtain ⟨_, _, _, hmL1U⟩ := arbCtxPtrs_unpack (fperm% h)
    have hs5 : (5#64 : BitVec 64) * 16 = 80#64 := rfl
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
    refine ⟨poolPtr, loadVal_cell64 (fperm% hmL1U), ?_⟩; fsteps_straight; rw [hs5]
    refine wp_arb_bound_abs hGetMag hMagAdd hwf1 hpwr1In (by fperm hmL1U)
      (fun _ h' => by fsteps_straight; rw [hs5]; exact h') fun vtb mL2 _ _ hmL2 => ?_
    have hmL2C := arbCtxPtrs_pack hScr2.1 hScr2.2.1 hScr2.2.2 (fperm% hmL2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) mL2)
    have ⟨hdN, hdI⟩ := atl_2k1_bv64 hprec hmaxKN hkLe
    obtain ⟨tbm, tbe, _, _, hldTb0, hldTb1⟩ := MagReads.load_pair
      (MagReads.of_magAt (fperm% hmL2C : (MagAt (scrPtr + 80#64) vtb ⋆ _) mL2))
    fsteps_straight; refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      exact atanh_small_stop_wp hMagGeom hMagMul hMagUiLo hMagDiv hMagAdd hmidHalf ham hm2
        hdN hk1 hwf1 hExtL hExt1 hsumIn (fperm% hmL2C) hJbrk
    intro _ hJstop; fsteps_straight; rw [hs5, wp_load]; dsimp only [Arg.val]
    refine ⟨tbm, hldTb0, ?_⟩; fbranch htbZ htbNz; · fsteps_straight; exact hJstop trivial
    fsteps_straight; rw [hs5, wp_load]; dsimp only [Arg.val]
    refine ⟨tbe, hldTb1, ?_⟩; fbranch htbLe htbGt; · fsteps_straight; exact hJstop trivial
    fbranch hkGe hkLtB; · fsteps_straight; exact hJstop trivial
    exact atanh_small_cont_step hDivSi hAdd hk1 hkLtB hmaxKN hprec hdI hwf1 hExtL hExt1
      hx2In hpwr1In hsumIn (fperm% hmL2C) hBack
  · intro h0 hmL1; subst h0; dsimp only; fguard
    have h := binLeftL hpwNeX2 (fperm% hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    fsep_apply [mnRestL hExt1, toMagL (p := scrPtr), toMagL (p := scrPtr + 48#64),
      toMagL (p := scrPtr + 64#64), toArbL (p := w + 40#64),
      toArbL (p := w + 160#64)] at h
    fsteps_straight; exact hJbrk 0#64 k mL1 ⟨st1, .indet, hwf1, .trans hExtL hExt1, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlASlots scrPtr w mL1 (fperm% h); fperm hc⟩
private theorem atanh_small_mul_fail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr w res x prec wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vrprop : Option Rat} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hw : w = scrPtr + 128#64) (hScr : AtlScrOk scrPtr scrCap 328)
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hm9 : (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot (w + 40#64) ⋆ ArbAt st0 w (.ball (RatBall.point bx.mid)) ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
      MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 64#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) m9)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhPostMulExpr ctx res scrPtr w (w + 80#64) (w + 160#64) prec wp_ scrPtr
      (BitVec.ofNat 64 scrCap) 0#64) m9 := by
  dsimp only [atanhPostMulExpr, eSext, eAdd, eIdx, eC2, eC3]
  fsteps_straight; rw [show (4#64 : BitVec 64) * 16 = 64#64 from rfl]
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by fperm hm9))
    (MagReads.of_magAt (by fperm hm9)) (by fperm hm9) fun _ m10 _ hm10 => ?_
  have hw40 : w + 160#64 ≠ w :=
    slotNeAtL (fperm% hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0,
    fperm% (arbUnaryPre_of_disj hw40 (fperm% hm10
      : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)),
    fun m11 hm11 => ?_⟩; dsimp only
  have hm11u := restDisjL hw40 (fperm% hm11 : (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m11)
  have hw20 : w + 80#64 ≠ w :=
    slotNeAtL (fperm% hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0,
    fperm% (arbUnaryPre_of_disj hw20 (fperm% hm11u
      : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)),
    fun m12 hm12 => ?_⟩; dsimp only; fsteps_straight
  have h := restDisjL hw20 (fperm% hm12 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m12)
  fsep_apply [toMagL (p := scrPtr), toMagL (p := scrPtr + 48#64),
    toMagL (p := scrPtr + 64#64), toArbL (p := w), toArbL (p := w + 80#64),
    toArbL (p := w + 160#64)] at h
  have hm12R := atlASlots scrPtr w m12 (fperm% h)
  let Inv := fun (ok : BitVec 64) (m : Mem 64) => ok = 0#64 ∧
    (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
      region scrPtr 128 ⋆ region w 200 ⋆ ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) m
  refine wp_join_vars2 (fun okB _ mB => Inv okB mB) ?_ ?_; rotate_left
  · intro _ hJbrk
    refine wp_loop_group (fun _ vs ml => Inv vs.1 ml) ?_ ?_
    · rintro _ _ ⟨ok, k, ⟨⟩⟩ ml _ ⟨hok0, hml⟩; subst hok0
      dsimp only [Blocks.get_here, atanhLoopBodyExpr, eJnzNe0]; fguard; fsteps_straight
      exact hJbrk 0#64 k ml ⟨rfl, hml⟩
    · intro _ hL; fsteps_straight; exact hL 0 (0#64, 1#64, ()) m12 ⟨rfl, fperm% hm12R⟩
  intro _ okB _ mB ⟨hokB0, hmB⟩; subst hokB0
  dsimp only [Blocks.get_here, atanhExitExpr, eAdd, eJnzNe0, eRestRet]
  refine wp_join_vars1 Inv (fun _ okF mF ⟨hokF0, hmF⟩ => by
    subst hokF0; dsimp only [Blocks.get_here]; rw [hw] at hmF
    obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 128) (sz2 := 200)
      hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hmF :
        (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
          region scrPtr 128 ⋆ region (scrPtr + 128#64) 200 ⋆ _) mF)
    refine wp_store2 hok1 hok2 ?_; fsteps_straight
    exact (hQ 0#64 st0 .indet _ (Or.inl rfl) hwf0 hExt0).2 rfl (fperm% hctxF)) ?_
  intro _ hJf; fguard; fsteps_straight; exact hJf 0#64 mB ⟨rfl, hmB⟩
private theorem atanh_small_post_mul_ok_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr w res x prec : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vrprop : Option Rat} {vx2 : ArbVal} {R : Mem 64 → Prop}
    {m9 : Mem 64} (hE : AtanhEnv Γ) (hw : w = scrPtr + 128#64) (hprec : prec.toNat ≤ 2 ^ 28)
    (hScr : AtlScrOk scrPtr scrCap 328) (hScr2 : AtlScr2Ok scrPtr scrCap 328)
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam) (hDomLip : AtanhDomLip bx vrprop)
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0) (hvx2 : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hm9r : (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st0 (w + 40#64) vx2 ⋆ ArbAt st0 w (.ball (RatBall.point bx.mid)) ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 48#64) vrprop ⋆
      MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 64#64) ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ MagSlot (scrPtr + 112#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) m9)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhPostMulExpr ctx res scrPtr w (w + 80#64) (w + 160#64) prec (prec + 20#64)
      scrPtr (BitVec.ofNat 64 scrCap) 1#64) m9 := by
  dsimp only [atanhPostMulExpr, eSext, eAdd, eIdx, eC2, eC3]
  fsteps_straight; rw [show (4#64 : BitVec 64) * 16 = 64#64 from rfl]
  refine wp_mag_mul_reads hE.2.2.2.1 (MagReads.of_magAt (by fperm hm9r))
    (MagReads.of_magAt (by fperm hm9r)) (by fperm hm9r) fun vm2 m10 hm2 hm10 => ?_
  have hw40 : w + 160#64 ≠ w :=
    slotNeAtL (fperm% hm10 : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)
  refine wp_call_spec hE.2.2.2.2.2.2.2.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0,
    fperm% (arbUnaryPre_of_disj hw40 (fperm% hm10
      : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m10)),
    fun m11 hm11 => ?_⟩; dsimp only
  have hm11u := restDisjL hw40 (fperm% hm11 : (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m11)
  have hw20 : w + 80#64 ≠ w :=
    slotNeAtL (fperm% hm11u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)
  refine wp_call_spec hE.2.2.2.2.2.2.2.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0,
    fperm% (arbUnaryPre_of_disj hw20 (fperm% hm11u
      : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m11)),
    fun m12 hm12 => ?_⟩; dsimp only
  have hm12u := restDisjL hw20 (fperm% hm12 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m12)
  let maxK : BitVec 64 := 2#64 * prec + 32#64
  have hmaxKN : maxK.toNat = 2 * prec.toNat + 32 := atl_maxK_toNat hprec
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]; rw [wp_let_sext_eq]; dsimp only [Arg.val, lift1]
  rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]; rw [wp_let_mul_eq]; dsimp only [Arg.val, lift2]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine wp_join_vars2 (fun okB _ mB =>
      AtanhSmallBreak ctx poolPtr scrPtr w res x st0 scrCap bx vrprop R okB mB) ?_ ?_; rotate_left
  · intro _ hJbrk
    refine wp_loop_group (AtanhSmallLoop ctx poolPtr scrPtr w res x maxK st0 scrCap bx qam
        vrprop vm2 vx2 R) ?_ ?_
    · rintro L _ ⟨ok, k, ⟨⟩⟩ ml hBack ⟨stL, vpwr, vsum, hwfL, hExtL, hok01, hk1, hkLe, rfl,
        hinvL, hml⟩; dsimp only [Blocks.get_here]
      exact atanh_small_loop_iter hE hmidHalf ham hm2 hprec hScr2 hmaxKN hwfL hExtL hok01 hk1 hkLe
        hinvL hml hJbrk hBack
    · intro _ hL; fsteps_straight
      have hm12s := toArbL (fperm% hm12u : (ArbAt st0 w _ ⋆ _) m12)
      exact hL maxK.toNat (1#64, 1#64, ()) m12 ⟨st0, .ball (RatBall.point bx.mid),
        .ball (RatBall.point bx.mid), hwf0, PoolState.Extends.refl st0, Or.inr rfl, by decide,
        by dsimp only; rw [hmaxKN, show (1#64 : BitVec 64).toNat = 1 from rfl]
           exact Nat.le_trans (by decide : 1 ≤ 33) (Nat.le_add_left _ _),
        by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_sub_cancel],
        fun _ => ⟨hvx2,
          by dsimp only; rw [show 2 * (1#64 : BitVec 64).toNat - 1 = 1 by decide, Rat.pow_one]
             exact CReal.inBall_point _,
          by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, atanhPartialSum_one]
             exact CReal.inBall_point _⟩,
        by simp only [↓reduceIte]; unfold AtanhLoopDead; fperm hm12s⟩
  intro _ okB _ mB hBrk; dsimp only [Blocks.get_here]
  exact atanh_small_exit_wp hE.2.2.1 hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hw hScr hExt0 hDomLip hBrk hQ
private theorem atanh_after_geom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x prec : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {qam : Rat} {vbhi vb2 : Option Rat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hE : AtanhEnv Γ) (hw : w = scrPtr + 128#64) (hprec : prec.toNat ≤ 2 ^ 28)
    (hScr : AtlScrOk scrPtr scrCap 328) (hScr2 : AtlScr2Ok scrPtr scrCap 328) (hwf : st.Wf)
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (ham : bx.mid.abs ≤ qam)
    (hbhi : magLe (magAddOpt (some qam) (some bx.rad)) vbhi)
    (hb2 : magLe (magMulOpt vbhi vbhi) vb2) (hbhiNn : ∀ q, vbhi = some q → 0 ≤ q)
    (hm5 : (AtanhCtxU ctx poolPtr scrPtr st scrCap ⋆ ArbUnaryPre st res x (.ball bx) ⋆
      MagAt scrPtr (some qam) ⋆ MagAt (scrPtr + 16#64) vbhi ⋆ MagAt (scrPtr + 32#64) vb2 ⋆
      MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ AtanhTailSlots scrPtr w ⋆ R) m5)
    (hQ : AtanhSmallPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (atanhAfterGeomExpr ctx res x scrPtr w (w + 80#64) (w + 160#64) prec scrPtr
      (BitVec.ofNat 64 scrCap)) m5 := by
  dsimp only [atanhAfterGeomExpr, eSext, eAdd, eIdx, eJnzNe0, eC1, eC2, eC3, eC5r]
  unfold AtanhCtxU at hm5
  obtain ⟨b2m', b2e', hwfB2', hvalB2', hldb20', hldb21'⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm5 : (MagAt (scrPtr + 32#64) vb2 ⋆ _) m5))
  fsteps_straight; rw [show (6#64 : BitVec 64) * 16 = 96#64 from rfl,
    show (2#64 : BitVec 64) * 16 = 32#64 from rfl]
  refine wp_call_spec hE.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨b2m', b2e', _, hldb20', hldb21', hwfB2', fperm% hm5, fun vgs0 m6 hgs0 hm6 => ?_⟩
  dsimp only; rw [hvalB2'] at hgs0
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx6⟩, _⟩ := arbUnaryPre_extract (fperm% hm6)
  fsteps_straight; rw [show (3#64 : BitVec 64) * 16 = 48#64 from rfl,
    show (6#64 : BitVec 64) * 16 = 96#64 from rfl]
  refine wp_mag_mul_reads hE.2.2.2.1 hrmx6 (MagReads.of_magAt (by fperm hm6))
    (by fperm hm6) fun vrprop m7 hrprop hm7 => ?_
  have hrpNn := magWord_val_nonneg_opt (fperm% hm7 : (MagAt (scrPtr + 48#64) vrprop ⋆ _) m7)
  have hDomLip : AtanhDomLip bx vrprop :=
    fun qr h => atanh_small_dom_and_lip hmidHalf ham hbhi hb2 hgs0 hrprop hbhiNn h (hrpNn qr h)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx7, _⟩, _⟩ := arbUnaryPre_extract (fperm% hm7)
  refine wp_call_spec hE.2.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, hwf, hrfx7, ?_⟩; dsimp only
  have hm7C := arbCtxPtrs_pack hScr2.1 hScr2.2.1 hScr2.2.2 (fperm% hm7 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m7)
  fbranch hmid0 hmidNz
  · have hbm0 : bx.mid = 0 := by
      by_cases h : bx.mid = 0; · exact h
      · simp only [ArfVal.finite.injEq, h, ↓reduceIte] at hmid0; exact absurd rfl hmid0
    exact atanh_zero_mid_wp hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1 hw hScr hwf hbm0 hDomLip
      (fperm% hm7C) hQ
  · unfold AtanhTailSlots at hm7C
    fsep_apply [toMagL (p := scrPtr + 16#64), toMagL (p := scrPtr + 32#64),
      toMagL (p := scrPtr + 96#64)] at hm7C
    fsteps_straight; refine wp_arb_copy_mid_to_fresh hE.2.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2.2.1 hwf (by fperm hm7C) fun m8 hm8 => ?_
    have hw10 : w + 40#64 ≠ w :=
      slotNeAtL (fperm% hm8 : (ArbSlot (w + 40#64) ⋆ ArbAt st w _ ⋆ _) m8)
    have hm8Mul := arbTrans_arbBinPre_self_disj_sep hw10 (fperm% hm8 :
      (ArbSlot (w + 40#64) ⋆ ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ _) m8)
    fsteps_straight; rw [show (1#64 : BitVec 64) * 40 = 40#64 from rfl]
    refine wp_call_spec hE.2.2.2.2.2.2.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st, scrCap - 328, .ball (RatBall.point bx.mid),
      .ball (RatBall.point bx.mid), _, hwf, fperm% hm8Mul,
        fun ok0 st0 vx2 m9 _ hwf0 hExt0 => ⟨?_, ?_⟩⟩
    · intro h1 hmul _ hm9; subst h1; dsimp only
      have hm9r := mnRestL hExt0 (fperm% (arbTrans_arbBinRest_self_disj_sep hw10
        (fperm% hm9 : (ArbBinRest st0 _ _ _ _ _ ⋆ _) m9)) : (ArbUnaryRest st res x _ ⋆ _) m9)
      have hvx2 : vx2.contains (CReal.ofRat (bx.mid * bx.mid)) := by
        have h' := hmul _ _ (CReal.inBall_point bx.mid) (CReal.inBall_point bx.mid) trivial
        dsimp only at h'; rwa [← CReal.ofRat_mul] at h'
      exact atanh_small_post_mul_ok_wp hE hw hprec hScr hScr2 hmidHalf ham hDomLip hwf0 hExt0 hvx2
        (fperm% hm9r) hQ
    · intro h0 hm9; subst h0; dsimp only
      have hm9r := mnRestL hExt0 (fperm% (arbTrans_arbBinRest_self_disj_sep hw10
        (fperm% hm9 : (ArbBinRest st0 _ _ _ _ _ ⋆ _) m9)) : (ArbUnaryRest st res x _ ⋆ _) m9)
      exact atanh_small_mul_fail_wp hE.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.2.2.1 hw hScr hwf0 hExt0
        (fperm% hm9r) hQ
public section
/-! ## 1. `arb_atanh_small_wp` (`38`) -/
theorem arb_atanh_small_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hArfZeroCheck : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec) (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbAtanhSmallFullSpec xs m Q X → Func.wp Γ arb_atanh_small.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 28 := hprec _ rfl; change wp Γ Q X (atanhTopExpr ctx res x prec) m
  dsimp only [atanhTopExpr, eAdd, eJnzEq0, eRestRet, eC1, eC2r]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract (fperm% hm)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => by cases h) (fperm% hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 128) (sz2 := 200) (n2 := 5#64) ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fperm% hm) ?_ ?_
  · decide
  · intro mF hmF; have hmS := (arbUnaryPre_extract (fperm% hmF)).2; fsteps_straight
    exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hmS)
  intro m2 _ _ _ h328Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 128#64
  dsimp only [atanhAllocExpr, eSext, eAdd, eIdx, eJnzNe0, eC3]
  have hScr : AtlScrOk scrPtr scrCap 328 := ⟨hcap58, hscrPos, hscrFit, h328Le⟩
  have hm2M := arbTrans_region_to_magSlots_sep 8 (by decide) (fperm% hm2 : (region mw 128 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 5 (by decide) (fperm% hm2M : (region w 200 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2A)
  have hScr2 : AtlScr2Ok scrPtr scrCap 328 := ⟨hcap2, hpos2, hfit2⟩
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, _⟩, _⟩ := arbUnaryPre_extract (fperm% hm2U)
  fsteps_straight; rw [show (2#64 : BitVec 64) * 40 = 80#64 from rfl,
    show (4#64 : BitVec 64) * 40 = 160#64 from rfl, wp_load]; dsimp only [Arg.val]
  refine ⟨poolPtr, loadVal_cell64 (fperm% hm2U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx2, fperm% hm2U, fun vam m3 ham _ hm3 => ?_⟩; dsimp only
  obtain ⟨amM, amE, hwfAm, hvalAm, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm3 : (MagAt mw vam ⋆ _) m3))
  refine wp_join0_same (amM = 0#64 ∨ amE.toInt < 0 ∨ (amE.toInt = 0 ∧ amM.toNat ≤ magLimbMin))
    ?_ ?_; rotate_left
  · intro _ hJok; fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM, hldAm0, ?_⟩
    fbranch hmNz hm0; rotate_left; · fsteps_straight; exact hJok (Or.inl hm0)
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      have hm3R := atlASlots mw w m3
        (fperm% (toMagL (fperm% hm3 : (MagAt mw _ ⋆ _) m3)))
      exact atanh_small_indet_exit hIndet hScr hScr2 hwf (by unfold AtanhCtxU; fperm hm3R) hQ
    intro _ hJbig1
    have h0sext : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := by decide
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE, hldAm1, ?_⟩
    fbranch hePos heLe0; · fsteps_straight; exact hJbig1 trivial
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amE, hldAm1, ?_⟩
    fbranch heEq0 heNe0; rotate_left
    · have hne0 : amE.toInt ≠ 0 := fun h => heNe0 (BitVec.eq_of_toInt_eq (h.trans h0sext.symm))
      fsteps_straight; exact hJok (Or.inr (Or.inl (Int.lt_iff_le_and_ne.mpr ⟨heLe0, hne0⟩)))
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨amM, hldAm0, ?_⟩
    fbranch hmGt hmLe; · fsteps_straight; exact hJbig1 trivial
    · fsteps_straight; exact hJok (Or.inr (Or.inr ⟨by rw [heEq0]; exact h0sext, hmLe⟩))
  intro _ hAmHalf
  dsimp only [Blocks.get_here, atanhMidExpr, eMagGe1, eSext, eAdd, eIdx, eJnzNe0, eC3]
  obtain ⟨qam, hqamVal, hqamLe⟩ := magWord_le_half_of_check hwfAm hAmHalf
  have hvamEq : vam = some qam := hvalAm.symm.trans hqamVal; subst hvamEq
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx3⟩, _⟩ := arbUnaryPre_extract (fperm% hm3)
  fsteps_straight; rw [show (1#64 : BitVec 64) * 16 = 16#64 from rfl]
  refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by fperm hm3)) hrmx3
    (by fperm hm3) fun vbhi m4 hbhi hm4 => ?_
  have hbhiNn := magWord_val_nonneg_opt (fperm% hm4 : (MagAt (mw + 16#64) vbhi ⋆ _) m4)
  fsteps_straight; rw [show (2#64 : BitVec 64) * 16 = 32#64 from rfl,
    show (1#64 : BitVec 64) * 16 = 16#64 from rfl]
  refine wp_mag_mul_reads hMagMul (MagReads.of_magAt (by fperm hm4))
    (MagReads.of_magAt (by fperm hm4)) (by fperm hm4) fun vb2 m5 hb2 hm5 => ?_
  obtain ⟨b1m, b1e, _, _, hldb10, hldb11⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm5 : (MagAt (mw + 16#64) vbhi ⋆ _) m5))
  obtain ⟨b2m, b2e, _, _, hldb20, hldb21⟩ := MagReads.load_pair
    (MagReads.of_magAt (fperm% hm5 : (MagAt (mw + 32#64) vb2 ⋆ _) m5))
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    fsep_apply [toMagL (p := mw), toMagL (p := mw + 16#64),
      toMagL (p := mw + 32#64)] at hm5
    have hm5R := atlASlots mw w m5 (fperm% hm5)
    exact atanh_small_indet_exit hIndet hScr hScr2 hwf (by unfold AtanhCtxU; fperm hm5R) hQ
  intro _ hJbig2
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJchk2; fsteps_straight; rw [show (1#64 : BitVec 64) * 16 = 16#64 from rfl, wp_load]
    dsimp only [Arg.val]; refine ⟨b1m, hldb10, ?_⟩
    fbranch hb1Nz hb1Z; rotate_left; · fsteps_straight; exact hJchk2 trivial
    fsteps_straight; rw [show (1#64 : BitVec 64) * 16 = 16#64 from rfl, wp_load]
    dsimp only [Arg.val]; refine ⟨b1e, hldb11, ?_⟩
    fbranch hb1Hi hb1Lo; · fsteps_straight; exact hJbig2 trivial
    fsteps_straight; exact hJchk2 trivial
  intro _ _; dsimp only [Blocks.get_here]
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJok2; fsteps_straight; rw [show (2#64 : BitVec 64) * 16 = 32#64 from rfl, wp_load]
    dsimp only [Arg.val]; refine ⟨b2m, hldb20, ?_⟩
    fbranch hb2Nz hb2Z; rotate_left; · fsteps_straight; exact hJok2 trivial
    fsteps_straight; rw [show (2#64 : BitVec 64) * 16 = 32#64 from rfl, wp_load]
    dsimp only [Arg.val]; refine ⟨b2e, hldb21, ?_⟩
    fbranch hb2Hi hb2Lo; · fsteps_straight; exact hJbig2 trivial
    fsteps_straight; exact hJok2 trivial
  intro _ _; dsimp only [Blocks.get_here]
  exact atanh_after_geom_wp ⟨hIndet, hGetMag, hMagAdd, hMagMul, hMagGeom, hArfZeroCheck,
    hArfZero, hMagSet, hArfSet, hMagZero, hMul, hSet, hMagUiLo, hMagDiv, hDivSi, hAdd, hSetRnd⟩
    rfl hprec hScr hScr2 hwf (Rat.le_trans ham hqamLe) ham hbhi hb2 hbhiNn
    (by unfold AtanhCtxU AtanhTailSlots; fperm hm5) hQ
/-! ## 2. `arb_const_log2_wp` (`39`) -/
private def log2MachinTermExpr {V : Ty → Type} {L : List Ty → Type} (ctx w dst wp_ : V i64)
    (d : Nat) (okPrev : V i64) (J : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun r => .jump J (Arg.var r.1, ())) .nil) fun Js =>
  eSext d fun dd => eC5r "arb_div_si" ctx w w dd wp_ fun r1 =>
  eJnzEq0 r1 (.jump Js.1 (Arg.imm 0, ())) (eC4r "arb_atanh_small" ctx dst w wp_ fun r2 =>
    eJnzEq0 r2 (.jump Js.1 (Arg.imm 0, ())) (.jump Js.1 (Arg.var okPrev, ())))
private def log2Stage4Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res t1 t2 t3 prec wp_ s0 c0 ok3 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun r => eRestRet ctx s0 c0 (Arg.var r.1)) .nil) fun
    Jf =>
  eJnzNe0 ok3 (eSext 3 fun s3 => eC3 "arb_mul_2exp_si" t3 t3 s3 <|
    .group (sig := [[i64]]) (fun _ => .cons (fun r => .jump Jf.1 (Arg.var r.1, ())) .nil) fun Jfp =>
    eC5r "arb_sub" ctx t1 t1 t2 wp_ fun r1 => eJnzEq0 r1 (.jump Jfp.1 (Arg.imm 0, ()))
      (eC5r "arb_add" ctx res t1 t3 prec fun r2 =>
       eJnzEq0 r2 (.jump Jfp.1 (Arg.imm 0, ())) (.jump Jfp.1 (Arg.var ok3, ()))))
    (.jump Jf.1 (Arg.var ok3, ()))
private def log2Stage3Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res w t1 t2 t3 prec wp_ s0 c0 ok2 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ =>
    .cons (fun r => log2Stage4Expr ctx res t1 t2 t3 prec wp_ s0 c0 r.1) .nil) fun J3 =>
  eJnzNe0 ok2 (eSext 1 fun s1 => eC3 "arb_mul_2exp_si" t2 t2 s1 <| eC1 "arb_one" w <|
    log2MachinTermExpr ctx w t3 wp_ 8749 ok2 J3.1) (.jump J3.1 (Arg.var ok2, ()))
private def log2Stage2Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res w t1 t2 t3 prec wp_ s0 c0 ok1 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ =>
    .cons (fun r => log2Stage3Expr ctx res w t1 t2 t3 prec wp_ s0 c0 r.1) .nil) fun J2 =>
  eJnzNe0 ok1 (eC1 "arb_one" w <| log2MachinTermExpr ctx w t2 wp_ 4801 ok1 J2.1)
    (.jump J2.1 (Arg.var ok1, ()))
private def log2TopExpr {V : Ty → Type} {L : List Ty → Type} (ctx res prec : V i64) :
    Expr V L [i64] :=
  eAdd ctx 8 fun a8 => .load i64 (Arg.var a8) fun s0 =>
  eAdd ctx 16 fun a16 => .load i64 (Arg.var a16) fun c0 =>
  .let_ { code := .mul i64, args := (Arg.imm 4, Arg.imm 40, ()) } fun sz =>
  eC2r "arb_ctx_alloc" ctx sz.1 fun w => eJnzEq0 w (.ret (Arg.imm 0, ()))
    (eIdx w 1 40 fun t1 => eIdx w 2 40 fun t2 => eIdx w 3 40 fun t3 => eAdd prec 24 fun wp_ =>
     eC1 "arb_one" w <| .group (sig := [[i64]]) (fun _ =>
       .cons (fun r => log2Stage2Expr ctx res w t1 t2 t3 prec wp_ s0 c0 r.1) .nil) fun J1 =>
     eSext 26 fun d26 => eC5r "arb_div_si" ctx w w d26 wp_ fun r1 =>
     eJnzEq0 r1 (.jump J1.1 (Arg.imm 0, ())) (eC4r "arb_atanh_small" ctx t1 w wp_ fun r2 =>
       eJnzEq0 r2 (.jump J1.1 (Arg.imm 0, ())) (eSext 18 fun m18 =>
         eC5r "arb_mul_si" ctx t1 t1 m18 wp_ fun r3 =>
         eJnzEq0 r3 (.jump J1.1 (Arg.imm 0, ())) (.jump J1.1 (Arg.imm 1, ())))))
private def Log2Env (Γ : Env) : Prop :=
  Γ.Has "arb_one" arbOneSpec ∧ Γ.Has "arb_div_si" arbDivSiFullSpec ∧
  Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec ∧ Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec ∧
  Γ.Has "arb_sub" arbSubFullSpec ∧ Γ.Has "arb_add" arbAddFullSpec
private theorem atlL2Slots (w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ P) m') : (region w 160 ⋆ P) m' :=
  arbTrans_arbSlots_to_region_sep 4 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; fperm hm' :
      (arbTrans_arbSlots w 4 ⋆ _) m')
private def Log2Post (Q : Post [i64]) (ctx poolPtr scrPtr res : BitVec 64)
    (st : PoolState) (scrCap : Nat) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 → vres.contains cLog2 →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆ R) m' → Q (0#64, ()) m')
private theorem log2_machin_term_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr dst wp_ : BitVec 64} {d scrCap : Nat}
    {Rest : PoolState → Mem 64 → Prop} {m : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hwf : st.Wf) (hdI : (BitVec.signExtend 64 (BitVec.ofNat 32 d)).toInt = (d : Int))
    (hdLo : 1 < (d : Int)) (hwpLe : wp_.toNat ≤ 2 ^ 28)
    (hRestMono : ∀ {st1 st2 m'}, st1.Extends st2 → Rest st1 m' → Rest st2 m')
    (hm : (ArbCtxPtrs ctx poolPtr st (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆ ArbSlot dst ⋆ Rest st) m) {J : Cont [i64]}
    (hOk : ∀ (st2 : PoolState) (vt : ArbVal) (m2 : Mem 64), st2.Wf → st.Extends st2 →
      vt.contains (cAtanh (CReal.ofRat (1 / (d : Rat)))) →
      (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆
        ArbSlot scrPtr ⋆ ArbAt st2 dst vt ⋆ Rest st2) m2 → J (1#64, ()) m2)
    (hFail : ∀ (st2 : PoolState) (m2 : Mem 64), st2.Wf → st.Extends st2 →
      (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆
        ArbSlot scrPtr ⋆ ArbSlot dst ⋆ Rest st2) m2 → J (0#64, ()) m2) :
    wp Γ Q X (log2MachinTermExpr ctx scrPtr dst wp_ d 1#64 J) m := by
  dsimp only [log2MachinTermExpr, eSext, eJnzEq0, eC4r, eC5r]
  refine wp_join_group (fun xs ml => J xs ml)
    (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h) fun _ hJp => ?_
  have hmU0 := arbUnaryPre_of_eq (fperm% hm : (ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆ _) m)
  fsteps_straight; refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 160#64, st, scrCap - 160, .ball (RatBall.point 1), _, hwf,
    fperm% hmU0, fun ok0 st0 va m1 _ hwf0 hExt0 => ⟨?_, ?_⟩⟩
  · intro h1 hdiv hm1; subst h1; dsimp only; fguard
    have h := restEqL (fperm% hm1 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m1)
    have hm1m := sep_mono (P' := Rest st0) (fun _ => hRestMono hExt0) (fperm% h : (Rest st ⋆ _) m1)
    have hne : dst ≠ scrPtr :=
      slotNeAtL (fperm% hm1m : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m1)
    have hmU1 := arbUnaryPre_of_disj hne (fperm% hm1m : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m1)
    refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st0, scrCap - 160, va, _, hwf0,
      (fun _ h => by cases h; exact hwpLe), fperm% hmU1, fun ok1 st1 vt m2 _ hwf1 hExt1 => ⟨?_, ?_⟩⟩
    · intro h1 hatanh _ hm2; subst h1; dsimp only; fguard
      have h := restDisjL hne (fperm% hm2 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m2)
      have h := sep_mono (P' := Rest st1) (fun _ => hRestMono hExt1) (fperm% h : (Rest st0 ⋆ _) m2)
      have h := toArbL (fperm% h : (ArbAt st1 scrPtr va ⋆ _) m2)
      have hdPosI : (0 : Int) < (d : Int) := Int.lt_trans (by decide) hdLo
      have h1d : va.contains (CReal.ofRat (1 / (d : Rat))) := by
        have h' := hdiv (CReal.ofRat 1) (CReal.inBall_point 1) (hdI ▸ Int.ne_of_gt hdPosI)
        rwa [hdI, Rat.intCast_natCast, ← CReal.ofRat_div] at h'
      have hdPos : (0 : Rat) < (d : Rat) := Rat.intCast_natCast d ▸ Rat.intCast_pos.mpr hdPosI
      have hdGt1 : (1 : Rat) < (d : Rat) := by
        have hsub : (0 : Rat) < (((d : Int) - 1 : Int) : Rat) :=
          Rat.intCast_pos.mpr (Int.sub_pos.mpr hdLo)
        rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_one] at hsub; exact ratLtSub hsub
      have hdom : -(1 : CReal) < CReal.ofRat (1 / (d : Rat)) ∧
          CReal.ofRat (1 / (d : Rat)) < 1 :=
        ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
            exact (CReal.ofRat_lt_iff _ _).mpr (ratLtLe (by decide : (-1 : Rat) < 0)
              (Rat.le_of_lt (ratDivPos hdPos))),
          by rw [← CReal.ofRat_one]; exact (CReal.ofRat_lt_iff _ _).mpr (ratDivLt1 hdGt1)⟩
      fsteps_straight; exact hJp (1#64, ()) m2 (hOk st1 vt m2 hwf1
        (PoolState.Extends.trans hExt0 hExt1) (hatanh _ h1d hdom) (fperm% h))
    · intro h0 hm2; subst h0; dsimp only; fguard
      have h := restDisjL hne (fperm% hm2 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m2)
      have h := sep_mono (P' := Rest st1) (fun _ => hRestMono hExt1) (fperm% h : (Rest st0 ⋆ _) m2)
      have h := toArbL (fperm% h : (ArbAt st1 scrPtr va ⋆ _) m2)
      fsteps_straight; exact hJp (0#64, ()) m2
        (hFail st1 m2 hwf1 (PoolState.Extends.trans hExt0 hExt1) (fperm% h))
  · intro h0 hm1; subst h0; dsimp only; fguard
    have h := restEqL (fperm% hm1 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m1)
    have h := sep_mono (P' := Rest st0) (fun _ => hRestMono hExt0) (fperm% h : (Rest st ⋆ _) m1)
    fsteps_straight; exact hJp (0#64, ()) m1 (hFail st0 m1 hwf0 hExt0 (fperm% h))
private theorem log2_stage4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st3 : PoolState} {ctx poolPtr scrPtr res prec ok3 : BitVec 64} {scrCap : Nat}
    {vt1 vt2s vt3 : ArbVal} {R : Mem 64 → Prop} {mC : Mem 64}
    (hE : Log2Env Γ) (hScr : AtlScrOk scrPtr scrCap 160)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hok301 : ok3 = 0#64 ∨ ok3 = 1#64)
    (h123In : ok3 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))) ∧
      vt2s.contains (CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801))) ∧
      vt3.contains (cAtanh (CReal.ofRat (1 / 8749))))
    (hmC : ((if ok3 = 1#64 then ArbSlot scrPtr ⋆ ArbAt st3 (scrPtr + 40#64) vt1 ⋆
        ArbAt st3 (scrPtr + 80#64) vt2s ⋆ ArbAt st3 (scrPtr + 120#64) vt3
      else region scrPtr 160) ⋆
      ArbCtxPtrs ctx poolPtr st3 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mC)
    (hQ : Log2Post Q ctx poolPtr scrPtr res st scrCap R) :
    wp Γ Q X (log2Stage4Expr ctx res (scrPtr + 40#64) (scrPtr + 80#64) (scrPtr + 120#64)
      prec (prec + 24#64) scrPtr (BitVec.ofNat 64 scrCap) ok3) mC := by
  dsimp only [log2Stage4Expr, eSext, eAdd, eJnzEq0, eJnzNe0, eRestRet, eC3, eC5r]
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st3.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧ (okF = 1#64 → vres.contains cLog2) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ region scrPtr 160 ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hl2, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_after_sub (sz := 160)
        hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ region scrPtr 160 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt13 hExtF
      refine wp_store2 hok1 hok2 ?_; fsteps_straight; rcases hokF01 with rfl | rfl
      · simp only [atl_ne01, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (fperm% hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hl2 rfl) (fperm% hctxF)) ?_
  intro Jf hJf; fbranch hok3Nz hok30; rotate_left
  · change ok3 = 0#64 at hok30; subst hok30; simp only [atl_ne01, ↓reduceIte] at hmC
    fsteps_straight; exact hJf 0#64 mC ⟨st3, .indet, hwf3, PoolState.Extends.refl st3, Or.inl rfl,
      fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; fperm hmC⟩
  have h3 := hok301.resolve_left hok3Nz; subst h3; simp only [↓reduceIte] at hmC
  have hmU3 := arbUnaryPre_of_eq (fperm% hmC : (ArbAt st3 (scrPtr + 120#64) vt3 ⋆ _) mC)
  fsteps_straight; refine wp_call_spec hE.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vt3, _, hwf3, hmU3, fun vt3s mD1 hsc3 _ _ hmD1 => ?_⟩
  dsimp only; have hmD1u := restEqL (fperm% hmD1 :
    (ArbUnaryRest st3 (scrPtr + 120#64) (scrPtr + 120#64) vt3 ⋆ _) mD1)
  have hvt3sIn : vt3s.contains (CReal.ofRat 8 * cAtanh (CReal.ofRat (1 / 8749))) := by
    have h := hsc3 _ (h123In rfl).2.2
    have hd : dyadicVal 1 (3#64 : BitVec 64).toInt = 8 := by
      rw [show (3#64 : BitVec 64).toInt = 3 from rfl]; unfold dyadicVal
      simp only [show (0 : Int) ≤ 3 by decide, ↓reduceIte, Int.toNat, Rat.intCast_one,
        Rat.one_mul, Rat.pow_succ, Rat.pow_zero]
      rw [show (8 : Rat) = ((2 * 2 * 2 : Nat) : Rat) from rfl, Rat.natCast_mul, Rat.natCast_mul];
        rfl
    rw [hd, CReal.mul_comm] at h; exact h
  refine wp_join_group (fun xs ml => Jf xs ml)
    (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h) fun _ hJfp => ?_
  have h12 : scrPtr + 40#64 ≠ scrPtr + 80#64 := atNeAtL
    (fperm% hmD1u : (ArbAt st3 (scrPtr + 40#64) vt1 ⋆ ArbAt st3 (scrPtr + 80#64) vt2s ⋆ _) mD1)
  have hmSub := atl_binPre_left h12
    (fperm% hmD1u : (ArbAt st3 (scrPtr + 40#64) vt1 ⋆ ArbAt st3 (scrPtr + 80#64) vt2s ⋆ _) mD1)
  refine wp_call_spec hE.2.2.2.2.1 ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 160#64, st3, scrCap - 160, vt1, vt2s, _, hwf3,
    fperm% hmSub, fun ok4 st4 vt12 mD2 _ hwf4 hExt4 => ⟨?_, ?_⟩⟩
  · intro h1 hsub _ hmD2; subst h1; dsimp only; fguard
    have h := binLeftL h12 (fperm% hmD2 :
      (ArbBinRest st4 (scrPtr + 40#64) (scrPtr + 40#64) (scrPtr + 80#64) vt1 vt2s ⋆ _) mD2)
    have hmD2t := mnArbL hExt4 (fperm% h : (ArbAt st3 (scrPtr + 120#64) _ ⋆ _) mD2)
    have hr1 : res ≠ scrPtr + 40#64 :=
      slotNeAtL (fperm% hmD2t : (ArbSlot res ⋆ ArbAt st4 (scrPtr + 40#64) vt12 ⋆ _) mD2)
    have hr3 : res ≠ scrPtr + 120#64 :=
      slotNeAtL (fperm% hmD2t : (ArbSlot res ⋆ ArbAt st4 (scrPtr + 120#64) vt3s ⋆ _) mD2)
    have h13 : scrPtr + 40#64 ≠ scrPtr + 120#64 := atNeAtL
      (fperm% hmD2t : (ArbAt st4 (scrPtr + 40#64) _ ⋆ ArbAt st4 (scrPtr + 120#64) _ ⋆ _) mD2)
    have hmAdd := atl_binPre_disj hr1 hr3 h13
      (fperm% hmD2t : (ArbSlot res ⋆ ArbAt st4 (scrPtr + 40#64) _ ⋆
        ArbAt st4 (scrPtr + 120#64) _ ⋆ _) mD2)
    refine wp_call_spec hE.2.2.2.2.2 ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st4, scrCap - 160, vt12, vt3s, _, hwf4,
      fperm% hmAdd, fun okF stF vres mF _ hwfF hExtF => ⟨?_, ?_⟩⟩
    · intro h1 hadd _ hmF; subst h1; dsimp only; fguard
      have h := binDisjL hr1 hr3 h13 (fperm% hmF :
        (ArbBinRest stF res (scrPtr + 40#64) (scrPtr + 120#64) vt12 vt3s ⋆ _) mF)
      fsep_apply [toArbL (p := scrPtr + 40#64), toArbL (p := scrPtr + 80#64),
        toArbL (p := scrPtr + 120#64)] at h
      fsteps_straight; refine hJfp (1#64, ()) mF (hJf 1#64 mF ⟨stF, vres, hwfF,
        PoolState.Extends.trans hExt4 hExtF, Or.inr rfl, fun _ => ?_, by
          simp only [↓reduceIte]; have hc := atlL2Slots scrPtr mF (fperm% h); fperm hc⟩)
      rw [cLog2_atanh_machin]
      exact hadd _ _ (hsub _ _ (h123In rfl).1 (h123In rfl).2.1 trivial) hvt3sIn trivial
    · intro h0 hmF; subst h0; dsimp only; fguard
      have h := binDisjL hr1 hr3 h13 (fperm% hmF :
        (ArbBinRest stF res (scrPtr + 40#64) (scrPtr + 120#64) vt12 vt3s ⋆ _) mF)
      fsep_apply [toArbL (p := scrPtr + 40#64), toArbL (p := scrPtr + 80#64),
        toArbL (p := scrPtr + 120#64)] at h
      fsteps_straight; exact hJfp (0#64, ()) mF (hJf 0#64 mF ⟨stF, .indet, hwfF,
        PoolState.Extends.trans hExt4 hExtF, Or.inl rfl, fun h => absurd h atl_ne01, by
          simp only [atl_ne01, ↓reduceIte]
          have hc := atlL2Slots scrPtr mF (fperm% h); fperm hc⟩)
  · intro h0 hmD2; subst h0; dsimp only; fguard
    have h := binLeftL h12 (fperm% hmD2 :
      (ArbBinRest st4 (scrPtr + 40#64) (scrPtr + 40#64) (scrPtr + 80#64) vt1 vt2s ⋆ _) mD2)
    fsep_apply [toArbL (p := scrPtr + 80#64), toArbL (p := scrPtr + 120#64)] at h
    fsteps_straight; exact hJfp (0#64, ()) mD2 (hJf 0#64 mD2 ⟨st4, .indet, hwf4, hExt4, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]
        have hc := atlL2Slots scrPtr mD2 (fperm% h); fperm hc⟩)
private theorem log2_stage23_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st1 : PoolState} {ctx poolPtr scrPtr res prec ok1 : BitVec 64} {scrCap : Nat}
    {vt1 : ArbVal} {R : Mem 64 → Prop} {mA : Mem 64}
    (hE : Log2Env Γ) (hwpLe : (prec + 24#64).toNat ≤ 2 ^ 28) (hScr : AtlScrOk scrPtr scrCap 160)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (hok101 : ok1 = 0#64 ∨ ok1 = 1#64)
    (hvt1In : ok1 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))))
    (hmA : ((if ok1 = 1#64 then ArbSlot scrPtr ⋆ ArbAt st1 (scrPtr + 40#64) vt1 ⋆
        ArbSlot (scrPtr + 80#64) ⋆ ArbSlot (scrPtr + 120#64)
      else region scrPtr 160) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mA)
    (hQ : Log2Post Q ctx poolPtr scrPtr res st scrCap R) :
    wp Γ Q X (log2Stage2Expr ctx res scrPtr (scrPtr + 40#64) (scrPtr + 80#64) (scrPtr + 120#64)
      prec (prec + 24#64) scrPtr (BitVec.ofNat 64 scrCap) ok1) mA := by
  dsimp only [log2Stage2Expr, eJnzNe0, eC1]
  refine wp_join_vars1 (fun ok2 mB => ∃ (st2 : PoolState) (vt2 : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))) ∧
        vt2.contains (cAtanh (CReal.ofRat (1 / 4801)))) ∧
      ((if ok2 = 1#64 then ArbSlot scrPtr ⋆ ArbAt st2 (scrPtr + 40#64) vt1 ⋆
          ArbAt st2 (scrPtr + 80#64) vt2 ⋆ ArbSlot (scrPtr + 120#64)
        else region scrPtr 160) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mB)
    ?_ ?_; rotate_left
  · intro _ hJ2; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10; simp only [atl_ne01, ↓reduceIte] at hmA
      fsteps_straight; exact hJ2 0#64 mA ⟨st1, .indet, hwf1, .refl st1, Or.inl rfl,
        fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    refine wp_call_spec hE.1 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, fperm% hmA, fun mB1 hmB1 => ?_⟩; dsimp only
    exact log2_machin_term_wp (dst := scrPtr + 80#64) (d := 4801)
      (Rest := fun st' => ArbAt st' (scrPtr + 40#64) vt1 ⋆ ArbSlot (scrPtr + 120#64) ⋆
        ArbSlot res ⋆ R) hE.2.1 hE.2.2.1 hwf1 (by decide) (by decide) hwpLe
      (fun hExt h => by
        have h' := mnArbL hExt (fperm% h : (ArbAt _ (scrPtr + 40#64) _ ⋆ _) _); fperm h')
      (fperm% hmB1)
      (fun st2 vt2 mB3 hwf2 hExt12 hvt2 hmB3 => hJ2 1#64 mB3 ⟨st2, vt2, hwf2, hExt12, Or.inr rfl,
        fun _ => ⟨hvt1In rfl, hvt2⟩, by simp only [↓reduceIte]; fperm hmB3⟩)
      (fun st2 mB3 hwf2 hExt12 hmB3 => by
        have h := toArbL (fperm% hmB3 : (ArbAt st2 (scrPtr + 40#64) vt1 ⋆ _) mB3)
        exact hJ2 0#64 mB3 ⟨st2, .indet, hwf2, hExt12, Or.inl rfl, fun h => absurd h atl_ne01, by
          simp only [atl_ne01, ↓reduceIte]; have hc := atlL2Slots scrPtr mB3 (fperm% h); fperm hc⟩)
  intro _ ok2 mB ⟨st2, vt2, hwf2, hExt2, hok201, hvt12In, hmB⟩
  dsimp only [Blocks.get_here, log2Stage3Expr, eSext, eJnzNe0, eC1, eC3]
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  refine wp_join_vars1 (fun ok3 mC => ∃ (st3 : PoolState) (vt2s vt3 : ArbVal),
      st3.Wf ∧ st2.Extends st3 ∧ (ok3 = 0#64 ∨ ok3 = 1#64) ∧
      (ok3 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26))) ∧
        vt2s.contains (CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801))) ∧
        vt3.contains (cAtanh (CReal.ofRat (1 / 8749)))) ∧
      ((if ok3 = 1#64 then ArbSlot scrPtr ⋆ ArbAt st3 (scrPtr + 40#64) vt1 ⋆
          ArbAt st3 (scrPtr + 80#64) vt2s ⋆ ArbAt st3 (scrPtr + 120#64) vt3
        else region scrPtr 160) ⋆
        ArbCtxPtrs ctx poolPtr st3 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mC)
    ?_ ?_; rotate_left
  · intro _ hJ3; fbranch hok2Nz hok20; rotate_left
    · change ok2 = 0#64 at hok20; subst hok20; simp only [atl_ne01, ↓reduceIte] at hmB
      fsteps_straight; exact hJ3 0#64 mB ⟨st2, .indet, .indet, hwf2, PoolState.Extends.refl st2,
        Or.inl rfl, fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; exact hmB⟩
    have h2 := hok201.resolve_left hok2Nz; subst h2; simp only [↓reduceIte] at hmB
    have hmU2 := arbUnaryPre_of_eq (fperm% hmB : (ArbAt st2 (scrPtr + 80#64) vt2 ⋆ _) mB)
    fsteps_straight; refine wp_call_spec hE.2.2.2.1 ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, vt2, _, hwf2, hmU2, fun vt2s mC1 hsc2 _ _ hmC1 => ?_⟩
    dsimp only; have hmC1u := restEqL (fperm% hmC1 :
      (ArbUnaryRest st2 (scrPtr + 80#64) (scrPtr + 80#64) vt2 ⋆ _) mC1)
    have hvt2sIn : vt2s.contains (CReal.ofRat 2 * cAtanh (CReal.ofRat (1 / 4801))) := by
      have h := hsc2 _ (hvt12In rfl).2
      have hd : dyadicVal 1 (1#64 : BitVec 64).toInt = 2 := by
        rw [show (1#64 : BitVec 64).toInt = 1 from rfl]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm] at h; exact h
    refine wp_call_spec hE.1 ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, _, hwf2, fperm% hmC1u, fun mC2 hmC2 => ?_⟩; dsimp only
    exact log2_machin_term_wp (dst := scrPtr + 120#64) (d := 8749)
      (Rest := fun st' => ArbAt st' (scrPtr + 40#64) vt1 ⋆ ArbAt st' (scrPtr + 80#64) vt2s ⋆
        ArbSlot res ⋆ R) hE.2.1 hE.2.2.1 hwf2 (by decide) (by decide) hwpLe
      (fun hExt h => by
        fsep_apply [mnArbL hExt (p := scrPtr + 40#64),
          mnArbL hExt (p := scrPtr + 80#64)] at h; fperm h) (fperm% hmC2)
      (fun st3 vt3 mC4 hwf3 hExt23 hvt3 hmC4 => hJ3 1#64 mC4 ⟨st3, vt2s, vt3, hwf3, hExt23,
        Or.inr rfl, fun _ => ⟨(hvt12In rfl).1, hvt2sIn, hvt3⟩, by
          simp only [↓reduceIte]; fperm hmC4⟩)
      (fun st3 mC4 hwf3 hExt23 hmC4 => by
        fsep_apply [toArbL (p := scrPtr + 40#64), toArbL (p := scrPtr + 80#64)] at hmC4
        exact hJ3 0#64 mC4 ⟨st3, .indet, .indet, hwf3, hExt23, Or.inl rfl,
          fun h => absurd h atl_ne01, by
            simp only [atl_ne01, ↓reduceIte]; have hc := atlL2Slots scrPtr mC4 (fperm% hmC4)
            fperm hc⟩)
  intro _ ok3 mC ⟨st3, vt2s, vt3, hwf3, hExt3, hok301, h123In, hmC⟩; dsimp only [Blocks.get_here]
  exact log2_stage4_wp hE hScr hwf3 (PoolState.Extends.trans hExt12 hExt3) hok301 h123In hmC hQ
theorem arb_const_log2_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec) :
    ∀ xs m Q X, arbConstLog2FullSpec xs m Q X → Func.wp Γ arb_const_log2.body xs m Q X := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, R, hwf, hprec, hm, hQ⟩
  change wp Γ Q X (log2TopExpr ctx res prec) m
  dsimp only [log2TopExpr, eSext, eAdd, eIdx, eJnzEq0, eC1, eC2r, eC4r, eC5r]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  refine wp_ctx_loads (fperm% hmU) ?_
  refine arbTrans_ctx_alloc_one_wp hAlloc (sz := 160) (by decide) (by decide)
    (by decide) (by decide) (fperm% hm)
    (fun mF hmF => by
      fguard; fsteps_straight
      exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hmF))
    fun m1 _ _ _ h160Le _ hm1 => ?_
  fguard; let w := scrPtr
  have hm1A := arbTrans_region_to_arbSlots_sep 4 (by decide) (fperm% hm1 : (region w 160 ⋆ _) m1)
  simp only [arbTrans_arbSlots, BitVec.add_assoc] at hm1A
  have hwpLe : (prec + 24#64).toNat ≤ 2 ^ 28 := atl_add24_le28 hprec
  fsteps_straight; rw [show (1#64 : BitVec 64) * 40 = 40#64 from rfl,
    show (2#64 : BitVec 64) * 40 = 80#64 from rfl, show (3#64 : BitVec 64) * 40 = 120#64 from rfl]
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, fperm% hm1A, fun m2 hm2 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 mA => ∃ (st1 : PoolState) (vt1 : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vt1.contains (CReal.ofRat 18 * cAtanh (CReal.ofRat (1 / 26)))) ∧
      ((if ok1 = 1#64 then ArbSlot w ⋆ ArbAt st1 (w + 40#64) vt1 ⋆
          ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
        else region w 160) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mA)
    ?_ ?_; rotate_left
  · intro _ hJ1
    have hFail1 : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
        (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 160#64) (scrCap - 160) ⋆ ArbSlot res ⋆ R) mF → _ :=
      fun stF mF hwfF hExtF hmF =>
        hJ1 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl, fun h => absurd h atl_ne01, by
          simp only [atl_ne01, ↓reduceIte]; have hc := atlL2Slots w mF (fperm% hmF); fperm hc⟩
    have hm2U := arbUnaryPre_of_eq (fperm% hm2 : (ArbAt st w _ ⋆ _) m2)
    fsteps_straight; refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 160#64, st, scrCap - 160, .ball (RatBall.point 1), _, hwf,
      fperm% hm2U, fun ok0 st0 va m3 _ hwf0 hExt0 => ⟨?_, ?_⟩⟩
    · intro h1 hdiv hm3; subst h1; dsimp only; fguard
      have hm3u := restEqL (fperm% hm3 : (ArbUnaryRest st0 w w _ ⋆ _) m3)
      have hw10 : w + 40#64 ≠ w :=
        slotNeAtL (fperm% hm3u : (ArbSlot (w + 40#64) ⋆ ArbAt st0 w va ⋆ _) m3)
      have hm3U := arbUnaryPre_of_disj hw10
        (fperm% hm3u : (ArbSlot (w + 40#64) ⋆ ArbAt st0 w va ⋆ _) m3)
      refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 160#64, st0, scrCap - 160, va, _, hwf0,
        (fun _ h => by cases h; exact hwpLe), fperm% hm3U, fun ok1a st1a vt1a m4 _ hwf1a hExt1a =>
          ⟨?_, ?_⟩⟩
      · intro h1 hat _ hm4; subst h1; dsimp only; fguard
        have h := restDisjL hw10 (fperm% hm4 : (ArbUnaryRest st1a (w + 40#64) w va ⋆ _) m4)
        have hm4s := toArbL (fperm% h : (ArbAt st1a w _ ⋆ _) m4)
        have hm4U := arbUnaryPre_of_eq (fperm% hm4s : (ArbAt st1a (w + 40#64) vt1a ⋆ _) m4)
        fsteps_straight; refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 160#64, st1a, scrCap - 160, vt1a, _, hwf1a,
          fperm% hm4U, fun ok1 st1 vt1 m5 _ hwf1 hExt1 => ⟨?_, ?_⟩⟩
        · intro h1 hmul hm5; subst h1; dsimp only; fguard
          have hm5u := restEqL (fperm% hm5 :
            (ArbUnaryRest st1 (w + 40#64) (w + 40#64) vt1a ⋆ _) m5)
          have h126 : va.contains (CReal.ofRat (1 / 26)) := by
            have h := hdiv (CReal.ofRat 1) (CReal.inBall_point 1) (by decide)
            rwa [← CReal.ofRat_div, show (26#64 : BitVec 64).toInt = 26 from rfl] at h
          have hdom : -(1 : CReal) < CReal.ofRat (1 / 26) ∧ CReal.ofRat (1 / 26) < 1 :=
            ⟨by rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
                exact (CReal.ofRat_lt_iff _ _).mpr (ratLtLe (by decide : (-1 : Rat) < 0)
                  (Rat.le_of_lt (ratDivPos (by decide : (0 : Rat) < 26)))),
              by rw [← CReal.ofRat_one]
                 exact (CReal.ofRat_lt_iff _ _).mpr (ratDivLt1 (by decide : (1 : Rat) < 26))⟩
          have h18 := hmul _ (hat _ h126 hdom)
          rw [show (18#64 : BitVec 64).toInt = 18 from rfl, CReal.mul_comm] at h18
          fsteps_straight; exact hJ1 1#64 m5 ⟨st1, vt1, hwf1,
            PoolState.Extends.trans hExt0 (PoolState.Extends.trans hExt1a hExt1), Or.inr rfl,
            fun _ => h18, by simp only [↓reduceIte]; fperm hm5u⟩
        · intro h0 hm5; subst h0; dsimp only; fguard
          have h := restEqL (fperm% hm5 : (ArbUnaryRest st1 (w + 40#64) (w + 40#64) vt1a ⋆ _) m5)
          fsteps_straight; exact hFail1 st1 m5 hwf1
            (PoolState.Extends.trans hExt0 (PoolState.Extends.trans hExt1a hExt1)) (fperm% h)
      · intro h0 hm4; subst h0; dsimp only; fguard
        have h := toArbL (fperm% (restDisjL hw10 (fperm% hm4 :
          (ArbUnaryRest st1a (w + 40#64) w va ⋆ _) m4)) : (ArbAt st1a w _ ⋆ _) m4)
        fsteps_straight; exact hFail1 st1a m4 hwf1a (.trans hExt0 hExt1a) (fperm% h)
    · intro h0 hm3; subst h0; dsimp only; fguard
      fsteps_straight; exact hFail1 st0 m3 hwf0 hExt0
        (fperm% (restEqL (fperm% hm3 : (ArbUnaryRest st0 w w _ ⋆ _) m3)))
  intro _ ok1 mA ⟨st1, vt1, hwf1, hExt1, hok101, hvt1In, hmA⟩; dsimp only [Blocks.get_here]
  exact log2_stage23_wp ⟨hOne, hDivSi, hAtanhSmall, hMul2, hSub, hAdd⟩ hwpLe
    ⟨hcap58, hscrPos, hscrFit, h160Le⟩ hwf1 hExt1 hok101 hvt1In hmA hQ
/-! ## 3. `arb_log_wp` (`42`) -/
private theorem log_rprop_lip {bx : RatBall} {vmlo vrho vrprop : Option Rat} (hmidPos : 0 < bx.mid)
    (hspec : (bx.rad = 0 ∧ vrprop = some 0) ∨
      (bx.rad ≠ 0 ∧ magLe vmlo (some bx.mid.abs) ∧ (∀ q, vmlo = some q → 0 ≤ q) ∧
        magLe (magDivOpt (some bx.rad) vmlo) vrho ∧ magLe (magGeomOpt vrho 1) vrprop))
    {qr : Rat} (hqr : vrprop = some qr) :
    ∀ r : CReal, CReal.inBall r bx →
      CReal.ofRat (-qr) ≤ cLog r - cLog (CReal.ofRat bx.mid) ∧
      cLog r - cLog (CReal.ofRat bx.mid) ≤ CReal.ofRat qr := by
  intro r hr; rcases hspec with ⟨hrad0, h0⟩ | ⟨_, hmlo, hmloNn, hrho, hgeom⟩
  · have hrEq : r = CReal.ofRat bx.mid := by
      obtain ⟨h1, h2⟩ := hr; rw [hrad0, ratSub0] at h1; rw [hrad0, Rat.add_zero] at h2
      exact CReal.le_antisymm h2 h1
    rw [Option.some.inj (hqr.symm.trans h0), hrEq, CReal.sub_self, Rat.neg_zero, CReal.ofRat_zero]
    exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩
  · subst hqr; cases vrho with
    | none => simp [magGeomOpt, magLe] at hgeom
    | some qrho =>
      have hrhoLt : qrho < 1 := by
        by_cases h : qrho < 1; · exact h
        · simp [magGeomOpt, h, show qrho ≠ 0 from fun h0 => h (h0 ▸ (by decide : (0 : Rat) < 1)),
            magLe] at hgeom
      cases vmlo with
      | none => simp [magLe] at hmlo
      | some qmlo =>
        by_cases hqmlo0 : qmlo = 0
        · simp [magDivOpt, hqmlo0, magLe] at hrho
        · simp only [magDivOpt, hqmlo0, ↓reduceIte, magGeomOpt, hrhoLt, magLe] at hmlo hrho hgeom
          have hgeom' : qrho / (1 - qrho) ≤ qr := by
            by_cases h0 : qrho = 0
            · simp only [h0, ↓reduceIte] at hgeom; rwa [h0, ratSub0, Rat.div_def, Rat.zero_mul]
            · simp only [h0, ↓reduceIte, Rat.pow_one] at hgeom; exact hgeom
          rw [Rat.abs_of_nonneg (Rat.le_of_lt hmidPos)] at hmlo
          have hqmloPos : 0 < qmlo := Rat.lt_of_le_of_ne (hmloNn qmlo rfl) (Ne.symm hqmlo0)
          have hradLe : bx.rad ≤ bx.mid * qrho := by
            have h1 := Rat.mul_le_mul_of_nonneg_left hrho (Rat.le_of_lt hqmloPos)
            rw [Rat.mul_comm qmlo (bx.rad / qmlo), Rat.div_mul_cancel (Rat.ne_of_gt hqmloPos)] at h1
            have hrhoNn : 0 ≤ qrho := Rat.le_trans (by
              rw [Rat.div_def]
              exact Rat.mul_nonneg bx.rad_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hqmloPos))) hrho
            exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hmlo hrhoNn)
          have hlip := cLog_lipschitz_rel (x := r) (m := CReal.ofRat bx.mid) (rad := bx.rad)
            (rho := qrho) (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos)
            bx.rad_nonneg hrhoLt (by
              rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hradLe)
            (by obtain ⟨h1, h2⟩ := hr; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
                have ⟨hl, hu⟩ := crSubBnd h1 h2; exact ⟨by rwa [CReal.ofRat_neg], hu⟩)
          exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (ratNegLe hgeom')) hlip.1,
            CReal.le_trans hlip.2 ((CReal.ofRat_le_iff _ _).mpr hgeom')⟩
private theorem atlLSlots (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ P) m') :
    (region mw 48 ⋆ region w 280 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 3 (by decide) (by
    simp only [arbTrans_magSlots, BitVec.add_assoc]; fperm hm' : (arbTrans_magSlots mw 3 ⋆ _) m')
  fperm (arbTrans_arbSlots_to_region_sep 7 (by decide) (by
    simp only [arbTrans_arbSlots, BitVec.add_assoc]; fperm h1 : (arbTrans_arbSlots w 7 ⋆ _) m'))
private def LogDeadSlots (scrPtr w : BitVec 64) : Mem 64 → Prop :=
  MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
  ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 240#64)
private def LogEnv (Γ : Env) : Prop :=
  Γ.Has "mag_is_zero" magIsZeroSpec ∧ Γ.Has "mag_zero" magZeroSpec ∧
  Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec ∧ Γ.Has "mag_div" magDivSpec ∧
  Γ.Has "mag_geom_series" magGeomSeriesSpec ∧ Γ.Has "arf_bi_bitlen" arfBiBitlenSpec ∧
  Γ.Has "arf_bi_top64" arfBiTop64Spec ∧ Γ.Has "arf_set" arfSetAliasSpec ∧
  Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec ∧ Γ.Has "arb_one" arbOneSpec ∧
  Γ.Has "arb_sub" arbSubFullSpec ∧ Γ.Has "arb_add" arbAddFullSpec ∧
  Γ.Has "arb_div" arbDivFullSpec ∧ Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec ∧
  Γ.Has "arb_const_log2" arbConstLog2FullSpec ∧ Γ.Has "arb_mul_si" arbMulSiFullSpec ∧
  Γ.Has "mag_add" magAddSpec ∧ Γ.Has "arb_set_round" arbSetRoundFullSpec
private def LogPost (Q : Post [i64]) (ctx poolPtr scrPtr res x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      (∀ r : CReal, ArbVal.contains r (.ball bx) → (0 : CReal) < r → vres.contains (cLog r)) →
      (true = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) →
        (0 : CReal) < r) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')
private def LogLip (bx : RatBall) (vrprop : Option Rat) : Prop :=
  ∀ qr, vrprop = some qr → ∀ r, CReal.inBall r bx →
    CReal.ofRat (-qr) ≤ cLog r - cLog (CReal.ofRat bx.mid) ∧
    cLog r - cLog (CReal.ofRat bx.mid) ≤ CReal.ofRat qr
private def logExitExpr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw w prec s0 c0 ok2 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun r => eRestRet ctx s0 c0 (Arg.var r.1)) .nil) fun
    Js =>
  eJnzNe0 ok2 (eIdx w 5 40 fun w5a => eAdd w5a 24 fun r5a => eIdx w 5 40 fun w5b =>
    eAdd w5b 24 fun r5b => eIdx mw 2 16 fun mw2 => eC3 "mag_add" r5a r5b mw2 <|
    eIdx w 5 40 fun w5c => eC4r "arb_set_round" ctx res w5c prec fun r => .jump Js.1 (Arg.var r,
      ()))
    (.jump Js.1 (Arg.var ok2, ()))
private def logAddKlog2Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx w k wp_ uk ok1 : V i64) (J : L [i64]) : Expr V L [i64] :=
  .let_ { code := .clz 64, args := (Arg.var uk, ()) } fun lz =>
  .let_ { code := .sub i64, args := (Arg.imm 64, Arg.var lz.1, ()) } fun kb =>
  .group (sig := [[i64]]) (fun _ => .cons (fun r => .jump J (Arg.var r.1, ())) .nil) fun Js =>
  eIdx w 6 40 fun w6a => .let_ { code := .add i64, args := (Arg.var wp_, Arg.var kb.1, ()) }
    fun p1 => eAdd p1.1 16 fun p2 =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_log2"
    (Arg.var ctx, Arg.var w6a, Arg.var p2, ()) fun r1 =>
  eJnzEq0 r1.1 (.jump Js.1 (Arg.imm 0, ())) (eIdx w 6 40 fun w6b => eIdx w 6 40 fun w6c =>
    eC5r "arb_mul_si" ctx w6b w6c k wp_ fun r2 => eJnzEq0 r2 (.jump Js.1 (Arg.imm 0, ()))
      (eIdx w 5 40 fun w5a => eIdx w 5 40 fun w5b => eIdx w 6 40 fun w6d =>
       eC5r "arb_add" ctx w5a w5b w6d wp_ fun r3 =>
       eJnzEq0 r3 (.jump Js.1 (Arg.imm 0, ())) (.jump Js.1 (Arg.var ok1, ()))))
private def logAtanhChainExpr {V : Ty → Type} {L : List Ty → Type} (ctx w wp_ : V i64)
    (J : L [i64]) : Expr V L [i64] :=
  eIdx w 2 40 fun w2a => eIdx w 1 40 fun w1a => eC5r "arb_sub" ctx w2a w w1a wp_ fun r1 =>
  eJnzEq0 r1 (.jump J (Arg.imm 0, ())) (eIdx w 3 40 fun w3a => eIdx w 1 40 fun w1b =>
    eC5r "arb_add" ctx w3a w w1b wp_ fun r2 => eJnzEq0 r2 (.jump J (Arg.imm 0, ()))
      (eIdx w 4 40 fun w4a => eIdx w 2 40 fun w2b => eIdx w 3 40 fun w3b =>
       eC5r "arb_div" ctx w4a w2b w3b wp_ fun r3 => eJnzEq0 r3 (.jump J (Arg.imm 0, ()))
         (eIdx w 5 40 fun w5a => eIdx w 4 40 fun w4b => eC4r "arb_atanh_small" ctx w5a w4b wp_
           fun r4 => eJnzEq0 r4 (.jump J (Arg.imm 0, ())) (.jump J (Arg.imm 1, ())))))
private def logStage4Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res mw w prec k wp_ s0 c0 ok1 : V i64) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun _ => .cons (fun r => logExitExpr ctx res mw w prec s0 c0 r.1) .nil)
    fun J2 => eJnzNe0 ok1 (eIdx w 5 40 fun w5a => eIdx w 5 40 fun w5b => eSext 1 fun s1 =>
    eC3 "arb_mul_2exp_si" w5a w5b s1 <| .group (sig := [[i64]]) (fun _ =>
      .cons (fun r => .jump J2.1 (Arg.var r.1, ())) .nil) fun J2p => eSext 0 fun z0 =>
    .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var k, Arg.var z0, ()) } fun ck =>
    .jnz (Arg.var ck.1) (.group (sig := [[i64]]) (fun _ =>
        .cons (fun uk => logAddKlog2Expr ctx w k wp_ uk.1 ok1 J2p.1) .nil) fun Juk =>
      eSext 0 fun z1 => .let_ { code := .cmp .slt i64 .bool rfl
                                args := (Arg.var k, Arg.var z1, ()) } fun c1 =>
      .jnz (Arg.var c1.1) (.let_ { code := .sub i64, args := (Arg.imm 0, Arg.var k, ()) } fun nk =>
        .jump Juk.1 (Arg.var nk.1, ())) (.jump Juk.1 (Arg.var k, ())))
      (.jump J2p.1 (Arg.var ok1, ()))) (.jump J2.1 (Arg.var ok1, ()))
private def logStage3Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w prec k s0 c0 : V i64) : Expr V L [i64] :=
  eAdd prec 24 fun wp_ => eC2 "arf_set" w x <| eAdd w 24 fun w24 => eC1 "mag_zero" w24 <|
  eSext 0 fun z0 => .let_ { code := .sub i64, args := (Arg.var z0, Arg.var k, ()) } fun nk =>
  eC3 "arb_mul_2exp_si" w w nk.1 <| eIdx w 1 40 fun w1 => eC1 "arb_one" w1 <|
  .group (sig := [[i64]]) (fun _ =>
    .cons (fun r => logStage4Expr ctx res mw w prec k wp_ s0 c0 r.1) .nil) fun J1 =>
  logAtanhChainExpr ctx w wp_ J1.1
private def logStage2Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w prec s0 c0 : V i64) : Expr V L [i64] :=
  .load i64 (Arg.var ctx) fun p1 => .load i64 (Arg.var x) fun xm1 =>
  eC2r "arf_bi_bitlen" p1 xm1 fun bl => eAdd x 8 fun x8 => .load i64 (Arg.var x8) fun xe =>
  .let_ { code := .add i64, args := (Arg.var xe, Arg.var bl, ()) } fun s1 =>
  eSext 1 fun o1 => .let_ { code := .sub i64, args := (Arg.var s1.1, Arg.var o1, ()) } fun k0 =>
  .load i64 (Arg.var ctx) fun p2 => .load i64 (Arg.var x) fun xm2 =>
  .call (as := [i64, i64]) (bs := [i64, i64]) "arf_bi_top64" (Arg.var p2, Arg.var xm2, ())
    fun top =>
  .group (sig := [[i64]]) (fun _ => .cons (fun k => logStage3Expr ctx res x mw w prec k.1 s0 c0)
    .nil) fun Jk => .let_ { code := .cmp .ugt i64 .bool rfl
                            args := (Arg.var top.1, Arg.imm 0xB504F333F9DE6484, ()) } fun ct =>
  .jnz (Arg.var ct.1) (eSext 1 fun o2 =>
    .let_ { code := .add i64, args := (Arg.var k0.1, Arg.var o2, ()) } fun k1 =>
    .jump Jk.1 (Arg.var k1.1, ())) (.jump Jk.1 (Arg.var k0.1, ()))
private def logStage1Expr {V : Ty → Type} {L : List Ty → Type}
    (ctx res x mw w prec s0 c0 : V i64) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => logStage2Expr ctx res x mw w prec s0 c0) .nil)
    fun Jrp => eAdd x 24 fun x24 => .call (as := [i64]) (bs := [i64]) "mag_is_zero"
    (Arg.var x24, ()) fun rz => eJnzNe0 rz.1 (eIdx mw 2 16 fun mw2 => eC1 "mag_zero" mw2 <|
      .jump Jrp.1 ()) (.load i64 (Arg.var ctx) fun pl => eC3 "arf_get_mag_lower" pl mw x <|
    eIdx mw 1 16 fun m1a => eAdd x 24 fun x24' => eC3 "mag_div" m1a x24' mw <|
    eIdx mw 2 16 fun mw2 => eIdx mw 1 16 fun m1b =>
    .call (as := [i64, i64, i64]) (bs := []) "mag_geom_series"
      (Arg.var mw2, Arg.var m1b, Arg.imm 1, ()) fun _ => .jump Jrp.1 ())
private def logTopExpr {V : Ty → Type} {L : List Ty → Type} (ctx res x prec : V i64) :
    Expr V L [i64] :=
  .load i64 (Arg.var ctx) fun p0 => eC2r "arb_is_positive" p0 x fun pos =>
  eJnzEq0 pos (eC1 "arb_indeterminate" res <| .ret (Arg.imm 1, ()))
    (eAdd ctx 8 fun a8 => .load i64 (Arg.var a8) fun s0 =>
     eAdd ctx 16 fun a16 => .load i64 (Arg.var a16) fun c0 =>
     .let_ { code := .mul i64, args := (Arg.imm 3, Arg.imm 16, ()) } fun sz1 =>
     eC2r "arb_ctx_alloc" ctx sz1.1 fun mw =>
     .let_ { code := .mul i64, args := (Arg.imm 7, Arg.imm 40, ()) } fun sz2 =>
     eC2r "arb_ctx_alloc" ctx sz2.1 fun w =>
     .group (sig := [[]]) (fun _ => .cons (fun _ => eRestRet ctx s0 c0 (Arg.imm 0)) .nil) fun Jf =>
     eJnzEq0 mw (.jump Jf.1 ()) (eJnzEq0 w (.jump Jf.1 ())
       (logStage1Expr ctx res x mw w prec s0 c0)))
private theorem log_atanh_chain_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vy : ArbVal} {yR : CReal} {R : Mem 64 → Prop}
    {m6 : Mem 64} (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hwf : st.Wf) (hwpLe : wp_.toNat ≤ 2 ^ 28) (hyPos : (0 : CReal) < yR) (hvyIn : vy.contains yR)
    (hm6 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st w vy ⋆ ArbAt st (w + 40#64) (.ball (RatBall.point 1)) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
      MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m6) {J : Cont [i64]}
    (hJ1 : ∀ ok1 mA, (∃ (st1 : PoolState) (vly : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vly.contains (cAtanh ((yR - 1) / (yR + 1)))) ∧
      ((if ok1 = 1#64 then
          ArbAt st1 (w + 200#64) vly ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA) → J (ok1, ()) mA) :
    wp Γ Q X (logAtanhChainExpr ctx w wp_ J) m6 := by
  dsimp only [logAtanhChainExpr, eSext, eIdx, eJnzEq0, eC4r, eC5r]
  have hw1 := show (1#64 : BitVec 64) * 40 = 40#64 from rfl;
    have hw2 : (2#64 : BitVec 64) * 40 = 80#64 := rfl
  have hw3 : (3#64 : BitVec 64) * 40 = 120#64 := rfl;
    have hw4 : (4#64 : BitVec 64) * 40 = 160#64 := rfl
  have hw5 : (5#64 : BitVec 64) * 40 = 200#64 := rfl
  have hw20 : w + 80#64 ≠ w := slotNeAtL (fperm% hm6 : (ArbSlot (w + 80#64) ⋆ ArbAt st w vy ⋆ _) m6)
  have hw21 : w + 80#64 ≠ w + 40#64 := bv_ne_add (by decide)
  have hw01 : w ≠ w + 40#64 := (bv_add_ne0 (by decide)).symm
  have hFailL : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
        ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump J (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    fsteps_straight; exact hJ1 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlLSlots scrPtr w mF (fperm% hmF); fperm hc⟩
  have hmSub := atl_binPre_disj hw20 hw21 hw01
    (fperm% hm6 : (ArbSlot (w + 80#64) ⋆ ArbAt st w vy ⋆ ArbAt st (w + 40#64) _ ⋆ _) m6)
  fsteps_straight; rw [hw2, hw1]; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st, scrCap - 328, vy, .ball (RatBall.point 1), _, hwf,
    fperm% hmSub, fun ok1a st1a vnum m7 _ hwf1a hExt1a => ⟨?_, ?_⟩⟩
  · intro h1 hsub _ hm7; subst h1; dsimp only; fguard
    have h := binDisjL hw20 hw21 hw01 (fperm% hm7 : (ArbBinRest st1a _ _ _ _ _ ⋆ _) m7)
    have hm7r := mnRestL hExt1a (fperm% h : (ArbUnaryRest st res x _ ⋆ _) m7)
    have hw30 : w + 120#64 ≠ w := bv_add_ne0 (by decide)
    have hw31 : w + 120#64 ≠ w + 40#64 := bv_ne_add (by decide)
    have hmAdd := atl_binPre_disj hw30 hw31 hw01
      (fperm% hm7r : (ArbSlot (w + 120#64) ⋆ ArbAt st1a w vy ⋆ ArbAt st1a (w + 40#64) _ ⋆ _) m7)
    fsteps_straight; rw [hw3, hw1]; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st1a, scrCap - 328, vy, .ball (RatBall.point 1), _, hwf1a,
      fperm% hmAdd, fun ok1b st1b vden m8 _ hwf1b hExt1b => ⟨?_, ?_⟩⟩
    · intro h1 hadd _ hm8; subst h1; dsimp only; fguard
      have h := binDisjL hw30 hw31 hw01 (fperm% hm8 : (ArbBinRest st1b _ _ _ _ _ ⋆ _) m8)
      fsep_apply [mnArbL hExt1b (p := w + 80#64), mnRestL hExt1b] at h
      have hw42 : w + 160#64 ≠ w + 80#64 := bv_ne_add (by decide)
      have hw43 : w + 160#64 ≠ w + 120#64 := bv_ne_add (by decide)
      have hw23 : w + 80#64 ≠ w + 120#64 := bv_ne_add (by decide)
      have hmDiv := atl_binPre_disj hw42 hw43 hw23
        (fperm% h
          : (ArbSlot (w + 160#64) ⋆ ArbAt st1b (w + 80#64) _ ⋆ ArbAt st1b (w + 120#64) _ ⋆ _) m8)
      fsteps_straight; rw [hw4, hw2, hw3]; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 328#64, st1b, scrCap - 328, vnum, vden, _, hwf1b,
        fperm% hmDiv, fun ok1c st1c vu m9 _ hwf1c hExt1c => ⟨?_, ?_⟩⟩
      · intro h1 hdiv _ hm9; subst h1; dsimp only; fguard
        have h := binDisjL hw42 hw43 hw23 (fperm% hm9 : (ArbBinRest st1c _ _ _ _ _ ⋆ _) m9)
        have hm9r := mnRestL hExt1c (fperm% h : (ArbUnaryRest st1b res x _ ⋆ _) m9)
        have hw54 : w + 200#64 ≠ w + 160#64 := bv_ne_add (by decide)
        have hmAt := arbUnaryPre_of_disj hw54 (fperm% hm9r
          : (ArbSlot (w + 200#64) ⋆ ArbAt st1c (w + 160#64) vu ⋆ _) m9)
        fsteps_straight; rw [hw5, hw4]; refine wp_call_spec hAtanhSmall ?_;
          dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 328#64, st1c, scrCap - 328, vu, _, hwf1c,
          (fun _ h => by cases h; exact hwpLe), fperm% hmAt,
          fun ok1 st1 vly m10 _ hwf1 hExt1 => ⟨?_, ?_⟩⟩
        · intro h1 hat _ hm10; subst h1; dsimp only; fguard
          have h := restDisjL hw54 (fperm% hm10 : (ArbUnaryRest st1 _ _ _ ⋆ _) m10)
          fsep_apply [mnRestL hExt1, toArbL (p := w), toArbL (p := w + 40#64),
            toArbL (p := w + 80#64), toArbL (p := w + 120#64), toArbL (p := w + 160#64)] at h
          have ⟨hyp1Ne, huDom⟩ := atl_creal_div_m1_p1_dom hyPos
          have hnumIn : vnum.contains (yR - 1) := by
            have h' := hsub yR (CReal.ofRat 1) hvyIn (CReal.inBall_point 1) trivial;
              rwa [CReal.ofRat_one] at h'
          have hdenIn : vden.contains (yR + 1) := by
            have h' := hadd yR (CReal.ofRat 1) hvyIn (CReal.inBall_point 1) trivial;
              rwa [CReal.ofRat_one] at h'
          fsteps_straight; exact hJ1 1#64 m10 ⟨st1, vly, hwf1,
            .trans hExt1a (.trans hExt1b (.trans hExt1c hExt1)), Or.inr rfl,
            fun _ => hat _ (hdiv _ _ hnumIn hdenIn hyp1Ne) huDom,
            by simp only [↓reduceIte]; unfold LogDeadSlots; fperm h⟩
        · intro h0 hm10; subst h0; dsimp only; fguard
          have h := restDisjL hw54 (fperm% hm10 : (ArbUnaryRest st1 _ _ _ ⋆ _) m10)
          fsep_apply [mnRestL hExt1, toMagL (p := scrPtr + 32#64), toArbL (p := w),
            toArbL (p := w + 40#64), toArbL (p := w + 80#64),
            toArbL (p := w + 120#64), toArbL (p := w + 160#64)] at h
          exact hFailL st1 m10 hwf1 (.trans hExt1a (.trans hExt1b (.trans hExt1c hExt1))) (fperm% h)
      · intro h0 hm9; subst h0; dsimp only; fguard
        have h := binDisjL hw42 hw43 hw23 (fperm% hm9 : (ArbBinRest st1c _ _ _ _ _ ⋆ _) m9)
        fsep_apply [mnRestL hExt1c, toMagL (p := scrPtr + 32#64), toArbL (p := w),
          toArbL (p := w + 40#64), toArbL (p := w + 80#64), toArbL (p := w + 120#64)] at h
        exact hFailL st1c m9 hwf1c (.trans hExt1a (.trans hExt1b hExt1c)) (fperm% h)
    · intro h0 hm8; subst h0; dsimp only; fguard
      have h := binDisjL hw30 hw31 hw01 (fperm% hm8 : (ArbBinRest st1b _ _ _ _ _ ⋆ _) m8)
      fsep_apply [mnRestL hExt1b, toMagL (p := scrPtr + 32#64), toArbL (p := w),
        toArbL (p := w + 40#64), toArbL (p := w + 80#64)] at h
      exact hFailL st1b m8 hwf1b (.trans hExt1a hExt1b) (fperm% h)
  · intro h0 hm7; subst h0; dsimp only; fguard
    have h := binDisjL hw20 hw21 hw01 (fperm% hm7 : (ArbBinRest st1a _ _ _ _ _ ⋆ _) m7)
    fsep_apply [mnRestL hExt1a, toMagL (p := scrPtr + 32#64), toArbL (p := w),
      toArbL (p := w + 40#64)] at h
    exact hFailL st1a m7 hwf1a hExt1a (fperm% h)
private theorem log_add_klog2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st1 : PoolState} {ctx poolPtr scrPtr w res x prec k uk : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vly2 : ArbVal} {R : Mem 64 → Prop} {mB1 : Mem 64}
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hprec : prec.toNat ≤ 2 ^ 26) (hmidPos : 0 < bx.mid) (hwf1 : st1.Wf)
    (hvly2In : vly2.contains (CReal.ofRat 2 *
      cAtanh ((CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt)) - 1) /
        (CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt)) + 1))))
    (hmB1 : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbAt st1 (w + 200#64) vly2 ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mB1) {J : Cont [i64]}
    (hJ2' : ∀ ok2 mB, (∃ (st2 : PoolState) (vlyF : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid))) ∧
      ((if ok2 = 1#64 then
          ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB) → J (ok2, ()) mB) :
    wp Γ Q X (logAddKlog2Expr ctx w k (prec + 24#64) uk 1#64 J) mB1 := by
  dsimp only [logAddKlog2Expr, eSext, eAdd, eIdx, eJnzEq0, eC5r]; unfold LogDeadSlots at hmB1
  have hw5 : (5#64 : BitVec 64) * 40 = 200#64 := rfl;
    have hw6 : (6#64 : BitVec 64) * 40 = 240#64 := rfl
  have hlogEq := cLog_mul_pow2_eq
    (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos) k.toInt
  fsteps_straight; refine wp_join_group (fun xs ml => J xs ml)
    (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h) fun Js hJpp => ?_
  have hFailK : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st1.Extends stF →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
        ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Js (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    fsteps_straight; exact hJpp (0#64, ()) mF (hJ2' 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlLSlots scrPtr w mF (fperm% hmF); fperm hc⟩)
  fsteps_straight; rw [hw6]; refine wp_call_spec hLog2 ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st1, scrCap - 328, _, hwf1, atl_log_hl2Prec hprec,
    fperm% hmB1, fun ok2a st2a vln2 mB2 _ hwf2a hExt2a => ⟨?_, ?_⟩⟩
  · intro h1 hl2 hmB2; subst h1; dsimp only; fguard
    fsep_apply [mnArbL hExt2a (p := w + 200#64), mnRestL hExt2a] at hmB2
    have hmU6 := arbUnaryPre_of_eq (fperm% hmB2 : (ArbAt st2a (w + 240#64) _ ⋆ _) mB2)
    fsteps_straight; rw [hw6]; refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 328#64, st2a, scrCap - 328, vln2, _, hwf2a,
      fperm% hmU6, fun ok2b st2b vkln2 mB3 _ hwf2b hExt2b => ⟨?_, ?_⟩⟩
    · intro h1 hmulK hmB3; subst h1; dsimp only; fguard
      have h := restEqL (fperm% hmB3 : (ArbUnaryRest st2b (w + 240#64) (w + 240#64) vln2 ⋆ _) mB3)
      fsep_apply [mnArbL hExt2b (p := w + 200#64), mnRestL hExt2b] at h
      have hw56 : w + 200#64 ≠ w + 240#64 :=
        bv_ne_add (by decide)
      have hmAdd := atl_binPre_left hw56
        (fperm% h : (ArbAt st2b (w + 200#64) _ ⋆ ArbAt st2b (w + 240#64) _ ⋆ _) mB3)
      fsteps_straight; rw [hw5, hw6]; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 328#64, st2b, scrCap - 328, vly2, vkln2, _, hwf2b,
        fperm% hmAdd, fun ok2 st2 vlyF mB4 _ hwf2 hExt2 => ⟨?_, ?_⟩⟩
      · intro h1 hadd _ hmB4; subst h1; dsimp only; fguard
        have h := binLeftL hw56 (fperm% hmB4 : (ArbBinRest st2 _ _ _ _ _ ⋆ _) mB4)
        fsep_apply [mnRestL hExt2, toArbL (p := w + 240#64)] at h
        have hkln2 : vkln2.contains (CReal.ofRat (k.toInt : Rat) * cLog2) := by
          have h' := hmulK _ hl2; rwa [CReal.mul_comm] at h'
        fsteps_straight; refine hJpp (1#64, ()) mB4 (hJ2' 1#64 mB4 ⟨st2, vlyF, hwf2,
          .trans hExt2a (.trans hExt2b hExt2), Or.inr rfl, fun _ => ?_,
          by simp only [↓reduceIte]; unfold LogDeadSlots; fperm h⟩)
        rw [hlogEq]; exact hadd _ _ hvly2In hkln2 trivial
      · intro h0 hmB4; subst h0; dsimp only; fguard
        have h := binLeftL hw56 (fperm% hmB4 : (ArbBinRest st2 _ _ _ _ _ ⋆ _) mB4)
        fsep_apply [mnRestL hExt2, toMagL (p := scrPtr + 32#64), toArbL (p := w + 240#64)] at h
        exact hFailK st2 mB4 hwf2 (.trans hExt2a (.trans hExt2b hExt2)) (fperm% h)
    · intro h0 hmB3; subst h0; dsimp only; fguard
      have h := restEqL (fperm% hmB3 : (ArbUnaryRest st2b (w + 240#64) (w + 240#64) vln2 ⋆ _) mB3)
      fsep_apply [mnRestL hExt2b, toMagL (p := scrPtr + 32#64), toArbL (p := w + 200#64)] at h
      exact hFailK st2b mB3 hwf2b (.trans hExt2a hExt2b) (fperm% h)
  · intro h0 hmB2; subst h0; dsimp only; fguard
    fsep_apply [mnRestL hExt2a, toMagL (p := scrPtr + 32#64), toArbL (p := w + 200#64)] at hmB2
    exact hFailK st2a mB2 hwf2a hExt2a (fperm% hmB2)
private theorem log_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st2 : PoolState} {ctx poolPtr scrPtr w res x prec ok2 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {vlyF : ArbVal} {R : Mem 64 → Prop} {mB : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 48#64) (hScr : AtlScrOk scrPtr scrCap 328) (hwf2 : st2.Wf)
    (hExt12 : st.Extends st2) (hok201 : ok2 = 0#64 ∨ ok2 = 1#64)
    (hdom : ∀ r : CReal, CReal.inBall r bx → (0 : CReal) < r)
    (hvlyFIn : ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid))) (hlipLog : LogLip bx vrprop)
    (hmB : ((if ok2 = 1#64 then
        ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w
      else region scrPtr 48 ⋆ region w 280) ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB)
    (hQ : LogPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (logExitExpr ctx res scrPtr w prec scrPtr (BitVec.ofNat 64 scrCap) ok2) mB := by
  dsimp only [logExitExpr, eSext, eAdd, eIdx, eJnzNe0, eRestRet, eC3, eC4r]
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st2.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cLog r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
        region scrPtr 48 ⋆ region w 280 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 48) (sz2 := 280)
        hScr.1 hScr.2.1 hScr.2.2.1 hScr.2.2.2 (fperm% hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 328#64) (scrCap - 328) ⋆
            region scrPtr 48 ⋆ region (scrPtr + 48#64) 280 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt12 hExtF
      refine wp_store2 hok1 hok2 ?_; fsteps_straight; rcases hokF01 with rfl | rfl
      · simp only [atl_ne01, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (fperm% hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => hinc rfl r hr) (fun _ _ r hr => hdom r hr) (fperm% hctxF)) ?_
  intro Js hJf; fbranch hokNz hok0; rotate_left
  · change ok2 = 0#64 at hok0; subst hok0; simp only [atl_ne01, ↓reduceIte] at hmB
    fsteps_straight; exact hJf 0#64 mB ⟨st2, .indet, hwf2, PoolState.Extends.refl st2, Or.inl rfl,
      fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; fperm hmB⟩
  have hok1 : ok2 = 1#64 := hok201.resolve_left hokNz; subst hok1; simp only [↓reduceIte] at hmB
  fsteps_straight; rw [show (5#64 : BitVec 64) * 40 = 200#64 from rfl,
    show (2#64 : BitVec 64) * 16 = 32#64 from rfl]
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by fperm hmB))
    (by fperm hmB) fun vsumW mC hadd hnone hind hmC => ?_
  have hresNeS : res ≠ w + 200#64 :=
    slotNeAtL (fperm% hmC : (ArbSlot res ⋆ ArbAt st2 (w + 200#64) vsumW ⋆ _) mC)
  have hmU :=
    arbUnaryPre_of_disj hresNeS (fperm% hmC : (ArbSlot res ⋆ ArbAt st2 (w + 200#64) vsumW ⋆ _) mC)
  fsteps_straight; rw [show (5#64 : BitVec 64) * 40 = 200#64 from rfl]
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 328#64, st2, scrCap - 328, vsumW, _, hwf2,
    fperm% hmU, fun okF stF vres mF _ hwfF hExtF => ⟨?_, ?_⟩⟩
  · intro h1 hrnd _ hmF; subst h1; dsimp only
    have h := restDisjL hresNeS (fperm% hmF : (ArbUnaryRest stF res (w + 200#64) vsumW ⋆ _) mF)
    fsep_apply [mnRestL hExtF, toMagL (p := scrPtr + 32#64),
      toArbL (p := w + 200#64)] at h; unfold LogDeadSlots at h
    fsteps_straight; refine hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl, fun _ r hr => ?_, by
      simp only [↓reduceIte]; have hc := atlLSlots scrPtr w mF (fperm% h); fperm hc⟩
    refine hrnd _ ?_
    have h' := arb_widen_ball_rad (hvlyFIn rfl) hadd hnone hind
      (δ := cLog r - cLog (CReal.ofRat bx.mid)) (fun qr hqr => hlipLog qr hqr r hr)
    rwa [arbTrans_creal_add_sub] at h'
  · intro h0 hmF; subst h0; dsimp only
    have h := restDisjL hresNeS (fperm% hmF : (ArbUnaryRest stF res (w + 200#64) vsumW ⋆ _) mF)
    fsep_apply [mnRestL hExtF, toMagL (p := scrPtr + 32#64),
      toArbL (p := w + 200#64)] at h; unfold LogDeadSlots at h
    fsteps_straight; exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h atl_ne01, by
        simp only [atl_ne01, ↓reduceIte]; have hc := atlLSlots scrPtr w mF (fperm% h); fperm hc⟩
private theorem log_stage34_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x prec k : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrprop : Option Rat} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hE : LogEnv Γ) (hw : w = scrPtr + 48#64) (hprec : prec.toNat ≤ 2 ^ 26) (hwf : st.Wf)
    (hScr : AtlScrOk scrPtr scrCap 328)
    (hdom : ∀ r : CReal, CReal.inBall r bx → (0 : CReal) < r) (hmidPos : 0 < bx.mid)
    (hkLo : -(2 ^ 60 : Int) ≤ k.toInt) (hkHi : k.toInt ≤ 2 ^ 60) (hlipLog : LogLip bx vrprop)
    (hm3 : (MagAt (scrPtr + 32#64) vrprop ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
      ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
      ArbUnaryPre st res x (.ball bx) ⋆ R) m3)
    (hQ : LogPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (logStage3Expr ctx res x scrPtr w prec k scrPtr (BitVec.ofNat 64 scrCap)) m3 := by
  have ⟨_, hMagZero, _, _, _, _, _, hArfSet, hMul2, hOne, hSub, hAdd, hDiv, hAtanhSmall, hLog2,
    hMulSi, hMagAdd, hSetRnd⟩ := hE
  dsimp only [logStage3Expr, eSext, eAdd, eIdx, eC1, eC2, eC3]
  have hnegK : (0#64 - k).toInt = -k.toInt := atl_neg_k_toInt hkLo hkHi
  have hwpLe28 : (prec + 24#64).toNat ≤ 2 ^ 28 := atl_add24_le28 (Nat.le_trans hprec (by decide))
  fsteps_straight; refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf
    (by fperm hm3) fun m4 hm4 => ?_
  have hmU4 := arbUnaryPre_of_eq (fperm% hm4 : (ArbAt st w _ ⋆ _) m4)
  fsteps_straight; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball (RatBall.point bx.mid), _, hwf, hmU4, fun vy m5 hvySc _ _ hm5 => ?_⟩
  dsimp only; have hm5u := restEqL (fperm% hm5 : (ArbUnaryRest st w w _ ⋆ _) m5)
  let yR : CReal := CReal.ofRat bx.mid * CReal.ofRat (dyadicVal 1 (-k.toInt))
  have hyPos : (0 : CReal) < yR :=
    creal_mul_pos (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos)
      (by rw [← CReal.ofRat_zero]
          exact (CReal.ofRat_lt_iff 0 _).mpr ((dyadicVal_gt_zero_iff 1 _).mpr (by decide)))
  have hvyIn : vy.contains yR := by
    have h := hvySc (CReal.ofRat bx.mid) (CReal.inBall_point bx.mid); rwa [hnegK] at h
  fsteps_straight; rw [show (1#64 : BitVec 64) * 40 = 40#64 from rfl]
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, fperm% hm5u, fun m6 hm6 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 mA => ∃ (st1 : PoolState) (vly : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vly.contains (cAtanh ((yR - 1) / (yR + 1)))) ∧
      ((if ok1 = 1#64 then
          ArbAt st1 (w + 200#64) vly ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA) ?_ ?_; rotate_left
  · intro _ hJ1
    exact log_atanh_chain_wp hSub hAdd hDiv hAtanhSmall hwf hwpLe28 hyPos hvyIn (fperm% hm6) hJ1
  intro _ ok1 mA ⟨st1, vly, hwf1, hExt1, hok101, hvlyIn, hmA⟩
  dsimp only [Blocks.get_here, logStage4Expr, eSext, eIdx, eJnzNe0, eC3]
  refine wp_join_vars1 (fun ok2 mB => ∃ (st2 : PoolState) (vlyF : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vlyF.contains (cLog (CReal.ofRat bx.mid))) ∧
      ((if ok2 = 1#64 then
          ArbAt st2 (w + 200#64) vlyF ⋆ MagAt (scrPtr + 32#64) vrprop ⋆ LogDeadSlots scrPtr w
        else region scrPtr 48 ⋆ region w 280) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mB) ?_ ?_; rotate_left
  · intro J2 hJ2; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10; simp only [atl_ne01, ↓reduceIte] at hmA
      fsteps_straight; exact hJ2 0#64 mA ⟨st1, .indet, hwf1, .refl st1, Or.inl rfl,
        fun h => absurd h atl_ne01, by simp only [atl_ne01, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    have hmU5 := arbUnaryPre_of_eq (fperm% hmA : (ArbAt st1 (w + 200#64) vly ⋆ _) mA)
    fsteps_straight; rw [show (5#64 : BitVec 64) * 40 = 200#64 from rfl]
    refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vly, _, hwf1, hmU5, fun vly2 mB1 hsc _ _ hmB1 => ?_⟩
    dsimp only; have hmB1u := restEqL (fperm% hmB1 :
      (ArbUnaryRest st1 (w + 200#64) (w + 200#64) vly ⋆ _) mB1)
    have hvly2In : vly2.contains (CReal.ofRat 2 * cAtanh ((yR - 1) / (yR + 1))) := by
      have h := hsc _ (hvlyIn rfl)
      have hd : dyadicVal 1 (1#64 : BitVec 64).toInt = 2 := by
        rw [show (1#64 : BitVec 64).toInt = 1 from rfl]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm] at h; exact h
    have hlogEq := cLog_mul_pow2_eq
      (by rw [← CReal.ofRat_zero]; exact (CReal.ofRat_lt_iff 0 _).mpr hmidPos) k.toInt
    refine wp_join_group (fun xs ml => J2 xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h) fun _ hJ2p => ?_
    fsteps_straight; fbranch hkNz hk0; rotate_left
    · have hkI0 : k.toInt = 0 := by rw [hk0]; decide
      fsteps_straight; refine hJ2p (1#64, ()) mB1 (hJ2 1#64 mB1 ⟨st1, vly2, hwf1,
        .refl st1, Or.inr rfl, fun _ => ?_, by simp only [↓reduceIte]; fperm hmB1u⟩)
      rw [hlogEq, hkI0, Rat.intCast_zero, CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]
      dsimp only [yR] at hvly2In; rw [hkI0, Int.neg_zero] at hvly2In; exact hvly2In
    fjoin_vars (inv := fun uk mB2 => mB1 = mB2); rotate_left
    · fbranch hkN hkNn
      · fsteps_straight; exact hJ (0#64 - k) mB1 rfl
      · fsteps_straight; exact hJ k mB1 rfl
    rintro rfl; exact log_add_klog2_wp hLog2 hMulSi hAdd hprec hmidPos hwf1 hvly2In (fperm% hmB1u)
      (fun ok2 mB hInv => hJ2p (ok2, ()) mB (hJ2 ok2 mB hInv))
  intro _ ok2 mB ⟨st2, vlyF, hwf2, hExt2, hok201, hvlyFIn, hmB⟩; dsimp only [Blocks.get_here]
  exact log_exit_wp hMagAdd hSetRnd hw hScr hwf2 (PoolState.Extends.trans hExt1 hExt2) hok201
    hdom hvlyFIn hlipLog hmB hQ
theorem arb_log_wp (Γ : Env)
    (hPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hGetMagLo : Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec) (hMagGeom : Γ.Has "mag_geom_series" magGeomSeriesSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hLog2 : Γ.Has "arb_const_log2" arbConstLog2FullSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbLogFullSpec xs m Q X → Func.wp Γ arb_log.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 26 := hprec _ rfl; change wp Γ Q X (logTopExpr ctx res x prec) m
  dsimp only [logTopExpr, eAdd, eJnzEq0, eRestRet, eC1, eC2r]
  obtain ⟨hrx, hmSlot0⟩ := arbUnaryPre_extract (fperm% hm)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack (fperm% hm)
  fsteps_straight; refine wp_load64 (v := poolPtr) (fperm% hmU) ?_; fsteps_straight
  refine wp_call_spec hPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, hrx, fperm% hmU, fun rc h01 h1iff hposSound => ?_⟩
  dsimp only; fbranch hnp hp
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, fperm% hmSlot0, fun m1 hm1 => by
        fsteps_straight
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => by cases h) (fperm% hm1)⟩
  have hrc1 : rc = 1#64 := h01.resolve_left hp; obtain ⟨bx, rfl, hradLt⟩ := h1iff.mp hrc1
  have hmidPos : 0 < bx.mid := ratLeLt bx.rad_nonneg hradLt
  refine wp_ctx_loads (fperm% hmU) ?_
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 48) (sz2 := 280) (n2 := 7#64) ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fperm% hm) ?_ ?_
  · decide
  · intro mF hmF; have hmS := (arbUnaryPre_extract (fperm% hmF)).2; fsteps_straight
    exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hmS)
  intro m2 _ _ _ h328Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 48#64
  dsimp only [logStage1Expr, eSext, eAdd, eIdx, eJnzNe0, eC1, eC3]
  have hm2M := arbTrans_region_to_magSlots_sep 3 (by decide) (fperm% hm2 : (region mw 48 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 7 (by decide) (fperm% hm2M : (region w 280 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack (fperm% hm2A)
  have hm1_16 : (1#64 : BitVec 64) * 16 = 16#64 := rfl
  have hm2_16 : (2#64 : BitVec 64) * 16 = 32#64 := rfl
  refine wp_join0 (fun m3 => ∃ vrprop : Option Rat, LogLip bx vrprop ∧
      (MagAt (mw + 32#64) vrprop ⋆ MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆
        ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
        ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbCtxPtrs ctx poolPtr st (scrPtr + 328#64) (scrCap - 328) ⋆
        ArbUnaryPre st res x (.ball bx) ⋆ R) m3) ?_ ?_; rotate_left
  · intro _ hJrp
    obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, ⟨Rm2, hm2Rm⟩⟩, _⟩ := arbUnaryPre_extract (fperm% hm2U)
    fsteps_straight; refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨some bx.rad, Rm2, hm2Rm, ?_⟩; dsimp only; fbranch hrz1 hrz0
    · have hrad0 : bx.rad = 0 := by
        by_cases h : bx.rad = 0; · exact h
        · simp only [Option.some.injEq, h, ↓reduceIte] at hrz1; exact absurd rfl hrz1
      fsteps_straight; rw [hm2_16]; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
      refine ⟨_, fperm% hm2A, fun m3 hm3 => by
        fsteps_straight; exact hJrp m3 ⟨some 0,
          fun _ h => log_rprop_lip (vmlo := none) (vrho := none) hmidPos (Or.inl ⟨hrad0, rfl⟩) h,
          fperm% hm3⟩⟩
    · have hradNz : bx.rad ≠ 0 := fun h => by
        simp only [h, ↓reduceIte] at hrz0; exact absurd hrz0 (by decide)
      fsteps_straight; refine wp_load64 (v := poolPtr) (fperm% hm2U) ?_; fsteps_straight
      refine wp_call_spec hGetMagLo ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .finite bx.mid, _, hwf, hrfx2, fperm% hm2U, fun vmlo m3a hmlo hm3a => ?_⟩
      dsimp only; have hmloNn := magWord_val_nonneg_opt (fperm% hm3a : (MagAt mw vmlo ⋆ _) m3a)
      obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx3a⟩, _⟩ := arbUnaryPre_extract (fperm% hm3a)
      fsteps_straight; rw [hm1_16]
      refine wp_mag_div_reads hMagDiv hrmx3a (MagReads.of_magAt (by fperm hm3a))
        (by fperm hm3a) fun vrho m3b hrho hm3b => ?_
      obtain ⟨rm, re, hwfr, hvalr, hldr0, hldr1⟩ := MagReads.load_pair
        (MagReads.of_magAt (fperm% hm3b : (MagAt (mw + 16#64) vrho ⋆ _) m3b))
      fsteps_straight; rw [hm2_16, hm1_16]
      refine wp_call_spec hMagGeom ?_; dsimp only [vals, Arg.val]
      refine ⟨rm, re, _, hldr0, hldr1, hwfr, fperm% hm3b, fun vrprop m3 hgeom hm3 => ?_⟩
      dsimp only; rw [hvalr] at hgeom
      have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hm3 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 328#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 328)) ⋆
          BiPool.At poolPtr st ⋆ region (scrPtr + 328#64) (scrCap - 328) ⋆ _) m3)
      fsep_apply [toMagL (p := mw), toMagL (p := mw + 16#64)] at hm3C
      fsteps_straight; exact hJrp m3 ⟨vrprop,
        fun qr hqr => log_rprop_lip hmidPos (Or.inr ⟨hradNz, hmlo, hmloNn, hrho, hgeom⟩) hqr,
        fperm% hm3C⟩
  intro _ m3 ⟨vrprop, hlipLog, hm3⟩
  dsimp only [Blocks.get_here, logStage2Expr, eSext, eAdd, eC2r]
  obtain ⟨_, _, _, hm3U⟩ := arbCtxPtrs_unpack (fperm% hm3)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, ⟨xm, xe, _, hwfX, hldx0, hldx1, _⟩, _⟩, _⟩ :=
    arbUnaryPre_extract (fperm% hm3U)
  obtain ⟨_, zx, hdx, _, helo, hehi, _⟩ := hwfX
  fsteps_straight; refine wp_load64 (v := poolPtr) (fperm% hm3U) ?_
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨xm, hldx0, ?_⟩
  refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, fperm% hm3U, ?_⟩; dsimp only
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨xe, hldx1, ?_⟩
  fsteps_straight; refine wp_load64 (v := poolPtr) (fperm% hm3U) ?_
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]; refine ⟨xm, hldx0, ?_⟩
  refine wp_call_spec hTop64 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, _, hwf, hdx, fperm% hm3U, fun top _ _ _ => ?_⟩; dsimp only
  have ⟨hk0Lo, hk0Hi, hk1Lo, hk1Hi⟩ :=
    atl_log_exp_bounds helo hehi (BigInt.Denotes.biLimbs_lt_max hdx)
  fjoin_vars (inv := fun k m4 => m3 = m4 ∧ -(2 ^ 60 : Int) ≤ k.toInt ∧ k.toInt ≤ 2 ^ 60)
  rotate_left
  · fbranch htopGt htopLe
    · fsteps_straight; exact hJ _ m3 ⟨rfl, hk1Lo, hk1Hi⟩
    · fsteps_straight; exact hJ _ m3 ⟨rfl, hk0Lo, hk0Hi⟩
  rintro ⟨rfl, hkLo, hkHi⟩
  exact log_stage34_wp ⟨hMagIsZero, hMagZero, hGetMagLo, hMagDiv, hMagGeom, hBitlen, hTop64,
    hArfSet, hMul2, hOne, hSub, hAdd, hDiv, hAtanhSmall, hLog2, hMulSi, hMagAdd, hSetRnd⟩
    rfl hprec hwf ⟨hcap58, hscrPos, hscrFit, h328Le⟩ (hposSound hrc1) hmidPos hkLo hkHi hlipLog
    hm3 hQ
end
end LeanQbe.T.Examples.Flint.Proofs
