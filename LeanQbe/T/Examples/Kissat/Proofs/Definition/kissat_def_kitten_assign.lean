/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_assign`
(`Proofs.Definition.kissat_def_kitten_assign`)

Proves `kissat_def_kitten_assign_wp` against `defKittenAssignSpec` and `defKittenAddTicksSpec`,
covering `D7b` level-0 learned unit clause creation and `DefK6Inv` preservation.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem k_dlt {a b : Nat} (h : decide (a < b) = true) : a < b := of_decide_eq_true h
private theorem k_dne {a b : Nat} (h : decide (a ≠ b) = true) : a ≠ b := of_decide_eq_true h
private theorem n_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_lt_mul2 {l nv mv : Nat} (hl : l < 2 * nv) (hnv : nv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hnv)
private theorem n_xor1_ne (l : Nat) : l ≠ l ^^^ 1 := fun h => by
  have ht := congrArg (·.testBit 0) h
  rw [Nat.testBit_xor, show (1 : Nat).testBit 0 = true from rfl, Bool.xor_true] at ht
  cases hb : l.testBit 0 <;> rw [hb] at ht <;> cases ht
private theorem n_sub_lt {a b b1 : Nat} (hlt : b < a) (hb1 : b1 = b + 1) : a - b1 < a - b :=
  hb1 ▸ Nat.sub_succ a b ▸ Nat.pred_lt (Nat.sub_ne_zero_of_lt hlt)
private theorem n_lt_u32 {a len : Nat} (ha : a < len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans ha (Nat.lt_trans hl (k_dlt rfl))
private theorem n_mul_lt_u32 (k : Nat) {mv : Nat} (hmv : mv ≤ 8192)
    (hk : decide (k * 8192 < 2 ^ 32) = true) : k * mv < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hmv) (of_decide_eq_true hk)
private theorem n_lt_u30 (k : Nat) {x mv : Nat} (hx : x < k * mv) (hmv : mv ≤ 8192)
    (hk : decide (k * 8192 ≤ 2 ^ 30) = true) : x < 2 ^ 30 :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.mul_le_mul_left k hmv) (of_decide_eq_true hk))
private theorem n_add1_lt_u32 {a b : Nat} (hab : a < b) (hb : b ≤ 65535) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.le_trans hab hb) (k_dlt rfl)
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_acap_u30 {mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hl : len < 2 ^ 30) : acap < 2 ^ 30 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left acap _) hfit) hl
private theorem k_hdr_lt_base {i a b : Nat} (hi : i < 4224) : i < 4224 + a + b :=
  Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
private theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (k_hdr_lt_base (of_decide_eq_true hi)) hfit
private theorem k_hdr_ne_ge {i j : Nat} (hi : decide (i < 4224) = true) (hj : 4224 ≤ j) : j ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hi) hj)
private theorem k_hdr_ne_add {i a : Nat} (hi : i < 4224) : i ≠ 4224 + a :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
private theorem k_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (k_hdr_lt_base hi)
private theorem k_hdr_ne_ar1 {i a b c : Nat} (hi : i < 4224) : i ≠ 4224 + a + b + c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_hdr_lt_base hi) (Nat.le_add_right _ _))
private theorem k_base_le {k1 k2 mv : Nat} (h : k1 ≤ k2) : 4224 + k1 * mv ≤ 4224 + k2 * mv :=
  Nat.add_le_add_left (Nat.mul_le_mul_right mv h) 4224
private theorem k_reg_lt_base' {k1 c1 k2 mv x : Nat} (hx : x < c1 * mv) (h : k1 + c1 ≤ k2) :
    4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv h
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg_lt_base' hx (of_decide_eq_true hk)) (Nat.le_add_right _ _)
private theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x := Nat.le_trans (k_base_le (of_decide_eq_true hk))
  (Nat.le_add_right _ _)
private theorem k_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_reg_lt_reg k c 47 hx hk) hfit
private theorem k_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit
private theorem k_ar2_lt_len {mv x y acap len : Nat} (hxy : x + y < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y < len :=
  Nat.add_assoc _ x y ▸ k_ar_lt_len hxy hfit
private theorem k_ar3_lt_len {mv x y z acap len : Nat} (hxyz : x + y + z < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y + z < len := by
  rw [Nat.add_assoc (4224 + 47 * mv), Nat.add_assoc (4224 + 47 * mv)]
  exact k_ar_lt_len (Nat.add_assoc x y z ▸ hxyz) hfit
private theorem k_reg_ne_lo (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (k_reg_lt_reg k1 c1 k2 hx hk)
private theorem k_reg_ne_hi (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k2 * mv + y ≠ 4224 + k1 * mv + x :=
  (k_reg_ne_lo k1 c1 k2 hx hk).symm
private theorem k_reg_ne_ar1 (k1 c1 : Nat) {mv x y z : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ 47) = true) : 4224 + k1 * mv + x ≠ 4224 + 47 * mv + y + z :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_reg k1 c1 47 hx hk) (Nat.le_add_right _ _))
private theorem k_reg0_lt_base {k2 mv x : Nat} (hx : x < mv) (h : 1 ≤ k2) :
    4224 + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base' (k1 := 0) (c1 := 1) (k2 := k2) (k_mul1 hx) h
  rwa [Nat.zero_mul, Nat.add_zero] at h1
private theorem k_reg0_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg0_lt_base hx (of_decide_eq_true hk)) (Nat.le_add_right _ _)
private theorem k_reg1_lt_base {k2 mv x : Nat} (hx : x < mv) (h : 2 ≤ k2) :
    4224 + mv + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base' (k1 := 1) (c1 := 1) (k2 := k2) (k_mul1 hx) h; rwa [Nat.one_mul] at h1
private theorem k_reg1_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg1_lt_base hx (of_decide_eq_true hk)) (Nat.le_add_right _ _)
private theorem k_ne_of_disj {idx k1 k2 a b mv x : Nat} (hlo : 4224 + k1 * mv ≤ idx)
    (hhi : idx < 4224 + k2 * mv) (hx : x < b * mv) (hd : k2 ≤ a ∨ a + b ≤ k1) :
    idx ≠ 4224 + a * mv + x :=
  hd.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi
      (Nat.le_trans (k_base_le h) (Nat.le_add_right _ _))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hx h) hlo))
private theorem k_disj_sub {k1 k2 a b lo hi : Nat} (h : k2 ≤ lo ∨ hi ≤ k1)
    (h1 : decide (lo ≤ a ∧ a + b ≤ hi) = true) : k2 ≤ a ∨ a + b ≤ k1 :=
  h.elim (fun hl => Or.inl (Nat.le_trans hl (of_decide_eq_true h1).1))
    (fun hr => Or.inr (Nat.le_trans (of_decide_eq_true h1).2 hr))
private theorem k_reg_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem dk6_off_add_lt_of_end {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend

/-! ## 1. Pure Scratch-Buffer Invariants & Preservation Helpers -/

private structure AssignPreKeep (scr0 : List (BitVec 32)) (mv lit te : BitVec 32)
    (scr : List (BitVec 32)) : Prop where
  len : scr.length = scr0.length
  pres : ∀ idx < scr0.length, idx ≠ 4224 + lit.toNat / 2 → idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
    idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) →
    idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat → scr[idx]? = scr0[idx]?
  v1 : scr[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 1#32
  v2 : scr[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32
  lv : scr[4224 + lit.toNat / 2]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32

private theorem pk_hdr {scr0 scr : List (BitVec 32)} {mv lit te : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hk : AssignPreKeep scr0 mv lit te scr) {i : Nat} (hi : i < 4224) : scr[i]? = scr0[i]? :=
  hk.pres i (Nat.lt_of_lt_of_le (k_hdr_lt_base hi) hfit)
    (k_hdr_ne_add hi) (k_hdr_ne_reg hi) (k_hdr_ne_reg hi) (k_hdr_lt_base hi)

private theorem pk_range {scr0 scr : List (BitVec 32)} {mv lit te : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hlit : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr)
    (k1 k2 : Nat) {idx : Nat} (hlo : 4224 + k1 * mv.toNat ≤ idx) (hhi : idx < 4224 + k2 * mv.toNat)
    (hd : decide (1 ≤ k1 ∧ k2 ≤ 47 ∧ (k2 ≤ 9 ∨ 11 ≤ k1)) = true) : scr[idx]? = scr0[idx]? := by
  rcases of_decide_eq_true hd with ⟨h1, h47, h9⟩
  have hlt47 := Nat.lt_of_lt_of_le hhi (k_base_le h47)
  exact hk.pres idx (Nat.lt_of_lt_of_le hlt47 (Nat.le_trans (Nat.le_add_right _ _) hfit))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg0_lt_base (n_div2_lt hlit) h1) hlo))
    (k_ne_of_disj hlo hhi hlit h9) (k_ne_of_disj hlo hhi (fa1_nat_xor1_lt hlit) h9)
    (Nat.lt_of_lt_of_le hlt47 (Nat.le_add_right _ _))

private theorem pk_reg {scr0 scr : List (BitVec 32)} {mv lit te : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hlit : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr)
    (k c : Nat) {x : Nat} (hx : x < c * mv.toNat)
    (hd : decide (1 ≤ k ∧ k + c ≤ 47 ∧ (k + c ≤ 9 ∨ 11 ≤ k)) = true) :
    scr[4224 + k * mv.toNat + x]? = scr0[4224 + k * mv.toNat + x]? :=
  pk_range hfit hlit hk k (k + c) (Nat.le_add_right _ _) (k_reg_lt_base' hx (Nat.le_refl _)) hd

private theorem pk_ar {scr0 scr : List (BitVec 32)} {mv lit te : BitVec 32}
    (hlit : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr)
    {x : Nat} (hi : 4224 + 47 * mv.toNat + x < scr0.length)
    (hx : x < (scr0[fkhAlen]?.getD 0#32).toNat) :
    scr[4224 + 47 * mv.toNat + x]? = scr0[4224 + 47 * mv.toNat + x]? :=
  hk.pres _ hi (Nat.ne_of_gt (k_reg0_lt_reg 47 (n_div2_lt hlit) rfl))
    (k_reg_ne_hi 9 2 47 hlit rfl) (k_reg_ne_hi 9 2 47 (fa1_nat_xor1_lt hlit) rfl)
    (Nat.add_lt_add_left hx _)

private structure AssignMid (scr0 : List (BitVec 32)) (mv lit rsn0 rsn' : BitVec 32)
    (scr : List (BitVec 32)) : Prop where
  buf : FidK6BufOk scr
  frame : DefK6AssignFrame scr0 scr
  nunits_le : (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr[fkhNunits]?.getD 0#32).toNat
  te_eq : scr[fkhTrlEnd]? = scr0[fkhTrlEnd]?
  v1 : scr[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 1#32
  v2 : scr[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32
  lv : scr[4224 + lit.toNat / 2]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32
  vals_oth : ∀ l < 2 * mv.toNat, l ≠ lit.toNat → l ≠ lit.toNat ^^^ 1 →
    scr[4224 + 9 * mv.toNat + l]? = scr0[4224 + 9 * mv.toNat + l]?
  sem : DefK6AssignPre scr0 lit rsn0 → ∃ scr_cl : List (BitVec 32),
    FidK6BufOk scr_cl ∧ DefK6AssignPre scr_cl lit rsn' ∧ scr_cl.length = scr.length ∧
    ∀ idx < scr.length, idx ≠ 4224 + lit.toNat / 2 → idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
      idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) → scr[idx]? = scr_cl[idx]?

private noncomputable def assignRestore (scr0 scr : List (BitVec 32)) (mv lit : BitVec 32) :
    List (BitVec 32) :=
  ((scr.set (4224 + lit.toNat / 2) (scr0[4224 + lit.toNat / 2]?.getD 0#32)).set
    (4224 + 9 * mv.toNat + lit.toNat) (scr0[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32)).set
    (4224 + 9 * mv.toNat + (lit.toNat ^^^ 1))
    (scr0[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32)

private theorem assignRestore_len {scr0 scr : List (BitVec 32)} {mv lit : BitVec 32} :
    (assignRestore scr0 scr mv lit).length = scr.length := by simp [assignRestore]

private theorem assignRestore_ne {scr0 scr : List (BitVec 32)} {mv lit : BitVec 32} {idx : Nat}
    (h1 : idx ≠ 4224 + lit.toNat / 2) (h2 : idx ≠ 4224 + 9 * mv.toNat + lit.toNat)
    (h3 : idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)) :
    (assignRestore scr0 scr mv lit)[idx]? = scr[idx]? := by
  dsimp only [assignRestore]
  rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]

private theorem assignRestore_eq_or {scr0 scr : List (BitVec 32)} {mv lit : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hlen : scr.length = scr0.length) {idx : Nat}
    (hoth : idx ≠ 4224 + lit.toNat / 2 → idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
      idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) → scr[idx]? = scr0[idx]?) :
    (assignRestore scr0 scr mv lit)[idx]? = scr0[idx]? := by
  have hdv := n_div2_lt hlit_lt
  by_cases h3 : idx = 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)
  · subst h3; dsimp only [assignRestore]
    have hlt := k_reg_lt_len 9 2 (fa1_nat_xor1_lt hlit_lt) hfit rfl
    rw [List.getElem?_set_self (by rw [List.length_set, List.length_set, hlen]; exact hlt),
      List.getElem?_eq_getElem hlt, Option.getD_some]
  · by_cases h2 : idx = 4224 + 9 * mv.toNat + lit.toNat
    · subst h2; dsimp only [assignRestore]
      have hlt := k_reg_lt_len 9 2 hlit_lt hfit rfl
      rw [List.getElem?_set_ne (k_reg_same_ne (n_xor1_ne _).symm),
        List.getElem?_set_self (by rw [List.length_set, hlen]; exact hlt),
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · by_cases h1 : idx = 4224 + lit.toNat / 2
      · subst h1; dsimp only [assignRestore]
        have hlt := Nat.lt_of_lt_of_le (k_reg0_lt_reg 47 hdv rfl) hfit
        rw [List.getElem?_set_ne (Nat.ne_of_gt (k_reg0_lt_reg 9 hdv rfl)),
          List.getElem?_set_ne (Nat.ne_of_gt (k_reg0_lt_reg 9 hdv rfl)),
          List.getElem?_set_self (hlen ▸ hlt), List.getElem?_eq_getElem hlt, Option.getD_some]
      · rw [assignRestore_ne h1 h2 h3]; exact hoth h1 h2 h3

private theorem assignMid_of_preKeep {scr0 scr : List (BitVec 32)} {mv lit rsn0 te : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr) :
    AssignMid scr0 mv lit rsn0 rsn0 scr := by
  have hfit := fidK6BufOk_fit hok; have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hfit hnc_le
  have hcl0 : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv_eq]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨pk_reg hfit hlit_lt hk 29 4 hc4 rfl, pk_reg hfit hlit_lt hk 33 4 hc4 rfl,
      pk_reg hfit hlit_lt hk 37 4 hc4 rfl⟩
  refine ⟨fidK6BufOk_of_pres hok hk.len (pk_hdr hfit hk (k_dlt rfl)) (pk_hdr hfit hk (k_dlt rfl))
      (pk_hdr hfit hk (k_dlt rfl)) (pk_hdr hfit hk (k_dlt rfl)) fun c hc =>
        ⟨(hcl0 c hc).1, by rw [(hcl0 c hc).2.1], by rw [(hcl0 c hc).2.1], (hcl0 c hc).2.2⟩,
    ⟨hk.len, fun _ hlt _ _ _ _ _ _ => pk_hdr hfit hk hlt,
      by rw [pk_hdr hfit hk (k_dlt rfl)]; exact Nat.le_refl _,
      by rw [pk_hdr hfit hk (k_dlt rfl)]; exact Nat.le_refl _,
      fun _ _ h1 h2 => pk_range hfit hlit_lt hk 2 5 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => pk_range hfit hlit_lt hk 7 9 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => pk_range hfit hlit_lt hk 11 29 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => pk_range hfit hlit_lt hk 43 47 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl, hcl0,
      fun k hk' => by
        rw [hmv_eq]; exact pk_ar hlit_lt hk (k_ar_lt_len (Nat.lt_of_lt_of_le hk' hal_le) hfit) hk'⟩,
    by rw [pk_hdr hfit hk (k_dlt rfl)]; exact Nat.le_refl _, pk_hdr hfit hk (k_dlt rfl),
    hk.v1, hk.v2, hk.lv, fun l hl h1 h2 => hk.pres _ (k_reg_lt_len 9 2 hl hfit rfl)
      (Nat.ne_of_gt (k_reg0_lt_reg 9 (n_div2_lt hlit_lt) rfl))
      (k_reg_same_ne h1) (k_reg_same_ne h2) (k_reg_lt_reg 9 2 47 hl rfl), fun hpre => ?_⟩
  let scr_cl := assignRestore scr0 scr mv lit
  have hrest_eq : ∀ idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat,
      scr_cl[idx]? = scr0[idx]? := fun idx hi => assignRestore_eq_or hfit hlit_lt hk.len
    fun h1 h2 h3 => hk.pres idx (Nat.lt_of_lt_of_le hi
      (Nat.le_trans (Nat.add_le_add_left hal_le _) hfit)) h1 h2 h3 hi
  have hr_hdr : ∀ (i : Nat), decide (i < 4224) = true → scr_cl[i]? = scr0[i]? := fun i hi =>
    hrest_eq i (k_hdr_lt_base (of_decide_eq_true hi))
  have hr_reg : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (k + c ≤ 47) = true →
      scr_cl[4224 + k * mv.toNat + x]? = scr0[4224 + k * mv.toNat + x]? := fun k c _ hx hkc =>
    hrest_eq _ (k_reg_lt_reg k c 47 hx hkc)
  have hcl_len : scr_cl.length = scr0.length := by rw [assignRestore_len, hk.len]
  have hcl_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr_cl[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr_cl[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr_cl[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv_eq]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨hr_reg 29 4 hc4 rfl, hr_reg 33 4 hc4 rfl, hr_reg 37 4 hc4 rfl⟩
  have hbuf_cl := fidK6BufOk_of_pres hok hcl_len (hr_hdr fkhMaxV rfl) (hr_hdr fkhNc rfl)
    (hr_hdr fkhAlen rfl) (hr_hdr fkhAcap rfl) fun c hc =>
      ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1], (hcl_eq c hc).2.2⟩
  have har_eq : ∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
      scr_cl[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr0[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk' => by
    rw [hmv_eq]; exact hrest_eq _ (Nat.add_lt_add_left hk' _)
  have hsz_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr_cl c = dk6Sz scr0 c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hr_hdr fkhMaxV rfl, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr0 c,
      dk6Lit scr_cl c k = dk6Lit scr0 c k := fun c hc k hk' => by
    have hka := dk6_off_add_lt_of_end (hpre.1.2.2.1 c hc).1 hk'
    dsimp only [dk6Lit, dk6Off]; rw [hr_hdr fkhMaxV rfl, (hcl_eq c hc).1]
    rw [Nat.add_assoc _ (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat k]
    exact congrArg (fun x => (x.getD 0#32).toNat) (har_eq _ hka)
  have hnv_le := hpre.1.1; rw [hmv_eq] at hnv_le; have hte_le := hpre.2.2.2.2.1.1
  have hmv_cl_eq : scr_cl[fkhMaxV]?.getD 0#32 = mv := by rw [hr_hdr fkhMaxV rfl, hmv_eq]
  rcases hpre.2.2.1 with ⟨chs, hch⟩
  have hpre_cl : DefK6AssignPre scr_cl lit rsn0 := by
    refine ⟨dk6_clauses_congr (hr_hdr fkhMaxV rfl) (hr_hdr fkhNv rfl) (hr_hdr fkhNc rfl)
        (hr_hdr fkhOrigNc rfl) (hr_hdr fkhAlen rfl) hcl_eq har_eq hpre.1,
      dk6_units_congr (hr_hdr fkhMaxV rfl) (by rw [hr_hdr fkhNc rfl]; exact Nat.le_refl _)
        (hr_hdr fkhNunits rfl)
        (fun ui hui => by
          rw [hmv_eq]; exact hr_reg 41 2 (Nat.lt_of_lt_of_le hui (hmv_eq ▸ hpre.2.1.1)) rfl)
        (fun c hc => by rw [(hcl_eq c hc).2.1]) hpre.2.1,
      ⟨chs, dk6_watches_congr (hr_hdr fkhMaxV rfl) (hr_hdr fkhNv rfl)
        (by rw [hr_hdr fkhNc rfl]; exact Nat.le_refl _)
        (fun l hl => by
          rw [hmv_eq]; have hl2 := n_lt_mul2 hl hnv_le
          exact ⟨hr_reg 11 2 hl2 rfl, hr_reg 45 2 hl2 rfl⟩)
        (fun w hw' => by
          rw [hmv_eq]
          have hw8 : w < 8 * mv.toNat := Nat.lt_of_lt_of_le hw'
            (Nat.le_trans (Nat.mul_le_mul_left 2 hnc_le)
              (by rw [← Nat.mul_assoc]; exact Nat.le_refl _))
          exact ⟨hr_reg 13 8 hw8 rfl, hr_reg 21 8 hw8 rfl⟩)
        (fun c hc => ⟨hsz_eq c hc, fun h2 =>
          ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le (k_dlt rfl) h2),
           hlit_eq c hc 1 (Nat.lt_of_lt_of_le (k_dlt rfl) h2)⟩⟩) hch⟩,
      dk6_flagsClean_congr (hr_hdr fkhMaxV rfl) (hr_hdr fkhNv rfl)
        (fun v hv => by rw [hmv_eq, hr_reg 6 1 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl])
        hpre.2.2.2.1,
      dk6_trail_congr (hr_hdr fkhMaxV rfl) (hr_hdr fkhNv rfl)
        (by rw [hr_hdr fkhNc rfl]; exact Nat.le_refl _)
        (hr_hdr fkhLvl rfl) (hr_hdr fkhTrlEnd rfl) (hr_hdr fkhIncons rfl)
        (fun v hv => by
          rw [hmv_eq]; have hvm := Nat.lt_of_lt_of_le hv hnv_le
          exact ⟨hrest_eq _ (k_reg0_lt_reg 47 hvm rfl), hrest_eq _ (k_reg1_lt_reg 47 hvm rfl)⟩)
        (fun i hi => by
          rw [hmv_eq]
          exact hr_reg 5 1 (k_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans hte_le hnv_le))) rfl)
        (fun l hl => by rw [hmv_eq]; exact hr_reg 9 2 (n_lt_mul2 hl hnv_le) rfl)
        (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩, fun l hlm =>
          Exists.elim hlm fun m hm =>
            ⟨m, by rw [hsz_eq c hc]; exact hm.1, by rw [hlit_eq c hc m hm.1]; exact hm.2⟩⟩)
        hpre.2.2.2.2.1,
      by rw [hr_hdr fkhNv rfl]; exact hpre.2.2.2.2.2.1,
      by rw [hmv_cl_eq, hr_reg 9 2 hlit_lt rfl]; simpa only [hmv_eq] using hpre.2.2.2.2.2.2.1, ?_⟩
    rcases hpre.2.2.2.2.2.2.2 with ⟨hinv, hpos, hall⟩ | ⟨hne, hrlt, ⟨k0, hk0, hlk0⟩, hoth⟩
    · refine Or.inl ⟨hinv, by rw [hr_hdr fkhLvl rfl]; exact hpos, fun i hi => ?_⟩
      rw [hr_hdr fkhTrlEnd rfl] at hi
      have him := Nat.lt_of_lt_of_le hi (Nat.le_trans hte_le hnv_le)
      rw [hmv_cl_eq, hr_hdr fkhLvl rfl, hr_reg 5 1 (k_mul1 him) rfl]
      have hli := (hpre.2.2.2.2.1.2.2.2.2.2.1 i hi).1; rw [hmv_eq] at hli
      rw [hrest_eq _ (k_reg0_lt_reg 47 (n_div2_lt (n_lt_mul2 hli hnv_le)) rfl)]
      simpa only [hmv_eq] using hall i hi
    · refine Or.inr ⟨hne, by rw [hr_hdr fkhNc rfl]; exact hrlt,
        ⟨k0, by rw [hsz_eq _ hrlt]; exact hk0, by rw [hlit_eq _ hrlt k0 hk0]; exact hlk0⟩,
        fun k hk' hne' => ?_⟩
      rw [hsz_eq _ hrlt] at hk'; rw [hlit_eq _ hrlt k hk'] at hne' ⊢
      rcases hoth k hk' hne' with ⟨j, hj, hj_eq⟩
      refine ⟨j, by rw [hr_hdr fkhTrlEnd rfl]; exact hj, ?_⟩
      rw [hmv_cl_eq, hr_reg 5 1 (k_mul1 (Nat.lt_of_lt_of_le hj (Nat.le_trans hte_le hnv_le))) rfl]
      simpa only [hmv_eq] using hj_eq
  exact ⟨scr_cl, hbuf_cl, hpre_cl, assignRestore_len, fun _ _ h1 h2 h3 =>
    (assignRestore_ne h1 h2 h3).symm⟩

private theorem assign_commit_finish {scr0 scrm scr' : List (BitVec 32)}
    {mv lit rsn0 rsn' te : BitVec 32} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hte_eq : scr0[fkhTrlEnd]?.getD 0#32 = te) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hte_lt : te.toNat < mv.toNat)
    (hmid : AssignMid scr0 mv lit rsn0 rsn' scrm) (hlen : scr'.length = scrm.length)
    (hpres : ∀ idx < scrm.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      idx ≠ 4224 + mv.toNat + lit.toNat / 2 → idx ≠ 4224 + 5 * mv.toNat + te.toNat →
      idx ≠ 4224 + 6 * mv.toNat + lit.toNat / 2 → scr'[idx]? = scrm[idx]?)
    (hrs : scr'[4224 + mv.toNat + lit.toNat / 2]? = some rsn')
    (htr_w : scr'[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit)
    (hte' : scr'[fkhTrlEnd]?.getD 0#32 = te + 1#32)
    (hfl2 : (scr'[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32) =
      (scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) :
    FidK6BufOk scr' ∧ DefK6AssignFrame scr0 scr' ∧
    (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat ∧
    (DefK6AssignPre scr0 lit rsn0 → DefK6Inv scr' ∧
      ∀ l < 2 * (scr0[fkhNv]?.getD 0#32).toNat,
        scr0[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
        scr'[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]? =
          scr0[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]?) := by
  have hfit := fidK6BufOk_fit hok; have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hfit hnc_le; have hdv := n_div2_lt hlit_lt
  have hfr := hmid.frame; have hlen_m := hfr.1; have hbuf_m := hmid.buf
  have hmv_m' : scrm[fkhMaxV]?.getD 0#32 = mv := by
    rw [hfr.2.1 fkhMaxV (k_dlt rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
      (k_dne rfl), hmv_eq]
  have hnc_m_le : (scrm[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := hmv_m' ▸ hbuf_m.2.2.2.2.1
  have hfit_m : 4224 + 47 * mv.toNat + (scrm[fkhAcap]?.getD 0#32).toNat ≤ scrm.length :=
    hmv_m' ▸ fidK6BufOk_fit hbuf_m
  have hpr_hdr : ∀ idx < 4224, idx ≠ fkhTrlEnd → idx ≠ fkhUnass → scr'[idx]? = scrm[idx]? :=
    fun idx hlt h1 h2 => hpres idx (Nat.lt_of_lt_of_le (k_hdr_lt_base hlt) hfit_m) h1 h2
      (k_hdr_ne_reg hlt) (k_hdr_ne_reg hlt) (k_hdr_ne_reg hlt)
  have hpr_hi : ∀ idx, 4224 + 7 * mv.toNat ≤ idx → idx < scrm.length → scr'[idx]? = scrm[idx]? :=
    fun idx h1 h2 => hpres idx h2 (k_hdr_ne_ge rfl (Nat.le_trans (Nat.le_add_right _ _) h1))
      (k_hdr_ne_ge rfl (Nat.le_trans (Nat.le_add_right _ _) h1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg1_lt_base hdv (of_decide_eq_true rfl)) h1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' (k_mul1 hte_lt) (of_decide_eq_true rfl))
        h1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' (k_mul1 hdv) (of_decide_eq_true rfl)) h1))
  have hbuf' : FidK6BufOk scr' := fidK6BufOk_of_pres hbuf_m hlen
    (hpr_hdr fkhMaxV (k_dlt rfl) (k_dne rfl) (k_dne rfl))
    (hpr_hdr fkhNc (k_dlt rfl) (k_dne rfl) (k_dne rfl))
    (hpr_hdr fkhAlen (k_dlt rfl) (k_dne rfl) (k_dne rfl))
    (hpr_hdr fkhAcap (k_dlt rfl) (k_dne rfl) (k_dne rfl)) fun c hc => by
      rw [hmv_m']; have hc4 := Nat.lt_of_lt_of_le hc hnc_m_le
      exact ⟨hpr_hi _ (k_reg_ge_base 7 29 rfl) (k_reg_lt_len 29 4 hc4 hfit_m rfl),
        by rw [hpr_hi _ (k_reg_ge_base 7 33 rfl) (k_reg_lt_len 33 4 hc4 hfit_m rfl)],
        by rw [hpr_hi _ (k_reg_ge_base 7 33 rfl) (k_reg_lt_len 33 4 hc4 hfit_m rfl)],
        hpr_hi _ (k_reg_ge_base 7 37 rfl) (k_reg_lt_len 37 4 hc4 hfit_m rfl)⟩
  have hfr' : DefK6AssignFrame scr0 scr' :=
    ⟨hlen.trans hlen_m, fun idx hlt h1 h2 h3 h4 h5 h6 =>
        (hpr_hdr idx hlt h2 h3).trans (hfr.2.1 idx hlt h1 h2 h3 h4 h5 h6),
      by rw [hpr_hdr fkhNc (k_dlt rfl) (k_dne rfl) (k_dne rfl)]; exact hfr.2.2.1,
      by rw [hpr_hdr fkhAlen (k_dlt rfl) (k_dne rfl) (k_dne rfl)]; exact hfr.2.2.2.1,
      fun idx hi h1 h2 => by
        rw [hmv_eq] at h1 h2
        rw [hpres idx (hlen_m ▸ hi) (k_hdr_ne_ge rfl (Nat.le_trans (Nat.le_add_right _ _) h1))
          (k_hdr_ne_ge rfl (Nat.le_trans (Nat.le_add_right _ _) h1))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg1_lt_base hdv (Nat.le_refl _)) h1))
          (k_ne_of_disj h1 h2 (k_mul1 hte_lt) (Or.inl (Nat.le_refl _)))
          (k_ne_of_disj h1 h2 (k_mul1 hdv) (Or.inl (of_decide_eq_true rfl)))]
        exact hfr.2.2.2.2.1 idx hi (hmv_eq.symm ▸ h1) (hmv_eq.symm ▸ h2),
      fun idx hi h1 h2 => (hpr_hi idx (hmv_eq ▸ h1) (hlen_m ▸ hi)).trans
        (hfr.2.2.2.2.2.1 idx hi h1 h2),
      fun idx hi h1 h2 => (hpr_hi idx (Nat.le_trans (k_base_le (of_decide_eq_true rfl))
        (hmv_eq ▸ h1)) (hlen_m ▸ hi)).trans (hfr.2.2.2.2.2.2.1 idx hi h1 h2),
      fun idx hi h1 h2 => (hpr_hi idx (Nat.le_trans (k_base_le (of_decide_eq_true rfl))
        (hmv_eq ▸ h1)) (hlen_m ▸ hi)).trans (hfr.2.2.2.2.2.2.2.1 idx hi h1 h2),
      fun c hc => by
        rw [hmv_eq]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
        rw [hpr_hi _ (k_reg_ge_base 7 29 rfl) (hlen_m ▸ k_reg_lt_len 29 4 hc4 hfit rfl),
          hpr_hi _ (k_reg_ge_base 7 33 rfl) (hlen_m ▸ k_reg_lt_len 33 4 hc4 hfit rfl),
          hpr_hi _ (k_reg_ge_base 7 37 rfl) (hlen_m ▸ k_reg_lt_len 37 4 hc4 hfit rfl)]
        simpa only [hmv_eq] using hfr.2.2.2.2.2.2.2.2.1 c hc,
      fun k hk => by
        rw [hmv_eq, hpr_hi _ (k_reg_ge_base 7 47 rfl)
          (hlen_m ▸ k_ar_lt_len (Nat.lt_of_lt_of_le hk hal_le) hfit)]
        simpa only [hmv_eq] using hfr.2.2.2.2.2.2.2.2.2 k hk⟩
  refine ⟨hbuf', hfr',
    by rw [hpr_hdr fkhNunits (k_dlt rfl) (k_dne rfl) (k_dne rfl)]; exact hmid.nunits_le,
    fun hpre => ?_⟩
  rcases hmid.sem hpre with ⟨scr_cl, hbuf_cl, hpre_cl, hlen_cl, hcl_eq⟩
  have hcl_hdr : ∀ (i : Nat), decide (i < 4224) = true → scrm[i]? = scr_cl[i]? := fun i hi =>
    hcl_eq i (k_hdr_lt hfit_m hi) (k_hdr_ne_add (of_decide_eq_true hi))
      (k_hdr_ne_reg (of_decide_eq_true hi)) (k_hdr_ne_reg (of_decide_eq_true hi))
  have hmv_cl : scr_cl[fkhMaxV]?.getD 0#32 = mv := by rw [← hcl_hdr fkhMaxV rfl, hmv_m']
  have hlvl_cl : scr_cl[fkhLvl]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32 := by
    rw [← hcl_hdr fkhLvl rfl, hfr.2.1 fkhLvl (k_dlt rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
      (k_dne rfl) (k_dne rfl) (k_dne rfl)]
  have hte_cl : scr_cl[fkhTrlEnd]?.getD 0#32 = te := by
    rw [← hcl_hdr fkhTrlEnd rfl, hmid.te_eq, hte_eq]
  refine ⟨dk6_assign_commit_ok hbuf_cl hpre_cl (hlen.trans hlen_cl.symm)
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 => by
      rw [hmv_cl] at h4 h5 h6 h7 h8; rw [hte_cl] at h5
      rw [hpres idx (hlen_cl ▸ hi) h1 h2 h4 h5 h6, hcl_eq idx (hlen_cl ▸ hi) h3 h7 h8])
    (by rw [hmv_cl, hpr_hi _ (k_reg_ge_base 7 9 rfl) (k_reg_lt_len 9 2 hlit_lt hfit_m rfl)]
        exact hmid.v1)
    (by rw [hmv_cl, hpr_hi _ (k_reg_ge_base 7 9 rfl)
          (k_reg_lt_len 9 2 (fa1_nat_xor1_lt hlit_lt) hfit_m rfl)]; exact hmid.v2)
    (by rw [hlvl_cl, hpres _ (Nat.lt_of_lt_of_le (k_reg0_lt_reg 47 hdv rfl) hfit_m)
          (k_hdr_ne_add (k_dlt rfl)).symm (k_hdr_ne_add (k_dlt rfl)).symm
          (Nat.ne_of_lt (Nat.one_mul mv.toNat ▸ k_reg0_lt_reg 1 hdv rfl))
          (Nat.ne_of_lt (k_reg0_lt_reg 5 hdv rfl)) (Nat.ne_of_lt (k_reg0_lt_reg 6 hdv rfl))]
        exact hmid.lv)
    (by rw [hmv_cl]; exact hrs) (by rw [hmv_cl, hte_cl]; exact htr_w) (by rw [hte_cl]; exact hte')
    (by rw [hmv_cl, hfl2, hcl_eq _ (k_reg_lt_len 6 1 (k_mul1 hdv) hfit_m rfl)
          (Nat.ne_of_gt (k_reg0_lt_reg 6 hdv rfl)) (k_reg_ne_lo 6 1 9 (k_mul1 hdv) rfl)
          (k_reg_ne_lo 6 1 9 (k_mul1 hdv) rfl)]), fun l hl hnz => ?_⟩
  have hnv_le := hpre.1.1; rw [hmv_eq] at hnv_le hnz ⊢
  have hlit_un := hpre.2.2.2.2.2.2.1; rw [hmv_eq] at hlit_un
  have hne1 : l ≠ lit.toNat := fun heq => hnz (heq ▸ hlit_un)
  have hne2 : l ≠ lit.toNat ^^^ 1 := fun heq => by
    have htr0 := hpre.2.2.2.2.1; have hlit_nv := hpre.2.2.2.2.2.1
    have hcases := htr0.2.2.1 (lit.toNat ^^^ 1) (fa1_nat_xor1_lt hlit_nv)
    have hiff1 := htr0.2.2.2.1 (lit.toNat ^^^ 1) (fa1_nat_xor1_lt hlit_nv)
    have hiff2 := htr0.2.2.2.1 lit.toNat hlit_nv
    rw [hmv_eq] at hcases; rw [hmv_eq, fa1_nat_xor1_inv, hlit_un] at hiff1
    rw [hmv_eq, hlit_un] at hiff2; rw [heq] at hnz
    rcases hcases with h0 | h1 | h2
    · exact hnz h0
    · exact absurd (hiff1.mp h1) (by decide)
    · exact absurd (hiff2.mpr h2) (by decide)
  have hl2 := n_lt_mul2 hl hnv_le
  rw [hpr_hi (4224 + 9 * mv.toNat + l) (k_reg_ge_base 7 9 rfl) (k_reg_lt_len 9 2 hl2 hfit_m rfl)]
  exact hmid.vals_oth l hl2 hne1 hne2

private structure D7bLoopInv (scr0 : List (BitVec 32))
    (mv lit te rsn_cid roff off nc rsz nant j : BitVec 32)
    (all_u : Bool) (scr : List (BitVec 32)) : Prop where
  pre : AssignPreKeep scr0 mv lit te scr
  nant_lo : 1 ≤ nant.toNat
  nant_hi : nant.toNat ≤ rsz.toNat
  j_le : j.toNat ≤ rsz.toNat
  ant_lt : ∀ k, 1 ≤ k → k < nant.toNat →
    (scr[4224 + 47 * mv.toNat + off.toNat + 1 + k]?.getD 0#32).toNat < nc.toNat
  cov : DefK6ClausesOk scr0 → all_u = true → ∀ k < j.toNat,
    let ol := scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32
    ol ≠ lit → ol.toNat / 2 < mv.toNat ∧
    let orsn := scr0[4224 + mv.toNat + ol.toNat / 2]?.getD 0#32
    orsn.toNat < nc.toNat ∧
    (scr0[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1 ∧
    ∃ m, 1 ≤ m ∧ m < nant.toNat ∧
      scr[4224 + 47 * mv.toNat + off.toNat + 1 + m]?.getD 0#32 = orsn

private theorem d7b_loop_step_skip {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32} {all_u : Bool}
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl)
    (hj_lt : j.toNat < rsz.toNat) (hrsz_le : rsz.toNat ≤ 65535)
    (heq : DefK6ClausesOk scr0 →
      scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32 = lit) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant (j + 1#32) all_u scrl := by
  have hj1 := scr_bv32_add1 (n_add1_lt_u32 hj_lt hrsz_le)
  refine ⟨hinv.pre, hinv.nant_lo, hinv.nant_hi, hj1 ▸ hj_lt, hinv.ant_lt,
    fun hcl hau k hk hne => ?_⟩
  by_cases hkj : k < j.toNat
  · exact hinv.cov hcl hau k hkj hne
  · have hkeq := n_eq_of_lt_succ (hj1 ▸ hk) hkj; subst hkeq; exact absurd (heq hcl) hne

private theorem d7b_loop_step_push {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j orsn : BitVec 32} {all_u : Bool}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192) (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hrsz_le : rsz.toNat ≤ 65535)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl)
    (hj_lt : j.toNat < rsz.toNat) (hnant_lt : nant.toNat < rsz.toNat)
    (horsn_lt : orsn.toNat < nc.toNat)
    (hsem : DefK6ClausesOk scr0 →
      (scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32).toNat / 2 < mv.toNat ∧
      orsn = scr0[4224 + mv.toNat +
        (scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 ∧
      (scr0[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz (nant + 1#32) (j + 1#32) all_u
      (scrl.set (4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat) orsn) := by
  have hj1 := scr_bv32_add1 (n_add1_lt_u32 hj_lt hrsz_le)
  have hn1 := scr_bv32_add1 (n_add1_lt_u32 hnant_lt hrsz_le); have hll := hinv.pre.len
  have hdst_lt := k_ar3_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnant_lt _) hoff_fit) hfit
  have hge_ar : 4224 + 47 * mv.toNat + off.toNat ≤
      4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  refine ⟨⟨by rw [List.length_set, hll], fun idx hi h1 h2 h3 h4 => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (hoff_eq ▸ h4) hge_ar))]
      exact hinv.pre.pres idx hi h1 h2 h3 h4,
    by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (k_reg_lt_reg 9 2 47 hlit_lt rfl) hge_ar))]; exact hinv.pre.v1,
    by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (k_reg_lt_reg 9 2 47 (fa1_nat_xor1_lt hlit_lt) rfl) hge_ar))]; exact hinv.pre.v2,
    by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (k_reg0_lt_reg 47 (n_div2_lt hlit_lt) rfl) hge_ar))]; exact hinv.pre.lv⟩,
    hn1 ▸ Nat.le_trans hinv.nant_lo (Nat.le_succ _), hn1 ▸ hnant_lt, hj1 ▸ hj_lt,
    fun k hk1 hk2 => ?_, fun hcl hau k hk hne => ?_⟩
  · by_cases hkn : k < nant.toNat
    · rw [List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hkn))]; exact hinv.ant_lt k hk1 hkn
    · have hkeq := n_eq_of_lt_succ (hn1 ▸ hk2) hkn; subst hkeq
      rw [List.getElem?_set_self (hll ▸ hdst_lt)]; exact horsn_lt
  · by_cases hkj : k < j.toNat
    · rcases hinv.cov hcl hau k hkj hne with ⟨h1, h2, h3, m, hm1, hm2, hmeq⟩
      exact ⟨h1, h2, h3, m, hm1, hn1 ▸ Nat.lt_trans hm2 (Nat.lt_succ_self _),
        by rw [List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hm2))]; exact hmeq⟩
    · have hkeq := n_eq_of_lt_succ (hj1 ▸ hk) hkj; subst hkeq
      rcases hsem hcl with ⟨hov_lt, horsn_eq, horsn_sz⟩
      exact ⟨hov_lt, horsn_eq ▸ horsn_lt, horsn_eq ▸ horsn_sz, nant.toNat, hinv.nant_lo,
        hn1 ▸ Nat.lt_succ_self _, by rw [List.getElem?_set_self (hll ▸ hdst_lt), Option.getD_some,
          horsn_eq]⟩

private theorem d7b_loop_step_fail {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32} {all_u : Bool}
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j false scrl :=
  ⟨hinv.pre, hinv.nant_lo, hinv.nant_hi, hinv.j_le, hinv.ant_lt, fun _ h => by cases h⟩

private theorem assign_d7b_commit_ok {scr0 scrl scr1 : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hlvl0 : scr0[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32) (hnc_eq : nc = scr0[fkhNc]?.getD 0#32)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hroff_eq : roff = scr0[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr0[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant rsz true scrl)
    (hlen : scr1.length = scr0.length)
    (hpres : ∀ idx < scr0.length, idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat →
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat →
        idx ≠ 4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat) →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat → idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 →
      scr1[idx]? = scrl[idx]?)
    (hnc1 : scr1[fkhNc]?.getD 0#32 = nc + 1#32)
    (halen1 : scr1[fkhAlen]?.getD 0#32 = off + 1#32 + nant)
    (hoff1 : scr1[4224 + 29 * mv.toNat + nc.toNat]?.getD 0#32 = off)
    (hmeta1 : scr1[4224 + 33 * mv.toNat + nc.toNat]?.getD 0#32 = 1#32 ||| 0x40000000#32)
    (haux1 : scr1[4224 + 37 * mv.toNat + nc.toNat]?.getD 0#32 = nant)
    (hlit1 : scr1[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = lit)
    (hant0 : scr1[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = rsn_cid)
    (hnu1 : (scr1[fkhNunits]? = scr0[fkhNunits]?) ∨
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat ∧
       scr1[fkhNunits]?.getD 0#32 = scr0[fkhNunits]?.getD 0#32 + 1#32 ∧
       scr1[4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat]?.getD 0#32 = nc)) :
    AssignMid scr0 mv lit rsn_cid nc scr1 := by
  subst hnc_eq; subst hoff_eq
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hlen_lt := fidK6BufOk_len_lt hok
  have hal_le := hok.2.2.2.2.2.1; rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hdv := n_div2_lt hlit_lt; have hxor_lt := fa1_nat_xor1_lt hlit_lt
  have hacap_u30 := k_acap_u30 hfit hlen_lt; have hnant_hi := hinv.nant_hi
  have hnant_fit : (scr0[fkhAlen]?.getD 0#32).toNat + 1 + nant.toNat ≤
      (scr0[fkhAcap]?.getD 0#32).toNat := Nat.le_trans (Nat.add_le_add_left hnant_hi _) hoff_fit
  have halen1' : scr1[fkhAlen]?.getD 0#32 =
      scr0[fkhAlen]?.getD 0#32 + BitVec.ofNat 32 (1 + nant.toNat) := by
    rw [halen1, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]; rfl
  have hhdr : ∀ idx < 4224, idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      scr1[idx]? = scr0[idx]? := fun idx hlt h1 h2 h3 h4 =>
    (hpres idx (Nat.lt_of_lt_of_le (k_hdr_lt_base hlt) hfit) h1 h2 h3 h4 (k_hdr_ne_reg hlt)
      (k_hdr_ne_reg hlt) (k_hdr_ne_reg hlt) (fun _ => k_hdr_ne_reg hlt)
      (k_hdr_ne_reg hlt) (k_hdr_ne_ar1 hlt)).trans (pk_hdr hfit hinv.pre hlt)
  have hge_pr : ∀ {idx}, 4224 ≤ idx → idx < scr0.length → idx ≠ 4224 + lit.toNat / 2 →
      idx ≠ 4224 + 9 * mv.toNat + lit.toNat → idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) →
      idx ≠ 4224 + 29 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
      idx ≠ 4224 + 33 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
      idx ≠ 4224 + 37 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat →
        idx ≠ 4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat) →
      idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat →
      scr1[idx]? = scr0[idx]? := fun hge hi h5 h6 h7 h8 h9 h10 h11 h12 =>
    (hpres _ hi (k_hdr_ne_ge rfl hge) (k_hdr_ne_ge rfl hge) (k_hdr_ne_ge rfl hge)
      (k_hdr_ne_ge rfl hge) h8 h9 h10 h11 (Nat.ne_of_lt h12)
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h12 (Nat.le_succ _)))).trans
      (hinv.pre.pres _ hi h5 h6 h7 h12)
  have hpres_lo : ∀ idx, 4224 ≤ idx → idx < 4224 + 29 * mv.toNat → scr1[idx]? = scrl[idx]? :=
    fun idx hlo hhi => by
      have hlt47 := Nat.lt_of_lt_of_le hhi (k_base_le (k2 := 47) (of_decide_eq_true rfl))
      have mk : ∀ {k x : Nat}, decide (29 ≤ k) = true → idx ≠ 4224 + k * mv.toNat + x := fun hk =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi
          (Nat.le_trans (k_base_le (of_decide_eq_true hk)) (Nat.le_add_right _ _)))
      exact hpres idx (Nat.lt_of_lt_of_le hlt47 (Nat.le_trans (Nat.le_add_right _ _) hfit))
        (k_hdr_ne_ge rfl hlo) (k_hdr_ne_ge rfl hlo) (k_hdr_ne_ge rfl hlo) (k_hdr_ne_ge rfl hlo)
        (mk rfl) (mk rfl) (mk rfl) (fun _ => mk rfl) (mk rfl)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt47
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
  have hpr_ge : ∀ k, 1 ≤ k → k < nant.toNat →
      scr1[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + k]? =
        scrl[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + k]? :=
    fun k hk1 hk2 => by
      have hge47 : 4224 + 47 * mv.toNat ≤
          4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + k :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
      have hge := Nat.le_trans (Nat.le_add_right _ _) hge47
      have hlt_nc : ∀ {k0 c0 x : Nat}, x < c0 * mv.toNat → decide (k0 + c0 ≤ 47) = true →
          4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + k ≠
            4224 + k0 * mv.toNat + x := fun hx hkc =>
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hx (of_decide_eq_true hkc)) hge47)
      exact hpres _ (k_ar3_lt_len (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk2 hnant_hi) _) hoff_fit) hfit)
        (k_hdr_ne_ge rfl hge) (k_hdr_ne_ge rfl hge) (k_hdr_ne_ge rfl hge) (k_hdr_ne_ge rfl hge)
        (hlt_nc hnc_lt rfl) (hlt_nc hnc_lt rfl) (hlt_nc hnc_lt rfl) (fun hnu => hlt_nc hnu rfl)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
        (Nat.ne_of_gt (Nat.lt_add_of_pos_right hk1))
  have hmv1 := hhdr fkhMaxV (k_dlt rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
  have hacap1 := hhdr fkhAcap (k_dlt rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
  have hte1 := hhdr fkhTrlEnd (k_dlt rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
  have hnc_n : (scr1[fkhNc]?.getD 0#32).toNat = (scr0[fkhNc]?.getD 0#32).toNat + 1 :=
    hnc1 ▸ fa1_bv32_add1 (Nat.lt_of_le_of_lt hnc_lt (n_mul_lt_u32 4 hmv_hi rfl))
  have halen_n :
      (scr1[fkhAlen]?.getD 0#32).toNat = (scr0[fkhAlen]?.getD 0#32).toNat + 1 + nant.toNat := by
    have hs : (scr0[fkhAlen]?.getD 0#32).toNat + (1 + nant.toNat) < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_assoc _ 1 _ ▸ hnant_fit) hacap_u30) (k_dlt rfl)
    rw [halen1', BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hs), Nat.mod_eq_of_lt hs,
      Nat.add_assoc]
  have hcl_old : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr1[4224 + 29 * mv.toNat + c]? = scr0[4224 + 29 * mv.toNat + c]? ∧
      scr1[4224 + 33 * mv.toNat + c]? = scr0[4224 + 33 * mv.toNat + c]? ∧
      scr1[4224 + 37 * mv.toNat + c]? = scr0[4224 + 37 * mv.toNat + c]? := fun c hc => by
    have hc4 := Nat.lt_trans hc hnc_lt; have hne := Nat.ne_of_lt hc
    have mk : ∀ (k : Nat), decide (29 ≤ k ∧ k + 4 ≤ 41) = true →
        4224 + k * mv.toNat + c ≠ 4224 + 29 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
        4224 + k * mv.toNat + c ≠ 4224 + 33 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
        4224 + k * mv.toNat + c ≠ 4224 + 37 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat →
        scr1[4224 + k * mv.toNat + c]? = scr0[4224 + k * mv.toNat + c]? :=
      fun k hk h29 h33 h37 => by
        rcases of_decide_eq_true hk with ⟨hk1, hk2⟩
        have hlt41 := k_reg_lt_base' hc4 hk2
        have hlt47 := Nat.lt_of_lt_of_le hlt41 (k_base_le (k2 := 47) (of_decide_eq_true rfl))
        have hge29 : 4224 + 29 * mv.toNat ≤ 4224 + k * mv.toNat + c :=
          Nat.le_trans (k_base_le hk1) (Nat.le_add_right _ _)
        exact hge_pr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (Nat.lt_of_lt_of_le hlt47 (Nat.le_trans (Nat.le_add_right _ _) hfit))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg0_lt_base hdv (of_decide_eq_true rfl)) hge29))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hlit_lt (of_decide_eq_true rfl)) hge29))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hxor_lt (of_decide_eq_true rfl)) hge29))
          h29 h33 h37 (fun _ => Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt41 (Nat.le_add_right _ _)))
          (Nat.lt_of_lt_of_le hlt47 (Nat.le_add_right _ _))
    exact ⟨mk 29 rfl (k_reg_same_ne hne) (k_reg_ne_lo 29 4 33 hc4 rfl)
        (k_reg_ne_lo 29 4 37 hc4 rfl),
      mk 33 rfl (k_reg_ne_hi 29 4 33 hnc_lt rfl) (k_reg_same_ne hne) (k_reg_ne_lo 33 4 37 hc4 rfl),
      mk 37 rfl (k_reg_ne_hi 29 4 37 hnc_lt rfl) (k_reg_ne_hi 33 4 37 hnc_lt rfl)
        (k_reg_same_ne hne)⟩
  have hbuf1 : FidK6BufOk scr1 := by
    dsimp only [FidK6BufOk]; rw [hmv1, hmv_eq, hnc_n, halen_n, hacap1, hlen]
    refine ⟨hmv_lo, hmv_hi, hfit, hlen_lt, hnc_lt, hnant_fit, fun cid hcid => ?_⟩
    by_cases hlt : cid < (scr0[fkhNc]?.getD 0#32).toNat
    · rw [(hcl_old cid hlt).1, (hcl_old cid hlt).2.1, (hcl_old cid hlt).2.2]
      exact hmv_eq ▸ hok.2.2.2.2.2.2 cid hlt
    · have heq := n_eq_of_lt_succ hcid hlt; subst heq; rw [hoff1, hmeta1, haux1]
      rw [show ((1#32 ||| 0x40000000#32) &&& 0xFFFF#32).toNat = 1 from rfl]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) hnant_fit, fun _ => hnant_fit⟩
  have hpres_rng : ∀ (k1 k2 : Nat) {idx : Nat}, 4224 + k1 * mv.toNat ≤ idx →
      idx < 4224 + k2 * mv.toNat →
      decide (1 ≤ k1 ∧ k2 ≤ 47 ∧ (k2 ≤ 9 ∨ 11 ≤ k1) ∧ (k2 ≤ 29 ∨ 43 ≤ k1)) = true →
      scr1[idx]? = scr0[idx]? := fun k1 k2 idx hlo hhi hd => by
    rcases of_decide_eq_true hd with ⟨h1, h47, h9, h29⟩
    have hlt47 := Nat.lt_of_lt_of_le hhi (k_base_le h47)
    exact hge_pr (Nat.le_trans (Nat.le_add_right _ _) hlo)
      (Nat.lt_of_lt_of_le hlt47 (Nat.le_trans (Nat.le_add_right _ _) hfit))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg0_lt_base hdv h1) hlo))
      (k_ne_of_disj hlo hhi hlit_lt h9) (k_ne_of_disj hlo hhi hxor_lt h9)
      (k_ne_of_disj hlo hhi hnc_lt (k_disj_sub h29 rfl))
      (k_ne_of_disj hlo hhi hnc_lt (k_disj_sub h29 rfl))
      (k_ne_of_disj hlo hhi hnc_lt (k_disj_sub h29 rfl))
      (fun hnu => k_ne_of_disj hlo hhi hnu (k_disj_sub h29 rfl))
      (Nat.lt_of_lt_of_le hlt47 (Nat.le_add_right _ _))
  have hfr1 : DefK6AssignFrame scr0 scr1 :=
    ⟨hlen, fun idx hlt h1 _ _ h4 h5 h6 => hhdr idx hlt h1 h4 h5 h6,
      by rw [hnc_n]; exact Nat.le_succ _,
      by rw [halen_n]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
      fun _ _ h1 h2 => hpres_rng 2 5 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => hpres_rng 7 9 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => hpres_rng 11 29 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun _ _ h1 h2 => hpres_rng 43 47 (hmv_eq ▸ h1) (hmv_eq ▸ h2) rfl,
      fun c hc => by rw [hmv_eq]; exact hcl_old c hc,
      fun k hk => by
        rw [hmv_eq]
        exact hge_pr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (k_ar_lt_len (Nat.lt_of_lt_of_le hk hal_le) hfit)
          (Nat.ne_of_gt (k_reg0_lt_reg 47 hdv rfl)) (k_reg_ne_hi 9 2 47 hlit_lt rfl)
          (k_reg_ne_hi 9 2 47 hxor_lt rfl) (k_reg_ne_hi 29 4 47 hnc_lt rfl)
          (k_reg_ne_hi 33 4 47 hnc_lt rfl) (k_reg_ne_hi 37 4 47 hnc_lt rfl)
          (fun hnu => k_reg_ne_hi 41 2 47 hnu rfl) (Nat.add_lt_add_left hk _)⟩
  have hnu_le : (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr1[fkhNunits]?.getD 0#32).toNat := by
    rcases hnu1 with heq | ⟨hlt, hinc, _⟩
    · rw [heq]; exact Nat.le_refl _
    · rw [hinc, fa1_bv32_add1 (Nat.lt_of_le_of_lt hlt (n_mul_lt_u32 2 hmv_hi rfl))]
      exact Nat.le_succ _
  refine ⟨hbuf1, hfr1, hnu_le, hte1,
    by rw [hpres_lo _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
         (k_reg_lt_base' hlit_lt (of_decide_eq_true rfl))]; exact hinv.pre.v1,
    by rw [hpres_lo _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
         (k_reg_lt_base' hxor_lt (of_decide_eq_true rfl))]; exact hinv.pre.v2,
    by rw [hpres_lo _ (Nat.le_add_right _ _) (k_reg0_lt_base hdv (of_decide_eq_true rfl))]
       exact hinv.pre.lv,
    fun l hl h1 h2 => hge_pr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (k_reg_lt_len 9 2 hl hfit rfl) (Nat.ne_of_gt (k_reg0_lt_reg 9 hdv rfl))
      (k_reg_same_ne h1) (k_reg_same_ne h2) (k_reg_ne_lo 9 2 29 hl rfl)
      (k_reg_ne_lo 9 2 33 hl rfl) (k_reg_ne_lo 9 2 37 hl rfl)
      (fun _ => k_reg_ne_lo 9 2 41 hl rfl) (k_reg_lt_reg 9 2 47 hl rfl), fun hpre => ?_⟩
  let scr_cl := assignRestore scr0 scr1 mv lit
  have hcl_len : scr_cl.length = scr0.length := by rw [assignRestore_len, hlen]
  have hne_cl : ∀ idx, 4224 + 29 * mv.toNat ≤ idx → scr_cl[idx]? = scr1[idx]? := fun idx hi =>
    assignRestore_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg0_lt_base hdv (k_dlt rfl)) hi))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hlit_lt (of_decide_eq_true rfl)) hi))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base' hxor_lt (of_decide_eq_true rfl)) hi))
  have hcl_hdr : ∀ idx < 4224, scr_cl[idx]? = scr1[idx]? := fun idx hi =>
    assignRestore_ne (k_hdr_ne_add hi) (k_hdr_ne_reg hi) (k_hdr_ne_reg hi)
  have hge47_29 : ∀ {a b : Nat}, 4224 + 29 * mv.toNat ≤ 4224 + 47 * mv.toNat + a + b :=
    Nat.le_trans (k_reg_ge_base 29 47 rfl) (Nat.le_add_right _ _)
  rcases dk6_assign_lvl0_unit_ok hok hpre hlvl0 hrsn_ne (hmv_eq.symm ▸ hnc_lt) hinv.nant_lo
    hnant_fit hcl_len
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [hmv_eq] at h5 h6 h7 h8 h9
      exact assignRestore_eq_or hfit hlit_lt hlen fun hc hb ha =>
        (hpres idx hi h1 h2 h3 h4 h5 h6 h7 (fun _ => h8) (Nat.ne_of_lt h9)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le h9 (Nat.le_succ _)))).trans
          (hinv.pre.pres idx hi hc hb ha h9))
    (by rw [hcl_hdr fkhNc (k_dlt rfl)]; exact hnc1)
    (by rw [hcl_hdr fkhAlen (k_dlt rfl)]; exact halen1')
    (by rw [hmv_eq, hne_cl _ (k_reg_ge_base 29 29 rfl)]; exact hoff1)
    (by rw [hmv_eq, hne_cl _ (k_reg_ge_base 29 33 rfl)]; exact hmeta1)
    (by rw [hmv_eq, hne_cl _ (k_reg_ge_base 29 37 rfl), BitVec.ofNat_toNat]; exact haux1)
    (by rw [hmv_eq, hne_cl _ (k_reg_ge_base 29 47 rfl)]; exact hlit1)
    (by rw [hmv_eq, hne_cl _ hge47_29]; exact hant0)
    (fun j hj => by
      rw [hmv_eq, hne_cl _ (Nat.le_trans hge47_29 (Nat.le_add_right _ _))]
      by_cases hj0 : j = 0
      · subst hj0; rw [Nat.add_zero, hant0]; exact hrsn_lt
      · have hj1 := Nat.pos_of_ne_zero hj0; rw [hpr_ge j hj1 hj]; exact hinv.ant_lt j hj1 hj)
    (fun k hk hne => by
      have hsz_d : dk6Sz scr0 rsn_cid.toNat = rsz.toNat := by
        dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hrsz_eq]
      have hlit_d : dk6Lit scr0 rsn_cid.toNat k =
          (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat := by
        dsimp only [dk6Lit, dk6Off]; rw [hmv_eq, hroff_eq]
      rcases hinv.cov hpre.1 rfl k (hsz_d ▸ hk) (fun heq => hne (by rw [hlit_d, heq])) with
        ⟨hov_lt, horsn_lt, horsn_sz, m, hm1, hm2, hmeq⟩
      have hget_rsn : scr0[4224 + mv.toNat +
          (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          scr0[4224 + mv.toNat +
            (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (k_reg1_lt_reg 47 hov_lt rfl) hfit)]; rfl
      dsimp only; rw [hmv_eq, hlit_d, hget_rsn]
      exact ⟨horsn_lt, by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq]; exact horsn_sz, m, hm2,
        by rw [hne_cl _ (Nat.le_trans hge47_29 (Nat.le_add_right _ _)), hpr_ge m hm1 hm2, hmeq]⟩)
    (by rcases hnu1 with h | ⟨h1, h2, h3⟩
        · exact Or.inl (by rw [hcl_hdr fkhNunits (k_dlt rfl)]; exact h)
        · exact Or.inr ⟨hmv_eq.symm ▸ h1, by rw [hcl_hdr fkhNunits (k_dlt rfl)]; exact h2,
            by rw [hmv_eq, hne_cl _ (k_reg_ge_base 29 41 rfl)]; exact h3⟩)
    with ⟨hbuf_cl, hpre_cl⟩
  exact ⟨scr_cl, hbuf_cl, hpre_cl, assignRestore_len, fun _ _ h1 h2 h3 =>
    (assignRestore_ne h1 h2 h3).symm⟩

private theorem bit2_or1 (x : BitVec 32) : ((x ||| 1#32) &&& 2#32) = (x &&& 2#32) := by
  rw [BitVec.and_or_distrib_right, show (1#32 : BitVec 32) &&& 2#32 = 0#32 from rfl, BitVec.or_zero]

private theorem bit2_andnot1 (x : BitVec 32) : ((x &&& ~~~1#32) &&& 2#32) = (x &&& 2#32) := by
  rw [BitVec.and_assoc, show (~~~1#32 : BitVec 32) &&& 2#32 = 2#32 from rfl]

@[reducible] private noncomputable def assignD7bScr7 (scrb : List (BitVec 32))
    (mv lit rsn_cid off nc nant tk' : BitVec 32) : List (BitVec 32) :=
  (((((((scrb.set fkhTicks tk').set (4224 + 47 * mv.toNat + off.toNat) lit).set
    (4224 + 47 * mv.toNat + off.toNat + 1) rsn_cid).set fkhAlen (off + 1#32 + nant)).set
    (4224 + 29 * mv.toNat + nc.toNat) off).set (4224 + 33 * mv.toNat + nc.toNat)
    (1#32 ||| 0x40000000#32)).set (4224 + 37 * mv.toNat + nc.toNat) nant).set
    fkhNc (nc + 1#32)

private theorem assign_d7b_scr7_mid
    {scr0 scrb : List (BitVec 32)} {mv lit te rsn_cid roff off nc rsz nant tk' : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hlvl0 : scr0[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32) (hnc_eq : nc = scr0[fkhNc]?.getD 0#32)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hroff_eq : roff = scr0[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr0[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant rsz true scrb) :
    let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
    let nu0 := scr0[fkhNunits]?.getD 0#32
    scr7.length = scr0.length ∧ scr7[fkhNunits]?.getD 0#32 = nu0 ∧
    AssignMid scr0 mv lit rsn_cid nc scr7 ∧
    (nu0.toNat < 2 * mv.toNat → AssignMid scr0 mv lit rsn_cid nc
      ((scr7.set (4224 + 41 * mv.toNat + nu0.toNat) nc).set fkhNunits (nu0 + 1#32))) := by
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hfit; have hlb := hinv.pre.len
  have hoff_lt_ac : off.toNat < (scr0[fkhAcap]?.getD 0#32).toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hoff_fit
  have hoff1_lt_ac : off.toNat + 1 < (scr0[fkhAcap]?.getD 0#32).toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.le_trans hinv.nant_lo hinv.nant_hi)) hoff_fit
  dsimp only; let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
  have hlen7 : scr7.length = scr0.length := by simp [scr7, assignD7bScr7, hlb]
  have hpres7 : ∀ idx < scr0.length, idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → idx ≠ 4224 + 47 * mv.toNat + off.toNat →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 → scr7[idx]? = scrb[idx]? :=
    fun _ _ h1 h2 h3 h5 h6 h7 h8 h9 => by
      dsimp only [scr7, assignD7bScr7]
      rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h7.symm, List.getElem?_set_ne h6.symm,
        List.getElem?_set_ne h5.symm, List.getElem?_set_ne h3.symm, List.getElem?_set_ne h9.symm,
        List.getElem?_set_ne h8.symm, List.getElem?_set_ne h2.symm]
  have hnu_eq' : scr7[fkhNunits]? = scr0[fkhNunits]? :=
    (hpres7 fkhNunits (k_hdr_lt hfit rfl) (k_dne rfl) (k_dne rfl) (k_dne rfl)
      (k_hdr_ne_reg (k_dlt rfl)) (k_hdr_ne_reg (k_dlt rfl)) (k_hdr_ne_reg (k_dlt rfl))
      (k_hdr_ne_reg (k_dlt rfl)) (k_hdr_ne_ar1 (k_dlt rfl))).trans
      (pk_hdr hfit hinv.pre (k_dlt rfl))
  have hnc7 : scr7[fkhNc]?.getD 0#32 = nc + 1#32 := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_self (by simp only [List.length_set, hlb]; exact k_hdr_lt hfit rfl)]; rfl
  have hal7 : scr7[fkhAlen]?.getD 0#32 = off + 1#32 + nant := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_dne rfl), List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm,
      List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm,
      List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm,
      List.getElem?_set_self (by simp only [List.length_set, hlb]; exact k_hdr_lt hfit rfl)]; rfl
  have hoff7 : scr7[4224 + 29 * mv.toNat + nc.toNat]?.getD 0#32 = off := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
      List.getElem?_set_ne (k_reg_ne_hi 29 4 37 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_hi 29 4 33 hnc_lt rfl), List.getElem?_set_self
        (by simp only [List.length_set, hlb]; exact k_reg_lt_len 29 4 hnc_lt hfit rfl)]; rfl
  have hmeta7 : scr7[4224 + 33 * mv.toNat + nc.toNat]?.getD 0#32 = (1#32 ||| 0x40000000#32) := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
      List.getElem?_set_ne (k_reg_ne_hi 33 4 37 hnc_lt rfl), List.getElem?_set_self
        (by simp only [List.length_set, hlb]; exact k_reg_lt_len 33 4 hnc_lt hfit rfl)]; rfl
  have haux7 : scr7[4224 + 37 * mv.toNat + nc.toNat]?.getD 0#32 = nant := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)), List.getElem?_set_self
      (by simp only [List.length_set, hlb]; exact k_reg_lt_len 37 4 hnc_lt hfit rfl)]; rfl
  have har07 : scr7[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = lit := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
      List.getElem?_set_ne (k_reg_ne_lo 37 4 47 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_lo 33 4 47 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_lo 29 4 47 hnc_lt rfl),
      List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem?_set_self
        (by simp only [List.length_set, hlb]; exact k_ar_lt_len hoff_lt_ac hfit)]; rfl
  have har17 : scr7[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = rsn_cid := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (k_hdr_ne_ar1 (k_dlt rfl)),
      List.getElem?_set_ne (k_reg_ne_ar1 37 4 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_ar1 33 4 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_ar1 29 4 hnc_lt rfl),
      List.getElem?_set_ne (k_hdr_ne_ar1 (k_dlt rfl)), List.getElem?_set_self
        (by simp only [List.length_set, hlb]; exact k_ar2_lt_len hoff1_lt_ac hfit)]; rfl
  refine ⟨hlen7, congrArg (·.getD 0#32) hnu_eq',
    assign_d7b_commit_ok hmv_eq hok hlit_lt hlvl0 hrsn_ne hnc_eq hoff_eq hroff_eq hrsz_eq hrsn_lt
      hnc_lt hoff_fit hinv hlen7
      (fun idx hi h1 h2 h3 _ h5 h6 h7 _ h9 h10 => hpres7 idx hi h1 h2 h3 h5 h6 h7 h9 h10)
      hnc7 hal7 hoff7 hmeta7 haux7 har07 har17 (Or.inl hnu_eq'), fun hnu_lt => ?_⟩
  have hs2 : ∀ {i} {v : BitVec 32}, fkhNunits ≠ i →
      4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat ≠ i → scr7[i]?.getD 0#32 = v →
      ((scr7.set (4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat) nc).set
        fkhNunits (scr0[fkhNunits]?.getD 0#32 + 1#32))[i]?.getD 0#32 = v := fun h1 h2 h3 => by
    rw [List.getElem?_set_ne h1, List.getElem?_set_ne h2, h3]
  exact assign_d7b_commit_ok hmv_eq hok hlit_lt hlvl0 hrsn_ne hnc_eq hoff_eq hroff_eq hrsz_eq
    hrsn_lt hnc_lt hoff_fit hinv (by rw [List.length_set, List.length_set, hlen7])
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne (h8 hnu_lt).symm]
      exact hpres7 idx hi h1 h2 h3 h5 h6 h7 h9 h10)
    (hs2 (k_dne rfl) (k_hdr_ne_reg (k_dlt rfl)).symm hnc7)
    (hs2 (k_dne rfl) (k_hdr_ne_reg (k_dlt rfl)).symm hal7)
    (hs2 (k_hdr_ne_reg (k_dlt rfl)) (k_reg_ne_hi 29 4 41 hnc_lt rfl) hoff7)
    (hs2 (k_hdr_ne_reg (k_dlt rfl)) (k_reg_ne_hi 33 4 41 hnc_lt rfl) hmeta7)
    (hs2 (k_hdr_ne_reg (k_dlt rfl)) (k_reg_ne_hi 37 4 41 hnc_lt rfl) haux7)
    (hs2 (k_hdr_ne_reg (k_dlt rfl)) (k_reg_ne_lo 41 2 47 hnu_lt rfl) har07)
    (hs2 (k_hdr_ne_ar1 (k_dlt rfl)) (k_reg_ne_ar1 41 2 hnu_lt rfl) har17)
    (Or.inr ⟨hnu_lt,
      by rw [List.getElem?_set_self (by rw [List.length_set, hlen7]; exact k_hdr_lt hfit rfl)]; rfl,
      by rw [List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
        List.getElem?_set_self (hlen7 ▸ k_reg_lt_len 41 2 hnu_lt hfit rfl)]; rfl⟩)

private theorem assign_pre3_ok {scr pk1 pk2 pk3 : List (BitVec 32)} {mv lit te : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length)
    (hpk1 : pk1 = scr.set (4224 + 9 * mv.toNat + lit.toNat) 1#32)
    (hpk2 : pk2 = pk1.set (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 2#32)
    (hpk3 : pk3 = pk2.set (4224 + lit.toNat / 2)
      (pk2[4195]'(by rw [hpk2, hpk1, List.length_set, List.length_set]; exact k_hdr_lt hfit rfl))) :
    pk2[4195]'(by rw [hpk2, hpk1, List.length_set, List.length_set]; exact k_hdr_lt hfit rfl) =
      scr[fkhLvl]?.getD 0#32 ∧ AssignPreKeep scr mv lit te pk3 := by
  have hdv := n_div2_lt hlit_lt
  have hxor_eq : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
    rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
  have hpk1_len : pk1.length = scr.length := by rw [hpk1, List.length_set]
  have hpk2_len : pk2.length = scr.length := by rw [hpk2, List.length_set, hpk1_len]
  have hpk3_len : pk3.length = scr.length := by rw [hpk3, List.length_set, hpk2_len]
  have h4195 : 4195 < scr.length := k_hdr_lt hfit rfl
  have hpk2_4195 : pk2[4195]'(hpk2_len ▸ h4195) = scr[fkhLvl]?.getD 0#32 := by
    have h1 : pk2[4195]? = scr[4195]? := by
      rw [hpk2, hpk1, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm,
        List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm]
    unfold fkhLvl
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1, List.getElem?_eq_getElem h4195]; rfl
  refine ⟨hpk2_4195, hpk3_len, fun idx _ h1 h2 h3 _ => by
      rw [hpk3, List.getElem?_set_ne h1.symm, hpk2, hxor_eq,
        List.getElem?_set_ne h3.symm, hpk1, List.getElem?_set_ne h2.symm],
    by rw [hpk3, List.getElem?_set_ne (Nat.ne_of_lt (k_reg0_lt_reg 9 hdv rfl)), hpk2, hxor_eq,
        List.getElem?_set_ne (k_reg_same_ne (n_xor1_ne _).symm), hpk1,
        List.getElem?_set_self (k_reg_lt_len 9 2 hlit_lt hfit rfl)]; rfl,
    by rw [hpk3, List.getElem?_set_ne (Nat.ne_of_lt (k_reg0_lt_reg 9 hdv rfl)), hpk2, hxor_eq,
        List.getElem?_set_self (hpk1_len ▸ k_reg_lt_len 9 2 (fa1_nat_xor1_lt hlit_lt) hfit rfl)]
       rfl,
    by rw [hpk3, List.getElem?_set_self
        (hpk2_len ▸ Nat.lt_of_lt_of_le (k_reg0_lt_reg 47 hdv rfl) hfit), Option.getD_some,
        hpk2_4195]⟩

private theorem pk_getElem {scr scra : List (BitVec 32)} {mv lit te : BitVec 32}
    (hk : AssignPreKeep scr mv lit te scra) {idx : Nat} (hi : idx < scra.length)
    (heq : scra[idx]? = scr[idx]?) : scra[idx]'hi = scr[idx]?.getD 0#32 := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem, heq, List.getElem?_eq_getElem (hk.len ▸ hi)]
  rfl

private theorem d7b_ol_sem {scr scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32} (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hnc_eq : nc = scr[fkhNc]?.getD 0#32)
    (hroff_eq : roff = scr[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hj_lt : j.toNat < rsz.toNat)
    (hinvl : D7bLoopInv scr mv lit te rsn_cid roff off nc rsz nant j true scrl)
    (hi_ol : 4224 + 47 * mv.toNat + roff.toNat + j.toNat < scrl.length) (hcl : DefK6ClausesOk scr) :
    scrl[4224 + 47 * mv.toNat + roff.toNat + j.toNat]'hi_ol =
      scr[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32 := by
  have h1 : dk6Off scr rsn_cid.toNat = roff.toNat := by dsimp only [dk6Off]; rw [hmv_eq, ← hroff_eq]
  have h2 : dk6Sz scr rsn_cid.toNat = rsz.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hrsz_eq]
  have hlt_al : roff.toNat + j.toNat < (scr[fkhAlen]?.getD 0#32).toNat :=
    h1 ▸ dk6_off_add_lt_of_end (hcl.2.2.1 rsn_cid.toNat (hnc_eq ▸ hrsn_lt)).1 (h2 ▸ hj_lt)
  exact pk_getElem hinvl.pre hi_ol (by
    rw [Nat.add_assoc (4224 + 47 * mv.toNat)]
    exact pk_ar hlit_lt hinvl.pre (Nat.add_assoc _ roff.toNat j.toNat ▸ hinvl.pre.len ▸ hi_ol)
      hlt_al)

private theorem d7b_dst_idx {mv off nant : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat < 2 ^ 32) :
    (((4224#32 + 47#32 * mv + off) + 1#32) + nant).toNat =
      4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat := by
  have h1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit
  have hbase := scr_off_k_add 47 (Nat.lt_of_le_of_lt (Nat.le_succ _) h1)
  have hstep1 := (scr_bv32_add1 (hbase ▸ h1)).trans (by rw [hbase])
  exact (scr_bv32_add (hstep1 ▸ hfit)).trans (by rw [hstep1])

private theorem assign_mid_inv_fwd {Γ : Env} {Q : Post []} {X : XPost} {h : FullHdr}
    {hp : BitVec 64} {R : Mem 64 → Prop} {scr : List (BitVec 32)} {mv lit rsn_cid : BitVec 32}
    (Jout : Cont [i32])
    (hJout : ∀ rsn' scrm mm, AssignMid scr mv lit rsn_cid rsn' scrm →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm → Jout (rsn', ()) mm)
    (e : Tup Cont [[i32]] → Expr Val Cont []) (me : Mem 64)
    (he : ∀ Jsub : Cont [i32],
      (∀ rsn' scrm mm, AssignMid scr mv lit rsn_cid rsn' scrm →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm → Jsub (rsn', ()) mm) →
      wp Γ Q X (e (Jsub, ())) me) :
    wp Γ Q X (Expr.group (fun _ : Tup Cont [[i32]] =>
      Blocks.cons (fun p : Tup Val [i32] => Expr.jump Jout (Arg.var p.fst, ())) Blocks.nil) e) me :=
  wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st mj => AssignMid scr mv lit rsn_cid st.1 st.2 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj)
    (fun _ st m' hst => by
      rw [Blocks.get_here]; exact FC.Head.head_wp_jump rfl rfl (hJout st.1 st.2 m' hst.1 hst.2))
    (fun Js hJs => he Js fun r' s' m' hm' hm'm => hJs (r', s') m' ⟨hm', hm'm⟩)

private theorem assign_pkc_ok {scrm pka pkb pkc : List (BitVec 32)} {mv lit rsn' te : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (hlit_lt : lit.toNat < 2 * mv.toNat) (hte_lt : te.toNat < mv.toNat)
    (hlen : 4224 + 6 * mv.toNat ≤ scrm.length)
    (hpka : pka = scrm.set (4224 + mv.toNat + lit.toNat / 2) rsn')
    (hpkb : pkb = pka.set (4224 + 5 * mv.toNat + te.toNat) lit)
    (hpkc : pkc = pkb.set 4197 (te + 1#32)) :
    (∀ idx < scrm.length, idx ≠ fkhTrlEnd → idx ≠ 4224 + mv.toNat + lit.toNat / 2 →
      idx ≠ 4224 + 5 * mv.toNat + te.toNat → pkc[idx]? = scrm[idx]?) ∧
    pkc[4224 + mv.toNat + lit.toNat / 2]? = some rsn' ∧
    pkc[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit ∧
    pkc[fkhTrlEnd]?.getD 0#32 = te + 1#32 := by
  have hdv := n_div2_lt hlit_lt
  refine ⟨fun idx _ h1 h2 h3 => by
      rw [hpkc, hpkb, hpka, List.getElem?_set_ne (show 4197 ≠ idx from h1.symm),
        List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm],
    by rw [hpkc, hpkb, hpka, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)),
        List.getElem?_set_ne (Nat.ne_of_gt (k_reg1_lt_reg 5 hdv rfl)),
        List.getElem?_set_self (Nat.lt_of_lt_of_le (k_reg1_lt_base hdv (of_decide_eq_true rfl))
          hlen)],
    by rw [hpkc, hpkb, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)), List.getElem?_set_self
        (by rw [hpka, List.length_set]
            exact Nat.lt_of_lt_of_le (k_reg_lt_base' (k_mul1 hte_lt) (Nat.le_refl _)) hlen)]; rfl,
    by unfold fkhTrlEnd; rw [hpkc, List.getElem?_set_self
        (by rw [hpkb, hpka, List.length_set, List.length_set]
            exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (k_dlt rfl) (Nat.le_add_right _ _)) hlen)]
       rfl⟩

private c0_subexpr_slice! assignPrologueSub from kissat_def_kitten_assign_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem assign_prologue_wp {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64}
    {lit : BitVec 32} {h : FullHdr} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr) (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hnoop : (2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ lit.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat) → Q () m)
    (hCont : ∀ (mv te clvl : BitVec 32) (pk3 : List (BitVec 32)) (m3 : Mem 64),
      scr[fkhMaxV]?.getD 0#32 = mv → scr[fkhTrlEnd]?.getD 0#32 = te →
      scr[fkhLvl]?.getD 0#32 = clvl → 256 ≤ mv.toNat → mv.toNat ≤ 8192 →
      lit.toNat < 2 * mv.toNat → te.toNat < mv.toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      pk3.length = scr.length → AssignPreKeep scr mv lit te pk3 →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk3 ⋆ R) m3 →
      wp Γ Q X (cont h.scratch_buf mv te (lit >>> 1) (4224 + mv) (4224 + 5 * mv)
        (4224 + 6 * mv) clvl) m3) :
    wp Γ Q X (assignPrologueSub hp lit cont) m := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have h4214 : 4214 < scr.length := k_hdr_lt hfit rfl
  have h4197 : 4197 < scr.length := k_hdr_lt hfit rfl
  generalize hmv_def : scr[4214]'h4214 = mv; generalize hte_def : scr[4197]'h4197 = te
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some, hmv_def]
  have hte_eq : scr[fkhTrlEnd]?.getD 0#32 = te := by
    unfold fkhTrlEnd; rw [List.getElem?_eq_getElem h4197, Option.getD_some, hte_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : (2 * mv.toNat ≤ lit.toNat ∨ mv.toNat ≤ te.toNat) → Q () m := by
    rw [← hmv_eq, ← hte_eq]; exact hnoop
  have hshl1 := fa1_bv32_shl1 (n_mul_lt_u32 2 hmv_hi rfl)
  unfold assignPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hge : ((scr[4214]'h4214) <<< 1#32).toNat ≤ lit.toNat := by assumption
        rw [hmv_def, hshl1] at hge; exact hret_noop (Or.inl hge)
    · ftactic =>
        have hge : (scr[4214]'h4214).toNat ≤ (scr[4197]'h4197).toNat := by assumption
        rw [hmv_def, hte_def] at hge; exact hret_noop (Or.inr hge)
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * mv.toNat := by
          have hnot : ¬ ((scr[4214]'h4214) <<< 1#32).toNat ≤ lit.toNat := by assumption
          rw [hmv_def, hshl1] at hnot; exact Nat.lt_of_not_le hnot
        have hte_lt : te.toNat < mv.toNat := by
          have hnot : ¬ (scr[4214]'h4214).toNat ≤ (scr[4197]'h4197).toNat := by assumption
          rw [hmv_def, hte_def] at hnot; exact Nat.lt_of_not_le hnot
        generalize hv_def : (lit >>> (1 : Nat)) = v
        have hv_n : v.toNat = lit.toNat / 2 := (show lit >>> 1#32 = v from hv_def) ▸
          fa1_bv32_lshr1 lit
        have hv_lt : v.toNat < mv.toNat := hv_n ▸ n_div2_lt hlit_lt
        have hln_lt := fa1_bv32_xor1_lt lit hlit_lt
        have hv0_n := fa1_k6_off_add mv lit (k := 9) hmv_hi (of_decide_eq_true rfl)
          (n_lt_u30 2 hlit_lt hmv_hi rfl)
        have hv1_n := fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9) hmv_hi (of_decide_eq_true rfl)
          (n_lt_u30 2 hln_lt hmv_hi rfl)
        have hlv_n : (4224#32 + v).toNat = 4224 + v.toNat := by
          simpa using fa1_k6_off_add mv v (k := 0) hmv_hi (of_decide_eq_true rfl)
            (n_lt_u30 1 (k_mul1 hv_lt) hmv_hi rfl)
        have hv0_lt : (4224#32 + 9#32 * (scr[4214]'h4214) + lit).toNat < scr.length := by
          rw [hmv_def, hv0_n]; exact k_reg_lt_len 9 2 hlit_lt hfit rfl
        have hv1_lt : (4224#32 + 9#32 * (scr[4214]'h4214) + (lit ^^^ 1#32)).toNat < scr.length := by
          rw [hmv_def, hv1_n]; exact k_reg_lt_len 9 2 hln_lt hfit rfl
        have hlv_lt : (4224#32 + (lit >>> (1 : Nat))).toNat < scr.length := by
          rw [hv_def, hlv_n]; exact Nat.lt_of_lt_of_le (k_reg0_lt_reg 47 hv_lt rfl) hfit
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m3 pk3 hpk3 _ _
            have hpk1' : pk1 = scr.set (4224 + 9 * mv.toNat + lit.toNat) 1#32 := by
              simpa only [hmv_def] using hpk1
            have hpk2' : pk2 = pk1.set (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 2#32 := by
              simpa only [hmv_def] using hpk2
            have hpk1_len : pk1.length = scr.length := by rw [hpk1', List.length_set]
            have hpk2_len : pk2.length = scr.length := by rw [hpk2', List.length_set, hpk1_len]
            have hpk3_len : pk3.length = scr.length := by rw [hpk3, List.length_set, hpk2_len]
            have h4195_pk2 : 4195 < pk2.length := hpk2_len ▸ k_hdr_lt hfit rfl
            have hpk3' : pk3 = pk2.set (4224 + lit.toNat / 2) (pk2[4195]'h4195_pk2) := by
              have hidx_v : (4224 + (lit >>> (1 : Nat)).toNat) % 2 ^ 32 = 4224 + lit.toNat / 2 := by
                rw [hv_def, hv_n]
                exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (n_div2_lt hlit_lt)
                  4224) (Nat.le_trans (Nat.add_le_add_left hmv_hi 4224) (of_decide_eq_true rfl)))
              simpa only [hidx_v, show 4224 + v.toNat = 4224 + lit.toNat / 2 by rw [hv_n],
                ← hpk2'] using hpk3
            rcases assign_pre3_ok (te := te) hmv_lo hlit_lt hfit hpk1' hpk2' hpk3' with
              ⟨hpk2_4195, hpre3⟩
            have hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk3 ⋆ R) m3 := by framecalc
            dsimp only
            have hc := hCont mv te (pk2[4195]'h4195_pk2) pk3 m3 hmv_eq hte_eq hpk2_4195.symm
              hmv_lo hmv_hi hlit_lt hte_lt hfit hpk3_len hpre3 hm3
            rwa [← hmv_def, ← hte_def, hv_def] at hc

/-- FrameCalc WP soundness proof of `kissat_def_kitten_assign` against `defKittenAssignSpec`. -/
public theorem kissat_def_kitten_assign_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec) :
    ∀ a m Q X, defKittenAssignSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_body a m Q X := by
  rintro ⟨hp, lit, rsn_cid, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hlen_lt := fidK6BufOk_len_lt hok
  have hnoop : (2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ lit.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat) → Q () m := fun hbad =>
    hQ scr m hok
      ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
       fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
       fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩ (Nat.le_refl _)
      (fun hpre => by
        have hnv_le := hpre.1.1; have hlt := hpre.2.2.2.2.2.1
        have hte_lt_nv := dk6_te_lt_nv_of_unass hpre.2.2.2.2.1 hlt hpre.2.2.2.2.2.2.1
        exact hbad.elim (fun h1 => absurd (n_lt_mul2 hlt hnv_le) (Nat.not_lt.mpr h1))
          (fun h2 => absurd (Nat.lt_of_lt_of_le hte_lt_nv hnv_le) (Nat.not_lt.mpr h2))) hm
  unfold Func.wp; rw [assignPrologueSub_eq]; refine assign_prologue_wp hok hm hnoop ?_
  intro mv te clvl pk3 m3 hmv_eq hte_eq hclvl_eq hmv_lo hmv_hi hlit_lt hte_lt hfit
    hpk3_len hpre3 hm3
  let v := lit >>> 1#32; have hv_n : v.toNat = lit.toNat / 2 := fa1_bv32_lshr1 lit
  have hdv := n_div2_lt hlit_lt; have hv_lt : v.toNat < mv.toNat := hv_n ▸ hdv
  have hal_le := hok.2.2.2.2.2.1; have hacap_u30 := k_acap_u30 hfit hlen_lt
  have hmid_skip : ∀ (scra : List (BitVec 32)), AssignPreKeep scr mv lit te scra →
      AssignMid scr mv lit rsn_cid rsn_cid scra := fun _ hka =>
    assignMid_of_preKeep hmv_eq hok hlit_lt hka
  refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st mj => AssignMid scr mv lit rsn_cid st.1 st.2 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj) ?_ ?_
  · rintro _ ⟨rsn', scrm⟩ mm ⟨hmid, hmm⟩
    dsimp only at hmid hmm; rw [Blocks.get_here]; have hlm := hmid.frame.1
    have hrs_n : (4224#32 + mv + v).toNat = 4224 + mv.toNat + v.toNat := by
      simpa using fa1_k6_off_add mv v (k := 1) hmv_hi (of_decide_eq_true rfl)
        (n_lt_u30 1 (k_mul1 hv_lt) hmv_hi rfl)
    have htr_n := fa1_k6_off_add mv te (k := 5) hmv_hi (of_decide_eq_true rfl)
      (n_lt_u30 1 (k_mul1 hte_lt) hmv_hi rfl)
    have hfl_n := fa1_k6_off_add mv v (k := 6) hmv_hi (of_decide_eq_true rfl)
      (n_lt_u30 1 (k_mul1 hv_lt) hmv_hi rfl)
    have hrs_lt : (4224#32 + mv + v).toNat < scrm.length :=
      hlm ▸ hrs_n ▸ Nat.lt_of_lt_of_le (k_reg1_lt_reg 47 hv_lt rfl) hfit
    have htr_lt : (4224#32 + 5#32 * mv + te).toNat < scrm.length :=
      hlm ▸ htr_n ▸ k_reg_lt_len 5 1 (k_mul1 hte_lt) hfit rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i _ pka hpka _ _ _ pkb hpkb _ _ _ pkc hpkc _ _
        have hlc : pkc.length = scrm.length := by
          rw [hpkc, hpkb, hpka, List.length_set, List.length_set, List.length_set]
        refine wp_join0 (fun mj => ∃ scrj : List (BitVec 32), scrj.length = scrm.length ∧
            (∀ idx < scrm.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
              idx ≠ 4224 + mv.toNat + lit.toNat / 2 → idx ≠ 4224 + 5 * mv.toNat + te.toNat →
              scrj[idx]? = scrm[idx]?) ∧
            scrj[4224 + mv.toNat + lit.toNat / 2]? = some rsn' ∧
            scrj[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit ∧
            scrj[fkhTrlEnd]?.getD 0#32 = te + 1#32 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj) ?_ ?_
        · rintro _ mj ⟨scrj, hlj, hprj, hrsj, htrj, htej, hmj⟩
          have hfl_lt : (4224#32 + 6#32 * mv + v).toNat < scrj.length :=
            hlj ▸ hlm ▸ hfl_n ▸ k_reg_lt_len 6 1 (k_mul1 hv_lt) hfit rfl
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun nfl => (nfl, ()))
                (fun nfl => (nfl &&& 2#32) =
                  (scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) ?_ ?_
              · intro _ nfl hnfl
                sym =>
                  fsteps
                  ftactic =>
                    rename_i pkf hpkf _ _
                    change pkf = scrj.set (4224 + 6 * mv.toNat + lit.toNat / 2) nfl at hpkf
                    rcases assign_commit_finish (scr' := pkf) hmv_eq hte_eq hok hlit_lt hte_lt hmid
                      (by rw [hpkf, List.length_set, hlj])
                      (fun idx hi h1 h2 h3 h4 h5 => by
                        rw [hpkf, List.getElem?_set_ne h5.symm]; exact hprj idx hi h1 h2 h3 h4)
                      (by rw [hpkf, List.getElem?_set_ne (Nat.ne_of_gt (k_reg1_lt_reg 6 hdv rfl))]
                          exact hrsj)
                      (by rw [hpkf, List.getElem?_set_ne (k_reg_ne_hi 5 1 6 (k_mul1 hte_lt) rfl)]
                          exact htrj)
                      (by rw [hpkf, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl)).symm]
                          exact htej)
                      (by rw [hpkf, List.getElem?_set_self
                            (hlj ▸ hlm ▸ k_reg_lt_len 6 1 (k_mul1 hdv) hfit rfl)]; exact hnfl)
                      with ⟨hbuf', hfr', hnu', hsem'⟩
                    exact hQ pkf _ hbuf' hfr' hnu' hsem' (by framecalc)
              · intro Jf hJf
                have hfl_m := hlm ▸ k_reg_lt_len 6 1 (k_mul1 hdv) hfit rfl
                have hfl_eq : scrj[4224 + 6 * mv.toNat + lit.toNat / 2]'(hlj ▸ hfl_m) =
                    scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 := by
                  have h1 := hprj _ hfl_m (k_hdr_ne_reg (k_dlt rfl)).symm
                    (k_hdr_ne_reg (k_dlt rfl)).symm (Nat.ne_of_gt (k_reg1_lt_reg 6 hdv rfl))
                    (k_reg_ne_hi 5 1 6 (k_mul1 hte_lt) rfl)
                  rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1,
                    List.getElem?_eq_getElem hfl_m]; rfl
                sym =>
                  fsteps
                  · ftactic => rw [hfl_eq]; exact bit2_or1 _
                  · ftactic => rw [hfl_eq]; exact bit2_andnot1 _
        · intro J0 hJ0
          change pka = scrm.set (4224 + mv.toNat + lit.toNat / 2) rsn' at hpka
          change pkb = pka.set (4224 + 5 * mv.toNat + te.toNat) lit at hpkb
          change pkc = pkb.set 4197 (te + 1#32) at hpkc
          have hlen6 : 4224 + 6 * mv.toNat ≤ scrm.length :=
            hlm ▸ Nat.le_trans (k_base_le (of_decide_eq_true rfl))
              (Nat.le_trans (Nat.le_add_right _ _) hfit)
          rcases assign_pkc_ok hmv_lo hlit_lt hte_lt hlen6 hpka hpkb hpkc with
            ⟨hpkc_base, hpkc_rs, hpkc_tr, hpkc_te⟩
          sym =>
            fsteps
            · ftactic =>
                rename_i pkd hpkd _ _
                refine ⟨pkd, by rw [hpkd, List.length_set, hlc], fun idx hi h1 h2 h3 h4 => by
                    rw [hpkd, List.getElem?_set_ne (show 4198 ≠ idx from Ne.symm h2)]
                    exact hpkc_base idx hi h1 h3 h4,
                  by rw [hpkd, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl))]; exact hpkc_rs,
                  by rw [hpkd, List.getElem?_set_ne (k_hdr_ne_reg (k_dlt rfl))]; exact hpkc_tr,
                  by rw [hpkd, List.getElem?_set_ne (k_dne rfl)]; exact hpkc_te, by framecalc⟩
            · ftactic => exact ⟨pkc, hlc, fun idx hi h1 _ h3 h4 => hpkc_base idx hi h1 h3 h4,
                hpkc_rs, hpkc_tr, hpkc_te, by framecalc⟩
  · intro Jd hJd
    have hJd_skip : ∀ (scra : List (BitVec 32)) (ma : Mem 64), AssignPreKeep scr mv lit te scra →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma → Jd (rsn_cid, ()) ma :=
      fun scra ma hka hma => hJd (rsn_cid, scra) ma ⟨hmid_skip scra hka, hma⟩
    open FC.Head in
    refine scr_jnz_eq_imm (fun hlvl0 => scr_jnz_ne (fun hrsn_ne => ?_)
        (fun _ => head_wp_jump rfl rfl (hJd_skip pk3 m3 hpre3 hm3)))
      (fun _ => head_wp_jump rfl rfl (hJd_skip pk3 m3 hpre3 hm3))
    have hlvl0_s := hclvl_eq.trans hlvl0
    refine head_wp_shl_imm rfl rfl <|
      scr_imm_load_wp (n := 4193) rfl (hpk3_len ▸ k_hdr_lt hfit rfl) hm3 <|
      assign_mid_inv_fwd Jd (fun r' s' m' hm' hm'm => hJd (r', s') m' ⟨hm', hm'm⟩) _ _
        fun J1 hJ1 =>
      scr_jnz_ult (fun hrsn_lt => scr_jnz_ult (fun hnc_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ1 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3)))
        (fun _ => head_wp_jump rfl rfl (hJ1 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
    have hmc_n : (mv <<< (2 : Nat)).toNat = 4 * mv.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
        Nat.mod_eq_of_lt (n_mul_lt_u32 4 hmv_hi rfl)]
    let nc := pk3[4193]'(hpk3_len ▸ k_hdr_lt hfit rfl)
    change rsn_cid.toNat < nc.toNat at hrsn_lt; change nc.toNat < (mv <<< (2 : Nat)).toNat at hnc_lt
    rw [hmc_n] at hnc_lt; have hrsn_4 := Nat.lt_trans hrsn_lt hnc_lt
    have hnc_eq : nc = scr[fkhNc]?.getD 0#32 := pk_getElem hpre3 _ (pk_hdr hfit hpre3 (k_dlt rfl))
    have hi33 := scr_reg_lt_ac 33 4 hrsn_4 (hpk3_len ▸ hfit)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      scr_off_load_wp (scr_off_k_add_lt 33 hi33 (hpk3_len ▸ hlen_lt)) hi33 hm3 <|
      head_wp_and rfl rfl <| assign_mid_inv_fwd J1 hJ1 _ _ fun J2 hJ2 =>
      scr_jnz_ugt_imm (fun hrsz_gt1 => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ2 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
    let rsz := (pk3[4224 + 33 * mv.toNat + rsn_cid.toNat]'hi33) &&& 0xFFFF#32
    change 1 < rsz.toNat at hrsz_gt1; have hrsz_le : rsz.toNat ≤ 65535 := scr_bv32_and_ffff_le _
    have hrsz_eq : rsz = scr[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32 :=
      congrArg (· &&& 0xFFFF#32) (pk_getElem hpre3 _ (pk_reg hfit hlit_lt hpre3 33 4 hrsn_4 rfl))
    have hi29 := scr_reg_lt_ac 29 4 hrsn_4 (hpk3_len ▸ hfit)
    refine scr_imm_load_wp (n := 4206) rfl (hpk3_len ▸ k_hdr_lt hfit rfl) hm3 <|
      scr_off_load_wp (scr_off_k_add_lt 29 hi29 (hpk3_len ▸ hlen_lt)) hi29 hm3 <|
      scr_imm_load_wp (n := 4207) rfl (hpk3_len ▸ k_hdr_lt hfit rfl) hm3 <|
      head_wp_shl_imm rfl rfl ?_
    let off := pk3[4206]'(hpk3_len ▸ k_hdr_lt hfit rfl)
    let roff := pk3[4224 + 29 * mv.toNat + rsn_cid.toNat]'hi29
    let acap := pk3[4207]'(hpk3_len ▸ k_hdr_lt hfit rfl)
    have hoff_eq : off = scr[fkhAlen]?.getD 0#32 :=
      pk_getElem hpre3 _ (pk_hdr hfit hpre3 (k_dlt rfl))
    have hroff_eq : roff = scr[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32 :=
      pk_getElem hpre3 _ (pk_reg hfit hlit_lt hpre3 29 4 hrsn_4 rfl)
    have hacap_eq : acap = scr[fkhAcap]?.getD 0#32 :=
      pk_getElem hpre3 _ (pk_hdr hfit hpre3 (k_dlt rfl))
    have hcb_rsn := hok.2.2.2.2.2.2 rsn_cid.toNat (hnc_eq ▸ hrsn_lt)
    dsimp only at hcb_rsn; rw [hmv_eq] at hcb_rsn
    refine assign_mid_inv_fwd J2 hJ2 _ _ fun J3 hJ3 =>
      head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      scr_jnz_ule (fun hoff_fit_raw => head_wp_add rfl rfl <|
        scr_jnz_ule (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ3 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3)))
        (fun _ => head_wp_jump rfl rfl (hJ3 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
    have hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat := by
      dsimp only [Arg.val] at hoff_fit_raw
      change ((off + 1#32) + rsz).toNat ≤ acap.toNat at hoff_fit_raw
      have ho := Nat.lt_of_le_of_lt (hoff_eq ▸ hal_le) hacap_u30
      have h1 := scr_bv32_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right ho 1)
        (of_decide_eq_true rfl))
      have hs : (off + 1#32).toNat + rsz.toNat < 2 ^ 32 := by
        rw [h1]; exact Nat.lt_of_lt_of_le
          (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right ho 1) hrsz_le) (of_decide_eq_true rfl)
      rwa [scr_bv32_add hs, h1, hacap_eq] at hoff_fit_raw
    have hroff_fit : roff.toNat + rsz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat :=
      hroff_eq ▸ hrsz_eq ▸ hcb_rsn.1
    refine wp_loop_break_group (brkTs := [i32, i32, .bool]) (lpTs := [i32, i32])
      (fun p mb => ∃ scrb,
        D7bLoopInv scr mv lit te rsn_cid roff off nc rsz p.1 p.2.1 p.2.2.1 scrb ∧
        (p.2.2.1 = true → p.2.1 = rsz) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
      (fun rem p ml => ∃ scrl,
        D7bLoopInv scr mv lit te rsn_cid roff off nc rsz p.1 p.2.1 true scrl ∧
        rem = rsz.toNat - p.2.1.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml) ?_ ?_ ?_
    · rintro _ ⟨nant, j, au, ⟨⟩⟩ mb ⟨scrb, hinvb, hj_done, hmb⟩
      rw [Blocks.get_here]; refine assign_mid_inv_fwd J3 hJ3 _ _ fun J4 hJ4 => ?_
      refine head_wp_jnz rfl (fun hau => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ4 rsn_cid scrb _ (hmid_skip scrb hinvb.pre) hmb))
      have hj_eq := hj_done hau; subst hj_eq; subst hau; have hlb := hinvb.pre.len
      refine wp_call_of_spec _ _ (hTicks _ _ _ X ⟨h, scrb, R, hlb ▸ fidK6BufOk_min_len hok,
        hmb, fun tk' m_tk hm_tk => ?_⟩)
      have hsc_tk_len : (scrb.set fkhTicks tk').length = scr.length := by rw [List.length_set, hlb]
      have hoff_lt_ac : off.toNat < (scr[fkhAcap]?.getD 0#32).toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hoff_fit
      have hoff1_lt_ac : off.toNat + 1 < (scr[fkhAcap]?.getD 0#32).toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_trans (k_dlt rfl : 0 < 1) hrsz_gt1))
          hoff_fit
      have hi_off : 4224 + 47 * mv.toNat + off.toNat < (scrb.set fkhTicks tk').length :=
        hsc_tk_len ▸ k_ar_lt_len hoff_lt_ac hfit
      have hi_off1_s : 4224 + 47 * mv.toNat + off.toNat + 1 < scr.length :=
        k_ar2_lt_len hoff1_lt_ac hfit
      have hi29_nc := scr_reg_lt_ac 29 4 hnc_lt hfit
      have hi33_nc := scr_reg_lt_ac 33 4 hnc_lt hfit; have hi37_nc := scr_reg_lt_ac 37 4 hnc_lt hfit
      refine scr_off_store_wp (scr_off_k_add_lt 47 hi_off (hsc_tk_len ▸ hlen_lt)) hi_off hm_tk
        fun m1 hm1 => head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_ptr_wp (n := 4224 + 47 * mv.toNat + off.toNat + 1) (by
          dsimp only [Arg.val]
          exact scr_off_k_add2 (mv := mv) (a := off) (b := 1#32) 47 (n_lt_u32 hi_off1_s hlen_lt)) <|
        scr_store_at_wp (by rw [List.length_set, hsc_tk_len]; exact hi_off1_s) hm1 fun m2 hm2 =>
        scr_imm_ptr_wp (n := fkhAlen) rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_store_at_wp (by simp only [List.length_set, hsc_tk_len]; exact k_hdr_lt hfit rfl)
          hm2 fun m3 hm3 =>
        scr_off_store_wp (scr_off_k_add_lt 29 hi29_nc hlen_lt)
          (by simp only [List.length_set, hsc_tk_len]; exact hi29_nc) hm3 fun m4 hm4 =>
        head_wp_add rfl rfl <| scr_ptr_wp (scr_off_k_add_lt 33 hi33_nc hlen_lt) <|
        head_wp_or rfl rfl <| scr_store_at_wp
          (by simp only [List.length_set, hsc_tk_len]; exact hi33_nc) hm4 fun m5 hm5 =>
        scr_off_store_wp (scr_off_k_add_lt 37 hi37_nc hlen_lt)
          (by simp only [List.length_set, hsc_tk_len]; exact hi37_nc) hm5 fun m6 hm6 =>
        scr_imm_ptr_wp (n := fkhNc) rfl <| head_wp_add rfl rfl <|
        scr_store_at_wp (by simp only [List.length_set, hsc_tk_len]; exact k_hdr_lt hfit rfl)
          hm6 fun m7 hm7 =>
        scr_imm_load_wp (n := fkhNunits) rfl
          (by simp only [List.length_set, hsc_tk_len]; exact k_hdr_lt hfit rfl) hm7 ?_
      rcases assign_d7b_scr7_mid (tk' := tk') hmv_eq hok hlit_lt hlvl0_s hrsn_ne hnc_eq hoff_eq
        hroff_eq hrsz_eq hrsn_lt hnc_lt hoff_fit hinvb with ⟨hlen7, hnu_gd, hmid7, hmid7_push⟩
      let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
      have hnu_lt7 : fkhNunits < scr7.length := hlen7 ▸ k_hdr_lt hfit rfl
      have hnu_val : scr7[fkhNunits]'hnu_lt7 = scr[fkhNunits]?.getD 0#32 := by
        rw [← hnu_gd, List.getElem?_eq_getElem hnu_lt7]; rfl
      have hmax_o := scr_bv32_shl1_nat (n_mul_lt_u32 2 hmv_hi rfl)
      refine wp_join0 (fun mf => ∃ scrf, AssignMid scr mv lit rsn_cid nc scrf ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf)
        (fun _ mf hmf => by
          rcases hmf with ⟨scrf, hmf_mid, hmf⟩
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ4 nc scrf mf hmf_mid hmf))
        (fun Jnu hJnu => scr_jnz_ult (fun hnu_lt => ?_)
          (fun _ => head_wp_jump rfl rfl (hJnu m7 ⟨scr7, hmid7, hm7⟩)))
      change (scr7[fkhNunits]'hnu_lt7).toNat < (mv <<< (1 : Nat)).toNat at hnu_lt
      rw [hmax_o, hnu_val] at hnu_lt; have hi41 := scr_reg_lt_ac 41 2 hnu_lt (hlen7 ▸ hfit)
      refine scr_off_store_wp (n := 4224 + 41 * mv.toNat + (scr[fkhNunits]?.getD 0#32).toNat)
        (by dsimp only [Arg.val]
            change (4224#32 + 41#32 * mv + scr7[fkhNunits]'hnu_lt7).toNat = _
            rw [hnu_val]; exact scr_off_k_add_lt 41 hi41 (hlen7 ▸ hlen_lt)) hi41 hm7 fun m8 hm8 =>
        scr_imm_ptr_wp (n := fkhNunits) rfl <| head_wp_add rfl rfl <|
        scr_store_at_wp (by rw [List.length_set, hlen7]; exact k_hdr_lt hfit rfl) hm8 fun m9 hm9 =>
        head_wp_jump rfl rfl (hJnu m9 ⟨_, ?_, hm9⟩)
      change AssignMid scr mv lit rsn_cid nc
        ((scr7.set (4224 + 41 * mv.toNat + (scr[fkhNunits]?.getD 0#32).toNat) nc).set
          fkhNunits (scr7[fkhNunits]'hnu_lt7 + 1#32))
      rw [hnu_val]; exact hmid7_push hnu_lt
    · rintro Je Lt rem ⟨nant, j, ⟨⟩⟩ ml hJe hLt ⟨scrl, hinvl, hrem, hml⟩
      subst hrem; rw [Blocks.get_here]; have hll := hinvl.pre.len
      refine scr_jnz_ult (fun hj_lt => ?_)
        (fun hj_ge => head_wp_jump rfl rfl (hJe (nant, j, true, ()) ml
          ⟨scrl, hinvl, fun _ => BitVec.eq_of_toNat_eq (Nat.le_antisymm hinvl.j_le hj_ge), hml⟩))
      change j.toNat < rsz.toNat at hj_lt
      have hj1 := scr_bv32_add1 (n_add1_lt_u32 hj_lt hrsz_le)
      have hi_ol_s : 4224 + 47 * mv.toNat + roff.toNat + j.toNat < scr.length :=
        k_ar2_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hroff_fit) hfit
      have hi_ol := hll ▸ hi_ol_s
      refine scr_add2_load_wp
        (scr_off_k_add2 (mv := mv) (a := roff) (b := j) 47 (n_lt_u32 hi_ol_s hlen_lt)) hi_ol hml ?_
      let ol := scrl[4224 + 47 * mv.toNat + roff.toNat + j.toNat]'hi_ol
      have hol_sem := d7b_ol_sem hmv_eq hlit_lt hnc_eq hroff_eq hrsz_eq hrsn_lt hj_lt hinvl hi_ol
      refine wp_join_state (ts := [i32, .bool]) (α := BitVec 32 × List (BitVec 32))
        (fun st => (st.1, true, ()))
        (fun st mj => D7bLoopInv scr mv lit te rsn_cid roff off nc rsz st.1 (j + 1#32) true st.2 ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj)
        (fun _ st mj hst => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hLt (rsz.toNat - (j + 1#32).toNat)
            (st.1, j + 1#32, ()) mj (n_sub_lt hj_lt hj1) ⟨st.2, hst.1, rfl, hst.2⟩))
        fun Jstep hJstep => scr_jnz_ne (fun hol_ne => ?_)
          (fun hol_eq => head_wp_jump rfl rfl (hJstep (nant, scrl) ml
            ⟨d7b_loop_step_skip hinvl hj_lt hrsz_le
              (fun hcl => by rw [← hol_sem hcl]; exact hol_eq), hml⟩))
      have hfail := hJe (nant, j, false, ()) ml
        ⟨scrl, d7b_loop_step_fail hinvl, (fun h => by cases h), hml⟩
      refine head_wp_lshr_imm rfl rfl <|
        scr_jnz_ult (fun hov_lt => ?_) (fun _ => head_wp_jump rfl rfl hfail)
      have hov_n := scr_bv32_lshr1_nat ol; change (ol >>> (1 : Nat)).toNat < mv.toNat at hov_lt
      have hi_rsn : 4224 + mv.toNat + (ol >>> (1 : Nat)).toNat < scrl.length :=
        hll ▸ Nat.lt_of_lt_of_le (k_reg1_lt_reg 47 hov_lt rfl) hfit
      refine scr_off_load_wp
        (scr_off1_add hmv_hi (n_lt_u30 1 (k_mul1 hov_lt) hmv_hi rfl)) hi_rsn hml ?_
      let orsn := scrl[4224 + mv.toNat + (ol >>> (1 : Nat)).toNat]'hi_rsn
      have horsn_eq : orsn = scr[4224 + mv.toNat + ol.toNat / 2]?.getD 0#32 := by
        rw [← hov_n]; exact pk_getElem hinvl.pre hi_rsn
          (Nat.one_mul mv.toNat ▸ pk_reg hfit hlit_lt hinvl.pre 1 1 (k_mul1 hov_lt) rfl)
      refine scr_jnz_ult (fun hnant_lt => scr_jnz_ult (fun horsn_lt => ?_)
          (fun _ => head_wp_jump rfl rfl hfail)) (fun _ => head_wp_jump rfl rfl hfail)
      change nant.toNat < rsz.toNat at hnant_lt; change orsn.toNat < nc.toNat at horsn_lt
      have horsn_4 := Nat.lt_trans horsn_lt hnc_lt
      have hi33_o := scr_reg_lt_ac 33 4 horsn_4 (hll ▸ hfit)
      refine scr_off_load_wp (scr_off_k_add_lt 33 hi33_o (hll ▸ hlen_lt)) hi33_o hml <|
        head_wp_and rfl rfl <| scr_jnz_eq_imm (fun hsz1 => ?_)
          (fun _ => head_wp_jump rfl rfl hfail)
      have hi_dst_s : 4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat < scr.length :=
        k_ar3_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnant_lt _) hoff_fit) hfit
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_off_store_wp (by dsimp only [Arg.val]; exact d7b_dst_idx (n_lt_u32 hi_dst_s hlen_lt))
          (hll ▸ hi_dst_s) hml fun m_st hm_st => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl (hJstep (nant + 1#32, _) m_st ⟨?_, hm_st⟩)
      refine d7b_loop_step_push hmv_lo hmv_hi hlit_lt hfit hoff_eq hoff_fit hrsz_le
        hinvl hj_lt hnant_lt horsn_lt fun hcl => ?_
      have hmeta_o : scrl[4224 + 33 * mv.toNat + orsn.toNat]'hi33_o =
          scr[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 :=
        pk_getElem hinvl.pre hi33_o (pk_reg hfit hlit_lt hinvl.pre 33 4 horsn_4 rfl)
      rw [← hol_sem hcl]; refine ⟨hov_n ▸ hov_lt, horsn_eq, ?_⟩
      change (scr[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1
      rw [← hmeta_o]; exact congrArg BitVec.toNat hsz1
    · intro _ Lt _ hLt
      exact head_wp_jump rfl rfl (hLt rsz.toNat (1#32, 0#32, ()) _
        ⟨pk3, ⟨hpre3, Nat.le_refl _, Nat.le_of_lt hrsz_gt1, Nat.zero_le _,
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 1),
          fun _ _ k h => absurd h (Nat.not_lt_zero k)⟩, by simp, hm3⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
