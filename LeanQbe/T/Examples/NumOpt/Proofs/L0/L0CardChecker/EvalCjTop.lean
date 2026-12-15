/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.EvalCjTop`: WP Proof for `l0c1_eval_cj_top` (`<= std3`)

Verifies `l0c1_eval_cj_top` (`bwen_l0_card_checker.h:774-865`), establishing `EvalCjTopPost`
from pre-filled `st->cj_buf` and `st->tile_f64[L0C1_TF_SCR_FIT]`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.EvalCjTop

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Nat Micro-Kit, Helpers & Column-Scan Invariant (`EvalScanInv`) -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1
private theorem n_lt_16mul {a p : Nat} (ha : a < p) : a < l0c1TileB * p :=
  Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_left p (d_true rfl : 0 < 16))
private theorem n_align8_le_16392 {p : Nat} (hp : p ≤ 16384) : bwenAlign8 p ≤ 16392 :=
  Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hp 7)))
    (d_true rfl)
private theorem bv64_add1_16k {x : BitVec 64} (h : x.toNat ≤ 16384) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) (d_true rfl : 16385 < 2 ^ 64))
private theorem bv64_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ _ from h))]; rfl
private theorem eval_bv8_w32_toNat (a : BitVec 8) : (BitVec.setWidth 32 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32))]
private theorem eval_bv8_sub3_toNat {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 a - 3#32)).toNat = a.toNat - 3 := by
  have hsub : (BitVec.setWidth 32 a - 3#32).toNat = a.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [eval_bv8_w32_toNat]; exact h3)),
      eval_bv8_w32_toNat]; rfl
  rw [BitVec.toNat_setWidth, hsub,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans a.isLt (d_true rfl)))]
private theorem eval_bv8_eq0_of_lt3 {a : BitVec 8} (h3 : a.toNat < 3) (h1 : a ≠ 1#8)
    (h2 : a ≠ 2#8) : a = 0#8 := by
  match h0 : a.toNat with
  | 0 => exact BitVec.eq_of_toNat_eq h0
  | 1 => exact absurd (BitVec.eq_of_toNat_eq h0) h1
  | 2 => exact absurd (BitVec.eq_of_toNat_eq h0) h2
  | _ + 3 => exact absurd (h0 ▸ h3) (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

private theorem eval_join_same {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem eval_join_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

private theorem eval_bv8_eq_of_w32 {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b :=
  BitVec.eq_of_toNat_eq (by have h' := congrArg BitVec.toNat h; rwa [eval_bv8_w32_toNat,
    eval_bv8_w32_toNat] at h')

private theorem eval_bv8_ne_of_w32 {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)

private theorem eval_i8_row_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left
    (Nat.le_sub_of_add_le' (Nat.succ_mul r stride ▸ Nat.mul_le_mul_right stride hr))

private theorem eval_i8_row_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem eval_finSum_step {n g : Nat} (hg : g < n) (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin n => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  rw [show f ⟨g, hg⟩ = finSum (fun k : Fin n => if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0) from
      (finSum_ite_eq ⟨g, hg⟩ _).symm, ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k.val = g
  · have hkf : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkf; simp; exact (Rat.zero_add _).symm
  · have hne : k ≠ ⟨g, hg⟩ := fun h => hkg (congrArg Fin.val h)
    have hiff : (k.val < g + 1) ↔ (k.val < g) :=
      ⟨fun h => n_lt_succ_ne h hkg, Nat.lt_succ_of_lt⟩
    simp [hne, hiff]; exact (Rat.add_zero _).symm

private theorem eval_finSum_lt_zero {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < 0 then f k else 0) = 0 := by
  have hz : (fun k : Fin n => if k.val < 0 then f k else 0) = fun _ => 0 :=
    funext fun _ => by simp
  rw [hz]; exact finSum_zero

private theorem eval_finSum_lt_full {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < n then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]

private theorem eval_max_zero_eq_zero {x : Rat} (hx : x ≤ 0) : max (0 : Rat) x = 0 := by
  change (if (0 : Rat) ≤ x then x else 0) = 0
  by_cases h : (0 : Rat) ≤ x <;> simp only [h, ↓reduceIte] <;> grind

private theorem eval_bit64Test_eq_raw (mm : BitVec 64) (g : Nat) :
    bit64Test mm g = (((mm >>> g) &&& 1#64) == 1#64) := by
  cases h : bit64Test mm g with
  | true => exact (beq_iff_eq.mpr ((bit64Test_eq_true mm g).mp h)).symm
  | false =>
    cases h2 : (((mm >>> g) &&& 1#64) == 1#64) with
    | false => rfl
    | true =>
      have ht := (bit64Test_eq_true mm g).mpr (beq_iff_eq.mp h2)
      rw [h] at ht; cases ht

private theorem eval_add_max_le {ch cj l mu lm dh chN : Rat}
    (hlm : lm ≤ l + mu) (hdh : cj - lm ≤ dh) (hdh0 : 0 ≤ dh) (hadd : ch + dh ≤ chN) :
    ch + max 0 (cj - l - mu) ≤ chN := by
  change ch + (if (0 : Rat) ≤ cj - l - mu then cj - l - mu else 0) ≤ chN
  by_cases h : (0 : Rat) ≤ cj - l - mu <;> simp only [h, ↓reduceIte] <;> grind

private theorem eval_add_max_le_self {ch cj l mu lm dh : Rat}
    (hlm : lm ≤ l + mu) (hdh : cj - lm ≤ dh) (hdh0 : dh ≤ 0) :
    ch + max 0 (cj - l - mu) ≤ ch := by
  change ch + (if (0 : Rat) ≤ cj - l - mu then cj - l - mu else 0) ≤ ch
  by_cases h : (0 : Rat) ≤ cj - l - mu <;> simp only [h, ↓reduceIte] <;> grind

private theorem eval_wp_ro_lam0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    {flags lam0Ptr compPtr : BitVec 64} {lam0Ws compWs : List (BitVec 64)}
    {P R : Mem 64 → Prop}
    (hm : (P ⋆ R) m) (hRo : L0C1DualRo flags lam0Ptr compPtr lam0Ws compWs R)
    (h : (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) → wp Γ Q X e m) : wp Γ Q X e m :=
  h (dualRo_lift hm hRo).1

private theorem eval_wp_ro_comp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    {flags lam0Ptr compPtr : BitVec 64} {lam0Ws compWs : List (BitVec 64)}
    {P R : Mem 64 → Prop}
    (hm : (P ⋆ R) m) (hRo : L0C1DualRo flags lam0Ptr compPtr lam0Ws compWs R)
    (hcd : l0c1HasCompDist flags = true)
    (h : (∃ Rc, (array64 compPtr compWs ⋆ Rc) m) → wp Γ Q X e m) : wp Γ Q X e m :=
  h ((dualRo_lift hm hRo).2 hcd)

private theorem eval_gt0_false_le {x : BitVec 64}
    (hxF : f64IsFinite x = true) (hf : fcmpLeaf .gt .d x 0#64 = false) : f64ValRat x ≤ 0 := by
  refine Classical.byContradiction fun h => ?_
  have hgt := (fcmpLeaf_gt_zero_iff hxF).mpr (by grind)
  rw [hgt] at hf; cases hf

private theorem eval_gt_false_le {a b : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hf : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  refine Classical.byContradiction fun h => ?_
  have hgt := (fcmpLeaf_eq_rat_gt haF hbF).mpr (by grind)
  rw [hgt] at hf; cases hf

private theorem eval_lt_false_ge {a b : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hf : fcmpLeaf .lt .d a b = false) : f64ValRat b ≤ f64ValRat a := by
  refine Classical.byContradiction fun h => ?_
  have hlt := (fcmpLeaf_eq_rat_lt haF hbF).mpr (by grind)
  rw [hlt] at hf; cases hf

/-- Column-scan invariant for `l0c1_eval_cj_top` (`jLim ≤ P.p`), using backward-finiteness
conditions on `fixLam0` and `conjHi` (resolved via `iv_is_finite(d_lo)` in the tail). -/
private def EvalScanInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (compId : Fin P.p → Nat) (nd : L0C1Node P.p) (mu : Rat)
    (jLim : Nat) (k1 fixLam0 conjHi : BitVec 64)
    (clg mmax mcnt cjWs tmpBeta : List (BitVec 64)) : Prop :=
  k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jLim) && (nd.raw k == 2#8)) ∧
  (∀ k : Fin P.p, k.val < jLim → nd.raw k ≠ 1#8 →
    f64IsFinite (cjWs.getD k.val 0#64) = true) ∧
  (∀ k : Fin P.p, k.val < jLim → nd.raw k = 0#8 →
    f64IsFinite (tmpBeta.getD k.val 0#64) = true ∧
    0 ≤ f64ValRat (tmpBeta.getD k.val 0#64) ∧
    f64ValRat (cjWs.getD k.val 0#64) - lam0 k - mu ≤ f64ValRat (tmpBeta.getD k.val 0#64)) ∧
  (f64IsFinite fixLam0 = true →
    f64ValRat fixLam0 ≤ rangeSum 0 jLim (fun k => if nd.raw k = 2#8 then lam0 k else 0)) ∧
  (if l0c1HasCompDist flags then
     (f64IsFinite conjHi = true →
       rangeSum 0 jLim (fun k =>
         if nd.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64) else 0) ≤
         f64ValRat conjHi) ∧
     ∀ c : Nat, c < nComps →
       f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64) ∧
       ∀ k : Fin P.p, k.val < jLim → compId k = c → nd.raw k = 0#8 →
         f64ValRat (tmpBeta.getD k.val 0#64) ≤ f64ValRat (clg.getD c 0#64)
   else
     f64IsFinite conjHi = true →
       rangeSum 0 jLim (fun k =>
         if nd.raw k = 1#8 then 0
         else if nd.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64)
         else if nd.raw k = 0#8 then f64ValRat (tmpBeta.getD k.val 0#64)
         else max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - mu)) ≤ f64ValRat conjHi) ∧
  (nd.mm ≠ 0#64 → ∀ g : Fin 64,
    (mcnt.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p =>
        decide (k.val < jLim) && (nd.raw k == BitVec.ofNat 8 (3 + g.val))) ∧
    (0 < (mcnt.getD g.val 0#64).toNat →
      f64IsFinite (mmax.getD g.val 0#64) = true ∧
      ∀ k : Fin P.p, k.val < jLim → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cjWs.getD k.val 0#64) - lam0 k ≤ f64ValRat (mmax.getD g.val 0#64)))

private theorem evalScanInv_init {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {mu : Rat}
    {clg mmax mcnt cjWs tmpBeta : List (BitVec 64)}
    (hcl0 : l0c1HasCompDist flags = true → ∀ c < nComps,
      f64IsFinite (clg.getD c 0#64) = true ∧ f64ValRat (clg.getD c 0#64) = 0)
    (hmp0 : nd.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt.getD g.val 0#64).toNat = 0) :
    EvalScanInv P lam0 flags nComps compId nd mu 0 0#64 0#64 0#64 clg mmax mcnt cjWs tmpBeta := by
  have hfc0 : ∀ q : Fin P.p → Bool,
      finCount (fun k : Fin P.p => decide (k.val < 0) && q k) = 0 := by
    intro q
    have h : (finCount (fun k : Fin P.p => decide (k.val < 0) && q k) : Rat) = 0 := by
      rw [finCount_cast_rat]
      have hz : (fun k : Fin P.p => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
          fun _ => 0 := funext fun _ => by simp
      rw [hz]; exact finSum_zero
    exact Rat.natCast_inj.mp h
  have hrs0 : ∀ f : Fin P.p → Rat, rangeSum 0 0 f = 0 := by
    intro f; unfold rangeSum
    have hz : (fun k : Fin P.p => if (0 ≤ k.val ∧ k.val < 0) then f k else 0) = fun _ => 0 :=
      funext fun _ => by simp
    rw [hz]; exact finSum_zero
  refine ⟨by rw [hfc0]; rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ => by rw [hrs0, f64ValRat_zero]; exact Rat.le_refl, ?_, ?_⟩
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd]
      refine ⟨fun _ => by rw [hrs0, f64ValRat_zero]; exact Rat.le_refl, fun c hc => ?_⟩
      obtain ⟨hF, h0⟩ := hcl0 hcd c hc
      exact ⟨hF, by rw [h0]; exact Rat.le_refl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [ite_eq_right hcd]
      intro _; rw [hrs0, f64ValRat_zero]; exact Rat.le_refl
  · intro hmm g; rw [hmp0 hmm g, hfc0]; exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩

private theorem evalScanInv_skip_fixed0 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {mu : Rat}
    {j : Nat} {k1 fixLam0 conjHi : BitVec 64} {clg mmax mcnt cjWs tmpBeta : List (BitVec 64)}
    (hj : j < P.p) (hf0 : nd.raw ⟨j, hj⟩ = 1#8)
    (h : EvalScanInv P lam0 flags nComps compId nd mu j k1 fixLam0 conjHi
      clg mmax mcnt cjWs tmpBeta) :
    EvalScanInv P lam0 flags nComps compId nd mu (j + 1) k1 fixLam0 conjHi
      clg mmax mcnt cjWs tmpBeta := by
  rcases h with ⟨hk1, hC, hD, hfl, hmode, hmp⟩
  have h1ne2 : (1#8 : BitVec 8) ≠ 2#8 := by decide
  have h1ne0 : (1#8 : BitVec 8) ≠ 0#8 := by decide
  refine ⟨by rw [finCount_lt_step_eq hj]; simp [hf0]; exact hk1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hf0 hne
    · exact hC k (n_lt_succ_ne hk hkj) hne
  · intro k hk h0
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hf0] at h0; exact absurd h0 h1ne0
    · exact hD k (n_lt_succ_ne hk hkj) h0
  · intro hF; rw [rangeSum_step (Nat.zero_le j) hj]
    simp only [hf0, h1ne2, ↓reduceIte, Rat.add_zero]; exact hfl hF
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode ⊢
      refine ⟨fun hF => ?_, fun c hc => ?_⟩
      · rw [rangeSum_step (Nat.zero_le j) hj]
        simp only [hf0, h1ne2, ↓reduceIte, Rat.add_zero]; exact hmode.1 hF
      · obtain ⟨hcF, hc0, hcLe⟩ := hmode.2 c hc
        refine ⟨hcF, hc0, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; rw [hf0] at h0; exact absurd h0 h1ne0
        · exact hcLe k (n_lt_succ_ne hk hkj) hck h0
    · rw [ite_eq_right hcd] at hmode ⊢
      intro hF; rw [rangeSum_step (Nat.zero_le j) hj]
      simp only [hf0, ↓reduceIte, Rat.add_zero]; exact hmode hF
  · intro hmm g
    obtain ⟨hcnt, hmax⟩ := hmp hmm g
    have hneG : nd.raw ⟨j, hj⟩ ≠ BitVec.ofNat 8 (3 + g.val) := by
      rw [hf0]; exact (bv8_3_add_ne g).2.1.symm
    refine ⟨by rw [finCount_lt_step_eq hj]; simp [hneG]; exact hcnt, fun hpos => ?_⟩
    obtain ⟨hmF, hmLe⟩ := hmax hpos
    refine ⟨hmF, fun k hk hkg => ?_⟩
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hneG
    · exact hmLe k (n_lt_succ_ne hk hkj) hkg

private theorem evalScanInv_step_active {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {compId : Fin P.p → Nat} {nd : L0C1Node P.p} {mu : Rat}
    {j : Nat} {k1 k1N fixLam0 fixLam0N conjHi conjHiN : BitVec 64}
    {clg clgN mmax mmaxN mcnt mcntN cjWs tmpBeta tmpBetaN : List (BitVec 64)}
    (hj : j < P.p)
    (hcjF : f64IsFinite (cjWs.getD j 0#64) = true)
    (htbKeep : ∀ k : Fin P.p, k.val < j → tmpBetaN.getD k.val 0#64 = tmpBeta.getD k.val 0#64)
    (htbCur : nd.raw ⟨j, hj⟩ = 0#8 →
      f64IsFinite (tmpBetaN.getD j 0#64) = true ∧
      0 ≤ f64ValRat (tmpBetaN.getD j 0#64) ∧
      f64ValRat (cjWs.getD j 0#64) - lam0 ⟨j, hj⟩ - mu ≤ f64ValRat (tmpBetaN.getD j 0#64))
    (hprev : EvalScanInv P lam0 flags nComps compId nd mu j k1 fixLam0 conjHi
      clg mmax mcnt cjWs tmpBeta)
    (hk1Step : k1N.toNat = k1.toNat + (if nd.raw ⟨j, hj⟩ == 2#8 then 1 else 0))
    (hflStep : f64IsFinite fixLam0N = true →
      f64IsFinite fixLam0 = true ∧
      f64ValRat fixLam0N ≤ f64ValRat fixLam0 + (if nd.raw ⟨j, hj⟩ = 2#8 then lam0 ⟨j, hj⟩ else 0))
    (hmodeStep :
      if l0c1HasCompDist flags then
        (f64IsFinite conjHiN = true →
          f64IsFinite conjHi = true ∧
          f64ValRat conjHi +
            (if nd.raw ⟨j, hj⟩ = 2#8 then f64ValRat (cjWs.getD j 0#64) else 0) ≤
            f64ValRat conjHiN) ∧
        ∀ c < nComps,
          f64IsFinite (clgN.getD c 0#64) = true ∧
          f64ValRat (clg.getD c 0#64) ≤ f64ValRat (clgN.getD c 0#64) ∧
          (compId ⟨j, hj⟩ = c → nd.raw ⟨j, hj⟩ = 0#8 →
            f64ValRat (tmpBetaN.getD j 0#64) ≤ f64ValRat (clgN.getD c 0#64))
      else
        f64IsFinite conjHiN = true →
          f64IsFinite conjHi = true ∧
          f64ValRat conjHi +
            (if nd.raw ⟨j, hj⟩ = 1#8 then 0
             else if nd.raw ⟨j, hj⟩ = 2#8 then f64ValRat (cjWs.getD j 0#64)
             else if nd.raw ⟨j, hj⟩ = 0#8 then f64ValRat (tmpBetaN.getD j 0#64)
             else max 0 (f64ValRat (cjWs.getD j 0#64) - lam0 ⟨j, hj⟩ - mu)) ≤
            f64ValRat conjHiN)
    (hmpStep :
      nd.mm ≠ 0#64 → ∀ g : Fin 64,
        (mcntN.getD g.val 0#64).toNat =
          (mcnt.getD g.val 0#64).toNat +
            (if nd.raw ⟨j, hj⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
        (nd.raw ⟨j, hj⟩ = BitVec.ofNat 8 (3 + g.val) →
          f64IsFinite (mmaxN.getD g.val 0#64) = true ∧
          f64ValRat (cjWs.getD j 0#64) - lam0 ⟨j, hj⟩ ≤ f64ValRat (mmaxN.getD g.val 0#64) ∧
          (0 < (mcnt.getD g.val 0#64).toNat →
            f64ValRat (mmax.getD g.val 0#64) ≤ f64ValRat (mmaxN.getD g.val 0#64))) ∧
        (nd.raw ⟨j, hj⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
          mmaxN.getD g.val 0#64 = mmax.getD g.val 0#64)) :
    EvalScanInv P lam0 flags nComps compId nd mu (j + 1) k1N fixLam0N conjHiN
      clgN mmaxN mcntN cjWs tmpBetaN := by
  rcases hprev with ⟨hk1, hC, hD, hfl, hmode, hmp⟩
  refine ⟨by rw [hk1Step, hk1, finCount_lt_step_eq hj], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact hcjF
    · exact hC k (n_lt_succ_ne hk hkj) hne
  · intro k hk h0
    by_cases hkj : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact htbCur h0
    · rw [htbKeep k (n_lt_succ_ne hk hkj)]; exact hD k (n_lt_succ_ne hk hkj) h0
  · intro hF; obtain ⟨hF0, hle⟩ := hflStep hF
    rw [rangeSum_step (Nat.zero_le j) hj]; have hp := hfl hF0; grind
  · by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hmode hmodeStep ⊢
      refine ⟨fun hF => ?_, fun c hc => ?_⟩
      · obtain ⟨hF0, hle⟩ := hmodeStep.1 hF
        rw [rangeSum_step (Nat.zero_le j) hj]
        have hp := hmode.1 hF0; grind
      · obtain ⟨hcF1, hc01, hcLe1⟩ := hmode.2 c hc
        obtain ⟨hcF2, hcMono, hcCur⟩ := hmodeStep.2 c hc
        refine ⟨hcF2, Rat.le_trans hc01 hcMono, fun k hk hck h0 => ?_⟩
        by_cases hkj : k.val = j
        · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact hcCur hck h0
        · have hklt := n_lt_succ_ne hk hkj
          rw [htbKeep k hklt]; exact Rat.le_trans (hcLe1 k hklt hck h0) hcMono
    · rw [ite_eq_right hcd] at hmode hmodeStep ⊢
      intro hF; obtain ⟨hF0, hle⟩ := hmodeStep hF
      rw [rangeSum_step (Nat.zero_le j) hj]
      rw [rangeSum_congr_lt (g := fun k =>
          if nd.raw k = 1#8 then 0
          else if nd.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64)
          else if nd.raw k = 0#8 then f64ValRat (tmpBeta.getD k.val 0#64)
          else max 0 (f64ValRat (cjWs.getD k.val 0#64) - lam0 k - mu))
        (fun k hk => by rw [htbKeep k hk])]
      have hp := hmode hF0; grind
  · intro hmm g
    obtain ⟨hcnt1, hmax1⟩ := hmp hmm g
    obtain ⟨hcnt2, heqG, hneG⟩ := hmpStep hmm g
    refine ⟨by rw [hcnt2, hcnt1, finCount_lt_step_eq hj], fun hpos => ?_⟩
    by_cases hmatch : nd.raw ⟨j, hj⟩ = BitVec.ofNat 8 (3 + g.val)
    · obtain ⟨hmF2, hCur, hMono⟩ := heqG hmatch
      refine ⟨hmF2, fun k hk hkg => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact hCur
      · have hklt : k.val < j := n_lt_succ_ne hk hkj
        have hpos1 : 0 < (mcnt.getD g.val 0#64).toNat := by
          rw [hcnt1]; refine Classical.byContradiction fun h0 => ?_
          have hz : finCount (fun k' : Fin P.p =>
              decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = 0 :=
            Nat.eq_zero_of_not_pos h0
          have hrat : (0 : Rat) = finSum (fun k' : Fin P.p =>
              if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
              then (1 : Rat) else 0) := by rw [← finCount_cast_rat, hz]; rfl
          have hge1 : (1 : Rat) ≤ finSum (fun k' : Fin P.p =>
              if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
              then (1 : Rat) else 0) :=
            calc (1 : Rat) = finSum (fun k' : Fin P.p => if k' = k then (1 : Rat) else 0) :=
                  (finSum_ite_eq k (1 : Rat)).symm
              _ ≤ _ := finSum_le fun k' => by
                by_cases hkk : k' = k
                · subst hkk; simp [hklt, hkg]
                · simp only [hkk, ↓reduceIte]
                  by_cases hb : (decide (k'.val < j) &&
                      (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
                  · rw [ite_eq_left hb]; exact d_true rfl
                  · rw [ite_eq_right hb]; exact Rat.le_refl
          grind
        exact Rat.le_trans ((hmax1 hpos1).2 k hklt hkg) (hMono hpos1)
    · have hbeqF : (nd.raw ⟨j, hj⟩ == BitVec.ofNat 8 (3 + g.val)) = false :=
        beq_false_of_ne hmatch
      rw [hbeqF] at hcnt2; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt2
      have hpos1 : 0 < (mcnt.getD g.val 0#64).toNat := by rw [hcnt2] at hpos; exact hpos
      rw [hneG hmatch]; obtain ⟨hmF1, hmLe1⟩ := hmax1 hpos1
      refine ⟨hmF1, fun k hk hkg => ?_⟩
      by_cases hkj : k.val = j
      · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hkg hmatch
      · exact hmLe1 k (n_lt_succ_ne hk hkj) hkg

/-! ## 2. Compact State Split & Sub-AST Anchors -/

private def evalStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (cell64 stPtr st.cert.certified ⋆
    array64 (stPtr + 16#64) [st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta] ⋆
    cell64 (stPtr + 136#64) st.pTileU64 ⋆
    cell64 (stPtr + 208#64) st.maxDepth ⋆
    cell64 (stPtr + 224#64) st.nEvents ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
      st.nCoeffHi, st.etaN, st.minDLo])

private abbrev evalStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (dLo errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 8#64) dLo ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st.pCjBuf ⋆
  cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ evalStShield stPtr st

private theorem array64_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]

private theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]

private theorem l0c1StMem_split_eval (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = evalStCells stPtr st st.cert.D_lo st.cert.err_code := by
  unfold BwenL0C1StateMem evalStCells evalStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a2 := [st.cert.P_hi, st.cert.gap_hi]
  let a4 := [st.cert.tmp_lo, st.cert.tmp_hi]
  let a6 := [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk]
  let a8 := [st.pTileAssign, st.pTileTheta]
  let a19 := [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
    st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (st.cert.certified :: st.cert.D_lo :: (a2 ++ st.cert.err_code :: (a4 ++
    st.pPoolPHi :: (a6 ++ st.pStackAssign :: st.pStackMm :: (a8 ++ st.pTileF64 :: st.pTileU64 ::
    st.pTileClG :: st.pTileMpMax :: st.pTileMpCnt :: st.pCjBuf :: st.pTmpBeta :: st.flags ::
    st.cardK :: st.poolM :: st.maxDepth :: st.nComps :: st.nEvents :: st.stride :: st.poolLen ::
    st.sp :: a19))))) = _
  rw [array64_cons, show stPtr + 8 = stPtr + 8#64 from rfl,
    array64_cons_off stPtr 8#64 16#64 _ _ rfl,
    array64_chunk_off stPtr 16#64 32#64 a2 _ rfl, array64_cons_off stPtr 32#64 40#64 _ _ rfl,
    array64_chunk_off stPtr 40#64 56#64 a4 _ rfl, array64_cons_off stPtr 56#64 64#64 _ _ rfl,
    array64_chunk_off stPtr 64#64 96#64 a6 _ rfl, array64_cons_off stPtr 96#64 104#64 _ _ rfl,
    array64_cons_off stPtr 104#64 112#64 _ _ rfl, array64_chunk_off stPtr 112#64 128#64 a8 _ rfl,
    array64_cons_off stPtr 128#64 136#64 _ _ rfl, array64_cons_off stPtr 136#64 144#64 _ _ rfl,
    array64_cons_off stPtr 144#64 152#64 _ _ rfl, array64_cons_off stPtr 152#64 160#64 _ _ rfl,
    array64_cons_off stPtr 160#64 168#64 _ _ rfl, array64_cons_off stPtr 168#64 176#64 _ _ rfl,
    array64_cons_off stPtr 176#64 184#64 _ _ rfl, array64_cons_off stPtr 184#64 192#64 _ _ rfl,
    array64_cons_off stPtr 192#64 200#64 _ _ rfl, array64_cons_off stPtr 200#64 208#64 _ _ rfl,
    array64_cons_off stPtr 208#64 216#64 _ _ rfl, array64_cons_off stPtr 216#64 224#64 _ _ rfl,
    array64_cons_off stPtr 224#64 232#64 _ _ rfl, array64_cons_off stPtr 232#64 240#64 _ _ rfl,
    array64_cons_off stPtr 240#64 248#64 _ _ rfl, array64_cons_off stPtr 248#64 256#64 _ _ rfl]
  sep_perm!

private theorem l0c1StMem_join_eval (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (dLo errC : BitVec 64) :
    evalStCells stPtr st dLo errC =
      BwenL0C1StateMem stPtr { st with cert := { st.cert with D_lo := dLo, err_code := errC } } :=
  (l0c1StMem_split_eval stPtr
    { st with cert := { st.cert with D_lo := dLo, err_code := errC } }).symm

private c0_subexpr! evalColLoopSub from l0c1_eval_cj_top_body at [to_loop 3]

private c0_subexpr! evalFinSub from evalColLoopSub at [body 0, to_jnz 1, jnzF]

private c0_subexpr! evalFinMpSub from evalFinSub at
  [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! evalFinTailSub from evalFinMpSub at [body 0]

private c0_subexpr! evalFinMpBodySub from evalFinMpSub at
  [entry, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzT]

private c0_subexpr! evalColAstSub from evalColLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! evalColAstMpSub from evalColAstSub at
  [entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT, to_jnz 1, jnzF,
   after_call "f64_sub_hi", to_jnz 1, jnzT]

private c0_subexpr! evalColAstUndecSub from evalColAstSub at
  [entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF,
   after_call "f64_sub_hi", to_jnz 1, jnzT]

private def evalStaticSh (probPtr stPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (RsaRest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem probPtr ps pb ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
    evalStShield stPtr st0 ⋆
    array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    RsaRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileU64 sb0.tileU64Ws)

private abbrev evalWorkMem (stPtr topPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (dLo errC : BitVec 64) (tf clg mmax mcnt tmpBeta : List (BitVec 64))
    (Rstatic R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (stPtr + 8#64) dLo ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
  cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
  cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
  cell64 (stPtr + 216#64) st0.nComps ⋆
  array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) topPtr topInit ⋆
  array64 st0.pTileF64 tf ⋆ array64 st0.pTileClG clg ⋆
  array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
  array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta tmpBeta ⋆
  Rstatic ⋆ R

private def evalTailSh (stPtr topPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (clg mmax mcnt tmpBeta : List (BitVec 64)) (Rstatic R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    array (t := i8) topPtr topInit ⋆ array64 st0.pTileClG clg ⋆
    array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta tmpBeta ⋆ Rstatic ⋆ R)

private theorem eval_tail_pack {stPtr topPtr dLo errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {tf clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : evalWorkMem stPtr topPtr st0 sb0 topInit dLo errC tf clg mmax mcnt tmpBeta Rstatic R m) :
    (cell64 (stPtr + 8#64) dLo ⋆ cell64 (stPtr + 32#64) errC ⋆
     cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
     cell64 (stPtr + 200#64) st0.poolM ⋆
     array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pTileF64 tf ⋆
     evalTailSh stPtr topPtr st0 sb0 topInit clg mmax mcnt tmpBeta Rstatic R) m := by
  unfold evalWorkMem at h; unfold evalTailSh Shield; fperm h

private theorem eval_tail_unpack {stPtr topPtr dLo errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {tf clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (stPtr + 8#64) dLo ⋆ cell64 (stPtr + 32#64) errC ⋆
      cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
      cell64 (stPtr + 200#64) st0.poolM ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pTileF64 tf ⋆
      evalTailSh stPtr topPtr st0 sb0 topInit clg mmax mcnt tmpBeta Rstatic R) m) :
    evalWorkMem stPtr topPtr st0 sb0 topInit dLo errC tf clg mmax mcnt tmpBeta Rstatic R m := by
  unfold evalWorkMem; unfold evalTailSh Shield at h; fperm h

private def evalFinClgSh (stPtr topPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (mmax mcnt tmpBeta : List (BitVec 64)) (Rstatic R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 8#64) st0.cert.D_lo ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) topPtr topInit ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileMpMax mmax ⋆
    array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
    array64 st0.pTmpBeta tmpBeta ⋆ Rstatic ⋆ R)

private theorem eval_fin_clg_pack {stPtr topPtr : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m) :
    (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
     array64 st0.pTileClG clg ⋆
     evalFinClgSh stPtr topPtr st0 sb0 topInit mmax mcnt tmpBeta Rstatic R) m := by
  unfold evalWorkMem at h; unfold evalFinClgSh Shield; fperm h

private theorem eval_fin_clg_unpack {stPtr topPtr : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
      array64 st0.pTileClG clg ⋆
      evalFinClgSh stPtr topPtr st0 sb0 topInit mmax mcnt tmpBeta Rstatic R) m) :
    evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m := by
  unfold evalWorkMem; unfold evalFinClgSh Shield at h; fperm h

private def evalFinMpSh (stPtr topPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (clg tmpBeta : List (BitVec 64)) (Rstatic R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 8#64) st0.cert.D_lo ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
    cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
    cell64 (stPtr + 216#64) st0.nComps ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) topPtr topInit ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileClG clg ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta tmpBeta ⋆ Rstatic ⋆ R)

private theorem eval_fin_mp_pack {stPtr topPtr errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo errC sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m) :
    (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
     cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
     array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
     evalFinMpSh stPtr topPtr st0 sb0 topInit clg tmpBeta Rstatic R) m := by
  unfold evalWorkMem at h; unfold evalFinMpSh Shield; fperm h

private theorem eval_fin_mp_unpack {stPtr topPtr errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
      evalFinMpSh stPtr topPtr st0 sb0 topInit clg tmpBeta Rstatic R) m) :
    evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo errC sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m := by
  unfold evalWorkMem; unfold evalFinMpSh Shield at h; fperm h

private abbrev EvalErrWork (P : UnifiedProb) (stPtr topPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (Rstatic R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (errC : BitVec 64) (clg mmax mcnt tmpB : List (BitVec 64)) (m' : Mem 64),
    clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 →
    mcnt.length = l0c1TileB * 64 → tmpB.length = P.p →
    evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo errC sb0.tileF64Ws
      clg mmax mcnt tmpB Rstatic R m' → Q (false, ()) m'

private abbrev EvalOkWork (P : UnifiedProb) (lam0Ws compWs : List (BitVec 64))
    (stPtr topPtr muB : BitVec 64) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (topInit : List (BitVec 8)) (Rstatic R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (dLoBit : BitVec 64) (tf clg mmax mcnt tmpB : List (BitVec 64)) (m' : Mem 64),
    tf.length = 128 → clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 →
    mcnt.length = l0c1TileB * 64 → tmpB.length = P.p →
    evalWorkMem stPtr topPtr st0 sb0 topInit dLoBit st0.cert.err_code tf
      clg mmax mcnt tmpB Rstatic R m' →
    (∀ k, P.p ≤ k → clg.getD k 0#64 = sb0.tileClGWs.getD k 0#64) →
    EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) muB dLoBit tf clg mmax mcnt sb0.cjWs tmpB →
    Q (true, ()) m'

private abbrev evalConjBase (P : UnifiedProb) (lam0Ws cjWs clgS tmpBetaS : List (BitVec 64))
    (flags : BitVec 64) (nComps K : Nat) (ndTop : L0C1Node P.p) (muB k1 : BitVec 64) : Rat :=
  ((K - k1.toNat : Nat) : Rat) * f64ValRat muB +
  if l0c1HasCompDist flags then
    finSum (fun k : Fin P.p =>
      if ndTop.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64) else 0) +
    finSum (fun c : Fin nComps => f64ValRat (clgS.getD c.val 0#64))
  else
    finSum (fun k : Fin P.p =>
      if ndTop.raw k = 1#8 then 0
      else if ndTop.raw k = 2#8 then f64ValRat (cjWs.getD k.val 0#64)
      else if ndTop.raw k = 0#8 then f64ValRat (tmpBetaS.getD k.val 0#64)
      else max 0 (f64ValRat (cjWs.getD k.val 0#64) -
        f64ValRat (lam0Ws.getD k.val 0#64) - f64ValRat muB))

private abbrev EvalMpGroupOk (P : UnifiedProb) (lam0Ws cjWs mmaxS mcntS : List (BitVec 64))
    (ndTop : L0C1Node P.p) (g : Fin 64) : Prop :=
  0 < (mcntS.getD g.val 0#64).toNat ∧ f64IsFinite (mmaxS.getD g.val 0#64) = true ∧
  ∀ j : Fin P.p, ndTop.raw j = BitVec.ofNat 8 (3 + g.val) →
    f64ValRat (cjWs.getD j.val 0#64) - f64ValRat (lam0Ws.getD j.val 0#64) ≤
      f64ValRat (mmaxS.getD g.val 0#64)

/-! ## 3. Finalize WP Lemmas (`evalFinTailSub`, `evalFinMpSub`, `evalFinSub`) -/

private theorem eval_fin_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {stPtr topPtr muB k1 fixLam0 _conjHi conj3 bonus3 : BitVec 64}
    {P : UnifiedProb} {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rstatic R : Mem 64 → Prop} {mS : Mem 64}
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hM1 : 1 ≤ st0.poolM.toNat)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hClgKeep : ∀ k, P.p ≤ k → clgS.getD k 0#64 = sb0.tileClGWs.getD k 0#64)
    (hk1LeK : k1.toNat ≤ st0.cardK.toNat)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (f64ValRat muB) P.p k1 fixLam0 _conjHi clgS mmaxS mcntS sb0.cjWs tmpBetaS)
    (hMpFinal :
      let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)
      ∀ g : Fin 64, bit64Test ndTop.mm g.val = true →
        EvalMpGroupOk P lam0Ws sb0.cjWs mmaxS mcntS ndTop g)
    (hBn3 : f64IsFinite bonus3 = true → f64ValRat bonus3 ≤
      finSum (fun g : Fin 64 =>
        if bit64Test (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1)).mm g.val then
          max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0))
    (hCh3 : f64IsFinite conj3 = true →
      let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)
      evalConjBase P lam0Ws sb0.cjWs clgS tmpBetaS st0.flags st0.nComps.toNat st0.cardK.toNat
        ndTop muB k1 +
      (if l0c1HasCompDist st0.flags then
        finSum (fun g : Fin 64 =>
          if bit64Test ndTop.mm g.val then
            max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) else 0) ≤
      f64ValRat conj3)
    (hmS : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clgS mmaxS mcntS tmpBetaS Rstatic R mS)
    (hErrWork : EvalErrWork P stPtr topPtr st0 sb0 topInit Rstatic R Q)
    (hOkWork : EvalOkWork P lam0Ws compWs stPtr topPtr muB st0 sb0 topInit Rstatic R Q) :
    wp Γ Q X (evalFinTailSub muB stPtr fixLam0 conj3 bonus3) mS := by
  unfold evalFinTailSub
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  rcases hScanS with ⟨hk1Full, hCFull, hDFull, hFlFull, hModeFull, _⟩
  have hk1Eq : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) := by
    rw [hk1Full]; congr 1; funext k; rw [decide_eq_true k.isLt]; rfl
  have htfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have hMm1Eq : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := bv64_sub1_toNat hM1
  have hMm1LtP : st0.poolM.toNat - 1 < sb0.poolPHiWs.length :=
    hsbWf.1.symm ▸ Nat.sub_lt hM1 (d_true rfl)
  have hMm1Lt : (st0.poolM - 1#64).toNat < sb0.poolPHiWs.length := hMm1Eq ▸ hMm1LtP
  have hmT := eval_tail_pack hmS
  clear hmS
  sym =>
    fsteps_nogrp
    fcall hAddLo; rename_i fbSum hFbSum
    fsteps_nogrp
    fcall hAddLo; rename_i lhsLo hLhsLo
    fsteps_nogrp
    fcall hSubLo; rename_i dLo hDLo
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJeD : J () mS := by
        apply hJ () mS; sym => fsteps_nogrp; tactic =>
          exact hErrWork 5#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL
            (eval_tail_unpack (by fperm))
      clear hJ
      sym =>
        fsteps_nogrp; ftactic =>
          have hdLoF : f64IsFinite dLo = true :=
            (f64IsFinite_iff_expMask dLo).mpr (by assumption)
          have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
          obtain ⟨hLhsF, hCh3F, hdLoLe⟩ := hDLo hdLoF
          obtain ⟨_, hFbF, hLhsLe⟩ := hLhsLo hLhsF
          obtain ⟨hFlF, hBn3F, hFbLe⟩ := hFbSum hFbF
          obtain ⟨_, _, hGapGe⟩ := hGapHi hGapF
          have hFitGet : sb0.tileF64Ws[0]'(htfL ▸ d_true rfl) = sb0.tileF64Ws.getD 0 0#64 :=
            getElem_eq_getD sb0.tileF64Ws 0#64 (htfL ▸ d_true rfl) rfl
          rw [hFitGet] at hLhsLe
          have hPoolGet : sb0.poolPHiWs[st0.poolM.toNat - 1]'hMm1LtP =
              sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64 :=
            getElem_eq_getD sb0.poolPHiWs 0#64 hMm1LtP rfl
          rw [hPoolGet] at hGapGe
          refine eval_join_same (ts := [f64])
            (fun (gap1, ()) => f64IsFinite gap1 = true ∧ 0 ≤ f64ValRat gap1 ∧
              f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) - f64ValRat dLo ≤
                f64ValRat gap1)
            (fun Jg1 hJg1 => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hgt : 0 < f64ValRat gapHi :=
                      (fcmpLeaf_gt_zero_iff hGapF).mp (by assumption)
                    exact ⟨hGapF, Rat.le_of_lt hgt, hGapGe⟩
                · tactic =>
                    have hle0 := eval_gt0_false_le hGapF (by
                      first | assumption | (change fcmpLeaf .gt .d gapHi 0 = false; assumption))
                    exact ⟨f64IsFinite_zero,
                      (by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl),
                      (by change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]; grind)⟩)
            (fun _ (gap1, ()) ⟨hGap1F, hGap1NN, hGap1Ge⟩ => ?_)
          sym =>
            fsteps_nogrp; tactic =>
              let tf2 := (sb0.tileF64Ws.set 1 gap1).set 2 muB
              have htf2L : tf2.length = 128 := by simp [tf2, htfL]
              have htf1Lt : 1 < sb0.tileF64Ws.length := htfL ▸ d_true rfl
              have htf2Lt : 2 < (sb0.tileF64Ws.set 1 gap1).length :=
                List.length_set.trans htfL ▸ d_true rfl
              have htf2_0 : tf2.getD 0 0#64 = sb0.tileF64Ws.getD 0 0#64 := by
                dsimp only [tf2]
                rw [list_set_getD_eq _ _ _ _ _ htf2Lt, ite_eq_right (d_true rfl),
                  list_set_getD_eq _ _ _ _ _ htf1Lt, ite_eq_right (d_true rfl)]
              have htf2_1 : tf2.getD 1 0#64 = gap1 := by
                dsimp only [tf2]
                rw [list_set_getD_eq _ _ _ _ _ htf2Lt, ite_eq_right (d_true rfl),
                  list_set_getD_eq _ _ _ _ _ htf1Lt, ite_eq_left rfl]
              have htf2_2 : tf2.getD 2 0#64 = muB := by
                dsimp only [tf2]; rw [list_set_getD_eq _ _ _ _ _ htf2Lt, ite_eq_left rfl]
              refine hOkWork dLo tf2 clgS mmaxS mcntS tmpBetaS _ htf2L hclgSL hmmaxSL hmcntSL htbSL
                (eval_tail_unpack (by subst_vars; dsimp only [tf2]; fperm!)) hClgKeep ?_
              refine ⟨hdLoF, by rw [htf2_1]; exact hGap1F, by rw [htf2_1]; exact hGap1NN,
                by rw [htf2_1]; exact hGap1Ge, htf2_0, htf2_2,
                by rw [← hk1Eq]; exact hk1LeK,
                fun j hne => hCFull j j.isLt hne,
                fun j h0 => hDFull j j.isLt h0,
                fun g hbt => hMpFinal g (by rw [eval_bit64Test_eq_raw]; exact hbt),
                fun hcd c hc => by
                  rw [ite_eq_left hcd] at hModeFull
                  exact ⟨(hModeFull.2 c hc).1, (hModeFull.2 c hc).2.1,
                    fun j hcj hr0 => (hModeFull.2 c hc).2.2 j j.isLt hcj hr0⟩, ?_⟩
              have hflB := hFlFull hFlF; rw [rangeSum_full] at hflB
              have hbnB := hBn3 hBn3F; have hchB := hCh3 hCh3F
              dsimp only at hflB hbnB hchB ⊢; rw [hk1Eq] at hchB
              have hbtFin : ∀ fn : Fin 64 → Rat,
                  finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val = true then fn g else 0) =
                  finSum (fun g : Fin 64 =>
                    if (((ndTop.mm >>> g.val) &&& 1#64) == 1#64) = true then fn g else 0) :=
                fun _ => finSum_congr fun g => by rw [eval_bit64Test_eq_raw]
              rw [hbtFin] at hbnB hchB
              by_cases hcd : l0c1HasCompDist st0.flags = true
              · simp only [hcd, ↓reduceIte] at hchB ⊢; grind
              · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hchB ⊢; grind

private theorem eval_fin_mp_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {muB chG bnG mg : BitVec 64} {compDB : Bool} {J : Cont [f64, f64]} {m : Mem 64}
    {bnBound chBound : Rat}
    (hmuF : f64IsFinite muB = true) (hmgF : f64IsFinite mg = true)
    (hBnG : f64IsFinite bnG = true → f64ValRat bnG ≤ bnBound)
    (hChG : f64IsFinite chG = true → chBound ≤ f64ValRat chG)
    (hJStep : ∀ ch' bn',
      (f64IsFinite bn' = true → f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB - f64ValRat mg)) →
      (f64IsFinite ch' = true →
        chBound + (if compDB then max 0 (f64ValRat mg - f64ValRat muB) else 0) ≤ f64ValRat ch') →
      J (ch', bn', ()) m) :
    wp Γ Q X (evalFinMpBodySub muB compDB chG bnG (J, ()) mg) m := by
  unfold evalFinMpBodySub
  refine eval_join_same (ts := [f64, f64])
    (fun (ch', bn', ()) =>
      (f64IsFinite bn' = true → f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB - f64ValRat mg)) ∧
      (f64IsFinite ch' = true →
        chBound + (if compDB then max 0 (f64ValRat mg - f64ValRat muB) else 0) ≤ f64ValRat ch'))
    (fun Jo hJo => by
      sym =>
        fsteps_nogrp
        · -- `mg < mu`
          fcall hSubLo; rename_i bg hBg
          ftactic =>
            have hmgLt : f64ValRat mg < f64ValRat muB :=
              (fcmpLeaf_eq_rat_lt hmgF hmuF).mp (by assumption)
            have hmax0 : max (0 : Rat) (f64ValRat mg - f64ValRat muB) = 0 :=
              eval_max_zero_eq_zero (by grind)
            refine eval_join_same (ts := [f64])
              (fun (bn', ()) =>
                f64IsFinite bn' = true →
                  f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB - f64ValRat mg))
              (fun Jb hJb => by
                sym =>
                  fsteps_nogrp
                  · fcall hAddLo; rename_i bnN hBnN; fsteps_nogrp; tactic =>
                      intro hN; obtain ⟨hBF, hbgF, hAdd⟩ := hBnN hN
                      have hbgLe := (hBg hbgF).2.2; have hp := hBnG hBF; grind
                  · tactic => intro hBF; have hp := hBnG hBF; grind)
              (fun _ (bn', ()) hBn' => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨hBn', fun hCF => by
                    have hp := hChG hCF; rw [hmax0]
                    cases compDB <;> simp [Rat.add_zero] <;> exact hp⟩)
        · -- `!(mg < mu)`
          ftactic =>
            have hmgGe := eval_lt_false_ge hmgF hmuF (by assumption)
            have hmax0 : max (0 : Rat) (f64ValRat muB - f64ValRat mg) = 0 :=
              eval_max_zero_eq_zero (by grind)
            refine eval_join_same (ts := [f64])
              (fun (ch', ()) =>
                f64IsFinite ch' = true →
                  chBound + (if compDB then max 0 (f64ValRat mg - f64ValRat muB) else 0) ≤
                    f64ValRat ch')
              (fun Jc hJc => by
                sym =>
                  fsteps_nogrp
                  · -- `compDB = true && mg > mu`
                    fcall hSubHiPos; rename_i eg hEg1 hEg2
                    ftactic =>
                      have hcdT : compDB = true := by assumption
                      have hmgGt : f64ValRat muB < f64ValRat mg :=
                        (fcmpLeaf_eq_rat_gt hmgF hmuF).mp (by assumption)
                      refine eval_join_same (ts := [f64])
                        (fun (ch', ()) =>
                          f64IsFinite ch' = true →
                            chBound + (if compDB then max 0 (f64ValRat mg - f64ValRat muB) else 0) ≤
                              f64ValRat ch')
                        (fun Je hJe => by
                          sym =>
                            fsteps_nogrp
                            · fcall hAddHi; rename_i chN hChN; fsteps_nogrp; tactic =>
                                intro hN; obtain ⟨hCF, hegF, hAdd⟩ := hChN hN
                                have hegGe := (hEg1 hegF).2.2; have hp := hChG hCF
                                rw [hcdT]; simp only [↓reduceIte]; grind)
                        (fun _ (ch', ()) hCh' => by sym => fsteps_nogrp; tactic => exact hCh')
                  · -- `compDB = true && !(mg > mu)`
                    tactic =>
                      intro hCF; have hp := hChG hCF
                      have hmgLe := eval_gt_false_le hmgF hmuF (by assumption)
                      have hmaxE : max (0 : Rat) (f64ValRat mg - f64ValRat muB) = 0 :=
                        eval_max_zero_eq_zero (by grind)
                      rw [hmaxE]; cases compDB <;> simp [Rat.add_zero] <;> exact hp
                  · -- `compDB = false`
                    tactic =>
                      intro hCF; have hp := hChG hCF
                      have hcdF : compDB = false := by assumption
                      rw [hcdF]; simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero]; exact hp)
              (fun _ (ch', ()) hCh' => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨fun hBF => by rw [hmax0, Rat.add_zero]; exact hBnG hBF, hCh'⟩))
    (fun _ (ch', bn', ()) ⟨hBn', hCh'⟩ => hJStep ch' bn' hBn' hCh')

private theorem eval_fin_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {stPtr topPtr muB k1 fixLam0 _conjHi conj2 : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rstatic R : Mem 64 → Prop} {mS : Mem 64}
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hM1 : 1 ≤ st0.poolM.toNat)
    (hmuF : f64IsFinite muB = true) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hClgKeep : ∀ k, P.p ≤ k → clgS.getD k 0#64 = sb0.tileClGWs.getD k 0#64)
    (hk1LeK : k1.toNat ≤ st0.cardK.toNat)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (f64ValRat muB) P.p k1 fixLam0 _conjHi clgS mmaxS mcntS sb0.cjWs tmpBetaS)
    (hConj2 : f64IsFinite conj2 = true →
      evalConjBase P lam0Ws sb0.cjWs clgS tmpBetaS st0.flags st0.nComps.toNat st0.cardK.toNat
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        muB k1 ≤ f64ValRat conj2)
    (hmS : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clgS mmaxS mcntS tmpBetaS Rstatic R mS)
    (hErrWork : EvalErrWork P stPtr topPtr st0 sb0 topInit Rstatic R Q)
    (hOkWork : EvalOkWork P lam0Ws compWs stPtr topPtr muB st0 sb0 topInit Rstatic R Q) :
    wp Γ Q X (evalFinMpSub muB stPtr
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      compDB fixLam0 conj2) mS := by
  unfold evalFinMpSub
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos hSubHiPos
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  obtain ⟨hk1Full, hCFull, hDFull, hFlFull, hModeFull, hMpFull⟩ := hScanS
  let baseConj : Rat :=
    evalConjBase P lam0Ws sb0.cjWs clgS tmpBetaS st0.flags st0.nComps.toNat st0.cardK.toNat
      ndTop muB k1
  refine eval_join_same (ts := [f64, f64])
    (fun (conj3, bonus3, ()) =>
      (∀ g : Fin 64, bit64Test ndTop.mm g.val = true →
        EvalMpGroupOk P lam0Ws sb0.cjWs mmaxS mcntS ndTop g) ∧
      (f64IsFinite bonus3 = true → f64ValRat bonus3 ≤
        finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then
          max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0)) ∧
      (f64IsFinite conj3 = true → baseConj + (if l0c1HasCompDist st0.flags then
        finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then
          max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) else 0) ≤
        f64ValRat conj3))
    (fun Jm hJm => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmmNe : ndTop.mm ≠ 0#64 := by assumption
            have hmp' := hMpFull hmmNe
            have hmMpS := eval_fin_mp_pack hmS
            have hErrMp : ∀ (errC : BitVec 64) (m' : Mem 64),
                (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                  cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                  array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
                  evalFinMpSh stPtr topPtr st0 sb0 topInit clgS tmpBetaS Rstatic R) m' →
                Q (false, ()) m' := fun errC m' hm' =>
              hErrWork errC clgS mmaxS mcntS tmpBetaS m' hclgSL hmmaxSL hmcntSL htbSL
                (eval_fin_mp_unpack hm')
            clear hmS
            refine wp_loop_inv_same (ts := [f64, f64, i64])
              (fun (chG, bnG, gBV, ()) => gBV.toNat ≤ 64 ∧
                (∀ g : Fin 64, g.val < gBV.toNat → bit64Test ndTop.mm g.val = true →
                  EvalMpGroupOk P lam0Ws sb0.cjWs mmaxS mcntS ndTop g) ∧
                (f64IsFinite bnG = true → f64ValRat bnG ≤
                  finSum (fun g : Fin 64 => if g.val < gBV.toNat then
                    (if bit64Test ndTop.mm g.val then
                      max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0) else 0)) ∧
                (f64IsFinite chG = true → baseConj + (if l0c1HasCompDist st0.flags then
                  finSum (fun g : Fin 64 => if g.val < gBV.toNat then
                    (if bit64Test ndTop.mm g.val then
                      max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0)
                    else 0) else 0) ≤ f64ValRat chG))
              (fun (_, _, gBV, ()) => 64 - gBV.toNat)
              (fun Jg hJg => by
                sym => fsteps_nogrp; tactic =>
                  refine ⟨fun _ h => absurd h (Nat.not_lt_zero _),
                    (fun _ => by
                      rw [h0BV, eval_finSum_lt_zero]; change f64ValRat 0#64 ≤ 0
                      rw [f64ValRat_zero]; exact Rat.le_refl),
                    (fun hF => by
                      rw [h0BV, eval_finSum_lt_zero]
                      by_cases hcd : l0c1HasCompDist st0.flags = true <;>
                        simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] <;>
                        exact hConj2 hF)⟩)
              (fun Jg (chG, bnG, gBV, ()) ⟨hgLe, hMpSo, hBnG, hChG⟩ ihg => ?_)
            by_cases hgDone : 64 ≤ gBV.toNat
            · sym => fsteps; tactic =>
                have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe hgDone
                refine ⟨fun g hbt => hMpSo g (hgEq.symm ▸ g.isLt) hbt,
                  fun hF => by have h := hBnG hF; rwa [hgEq, eval_finSum_lt_full] at h,
                  fun hF => by have h := hChG hF; rwa [hgEq, eval_finSum_lt_full] at h⟩
            · have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
              have hg1 := bv64_add1_toNat gBV (Nat.lt_trans (Nat.succ_lt_succ hgLt) (d_true rfl))
              let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
              have hmcnt64 : 64 ≤ mcntS.length := hmcntSL ▸ d_true rfl
              have hmmax64 : 64 ≤ mmaxS.length := hmmaxSL ▸ d_true rfl
              have hgMc : gBV.toNat < mcntS.length := Nat.lt_of_lt_of_le hgLt hmcnt64
              have hgMm : gBV.toNat < mmaxS.length := Nat.lt_of_lt_of_le hgLt hmmax64
              sym =>
                fsteps_nogrp; fstep; ftactic =>
                  have hJStep : (∀ (ch' bn' : BitVec 64),
                      (∀ g : Fin 64, g.val < gBV.toNat + 1 → bit64Test ndTop.mm g.val = true →
                        EvalMpGroupOk P lam0Ws sb0.cjWs mmaxS mcntS ndTop g) →
                      (f64IsFinite bn' = true → f64ValRat bn' ≤
                        finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                          (if bit64Test ndTop.mm g.val then
                            max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0)
                          else 0)) →
                      (f64IsFinite ch' = true → baseConj + (if l0c1HasCompDist st0.flags then
                        finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                          (if bit64Test ndTop.mm g.val then
                            max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0)
                          else 0) else 0) ≤ f64ValRat ch') →
                      J (ch', bn', ()) mS) ∧ True := ⟨by
                    intro ch' bn' h1 h2 h3
                    apply hJ (ch', bn', ()) mS
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hg1]; exact n_sub_succ_lt hgLt
                      · tactic =>
                          refine ⟨hg1 ▸ hgLt, fun g hg => h1 g (by rw [hg1] at hg; exact hg),
                            fun hF => by rw [hg1]; exact h2 hF,
                            fun hF => by rw [hg1]; exact h3 hF⟩, trivial⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hErrMp 8#64 _ (by fperm)
                    · ftactic =>
                        have hbtT : bit64Test ndTop.mm gF.val = true := by
                          rw [bit64Test_eq_true]
                          exact bit_test_ne_zero_iff.mp (by assumption)
                        have hcntPos : 0 < (mcntS.getD gF.val 0#64).toNat := by
                          dsimp only [gF]; rw [← getElem_eq_getD mcntS 0#64 hgMc rfl]
                          exact Nat.pos_of_ne_zero fun hz =>
                            (by assumption : mcntS[gBV.toNat]'hgMc ≠ 0#64)
                              (BitVec.eq_of_toNat_eq hz)
                        have hmgF : f64IsFinite (mmaxS.getD gF.val 0#64) = true :=
                          ((hmp' gF).2 hcntPos).1
                        have hmgEq : mmaxS[gBV.toNat]'hgMm = mmaxS.getD gF.val 0#64 :=
                          getElem_eq_getD mmaxS 0#64 hgMm rfl
                        have hStepMp : ∀ g : Fin 64, g.val < gBV.toNat + 1 →
                            bit64Test ndTop.mm g.val = true →
                            EvalMpGroupOk P lam0Ws sb0.cjWs mmaxS mcntS ndTop g := by
                          intro g hg hbt
                          by_cases hgg : g.val = gBV.toNat
                          · have hgf : g = gF := Fin.ext hgg; subst hgf
                            exact ⟨hcntPos, hmgF, fun j => ((hmp' gF).2 hcntPos).2 j j.isLt⟩
                          · exact hMpSo g (n_lt_succ_ne hg hgg) hbt
                        rw [hmgEq]
                        refine eval_fin_mp_body_wp hAddLo hAddHi hSubLo hSubHiPos hmuF hmgF
                          hBnG hChG ?_
                        intro ch' bn' hBn' hCh'
                        refine hJStep.1 ch' bn' hStepMp
                          (fun hF => by
                            have h := hBn' hF; rw [eval_finSum_step hgLt]
                            simp only [gF, hbtT, ↓reduceIte]; exact h)
                          (fun hF => by
                            have h := hCh' hF; rw [hCompDEq] at h
                            by_cases hcd : l0c1HasCompDist st0.flags = true
                            · simp only [hcd, ↓reduceIte] at h ⊢
                              rw [eval_finSum_step hgLt]; simp only [gF, hbtT, ↓reduceIte]
                              rw [Rat.add_assoc] at h; exact h
                            · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at h ⊢
                              exact h)
                    · tactic => exact hErrMp 5#64 _ (by fperm)
                    · tactic =>
                        have hbtF : bit64Test ndTop.mm gF.val = false :=
                          Bool.eq_false_iff.mpr fun h => by
                            rw [bit64Test_eq_true] at h
                            have h0 : ((ndTop.mm >>> gBV.toNat) &&& 1#64) = 0#64 := by assumption
                            rw [h0] at h; cases h
                        exact hJStep.1 chG bnG
                          (fun g hg hbt => by
                            by_cases hgg : g.val = gBV.toNat
                            · have hgf : g = gF := Fin.ext hgg; subst hgf; rw [hbtF] at hbt
                              cases hbt
                            · exact hMpSo g (n_lt_succ_ne hg hgg) hbt)
                          (fun hBF => by
                            have hp := hBnG hBF; rw [eval_finSum_step hgLt]
                            simp [gF, hbtF, Rat.add_zero]; exact hp)
                          (fun hCF => by
                            have hp := hChG hCF
                            by_cases hcd : l0c1HasCompDist st0.flags = true
                            · rw [ite_eq_left hcd] at hp ⊢; rw [eval_finSum_step hgLt]
                              simp [gF, hbtF, Rat.add_zero]; exact hp
                            · rw [ite_eq_right hcd] at hp ⊢; exact hp)
        · tactic =>
            have hmm0 : ndTop.mm = 0#64 := by assumption
            have hbtAllF : ∀ g : Fin 64, bit64Test ndTop.mm g.val = false := fun g =>
              Bool.eq_false_iff.mpr fun h => by rw [bit64Test_eq_true, hmm0] at h; simp at h
            have hz : ∀ fn : Fin 64 → Rat,
                finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then fn g else 0) = 0 :=
              fun fn => by
                rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hbtAllF g])]
                exact finSum_zero
            refine ⟨fun g hbt => (by rw [hbtAllF g] at hbt; cases hbt),
              fun _ => by
                rw [hz]; change f64ValRat 0#64 ≤ 0; rw [f64ValRat_zero]; exact Rat.le_refl,
              fun hF => by
                rw [hz]
                by_cases hcd : l0c1HasCompDist st0.flags = true <;>
                  simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] <;>
                  exact hConj2 hF⟩)
    (fun _ (conj3, bonus3, ()) ⟨hMpFinal, hBn3, hCh3⟩ => ?_)
  exact eval_fin_tail_wp hAddLo hSubLo hSubHi hsbWf hM1 hclgSL hmmaxSL hmcntSL htbSL hClgKeep
    hk1LeK ⟨hk1Full, hCFull, hDFull, hFlFull, hModeFull, hMpFull⟩ hMpFinal hBn3 hCh3 hmS
    hErrWork hOkWork

private theorem eval_fin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {stPtr topPtr muB k1 fixLam0 conjHi : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rstatic R : Mem 64 → Prop} {mS : Mem 64}
    (hpM : P.p ≤ l0c1MaxP)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hClgKeep : ∀ k, P.p ≤ k → clgS.getD k 0#64 = sb0.tileClGWs.getD k 0#64)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (f64ValRat muB) P.p k1 fixLam0 conjHi clgS mmaxS mcntS sb0.cjWs tmpBetaS)
    (hmS : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clgS mmaxS mcntS tmpBetaS Rstatic R mS)
    (hErrWork : EvalErrWork P stPtr topPtr st0 sb0 topInit Rstatic R Q)
    (hOkWork : EvalOkWork P lam0Ws compWs stPtr topPtr muB st0 sb0 topInit Rstatic R Q) :
    wp Γ Q X (evalFinSub muB stPtr st0.cardK
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      compDB k1 fixLam0 conjHi) mS := by
  unfold evalFinSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  rcases hScanS with ⟨hk1Full, hCFull, hDFull, hFlFull, hModeFull, hMpFull⟩
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hErrWork 8#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL (by fperm)
    · ftactic =>
        have hk1LeK : k1.toNat ≤ st0.cardK.toNat := Nat.le_of_not_lt hc
        refine eval_join_same (ts := [f64])
          (fun (conj1, ()) => f64IsFinite conj1 = true →
            ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
              (if l0c1HasCompDist st0.flags then
                finSum (fun k : Fin P.p =>
                  if ndTop.raw k = 2#8 then f64ValRat (sb0.cjWs.getD k.val 0#64) else 0)
              else
                finSum (fun k : Fin P.p =>
                  if ndTop.raw k = 1#8 then 0
                  else if ndTop.raw k = 2#8 then f64ValRat (sb0.cjWs.getD k.val 0#64)
                  else if ndTop.raw k = 0#8 then f64ValRat (tmpBetaS.getD k.val 0#64)
                  else max 0 (f64ValRat (sb0.cjWs.getD k.val 0#64) - lam0 k - f64ValRat muB))) ≤
              f64ValRat conj1)
          (fun Jk hJk => by
            sym =>
              fsteps
              · fcall hMulHi; rename_i rmu hRmu
                fcall hAddHi; rename_i chN hChN
                fsteps; tactic =>
                  intro hN; obtain ⟨hCF, hRmuF, hAdd⟩ := hChN hN
                  obtain ⟨_, _, hMul⟩ := hRmu hRmuF
                  have hflt := uitofp64_exact_lt_2_53 (st0.cardK.toNat - k1.toNat)
                    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hKLe hpM))
                      (d_true rfl))
                  change f64ValRat (f64OfInt ((st0.cardK.toNat - k1.toNat : Nat) : Int)) *
                    f64ValRat muB ≤ f64ValRat rmu at hMul
                  rw [hflt.2] at hMul
                  by_cases hcd : l0c1HasCompDist st0.flags = true
                  · rw [ite_eq_left hcd] at hModeFull ⊢
                    have hp := hModeFull.1 hCF; rw [rangeSum_full] at hp; grind
                  · rw [ite_eq_right hcd] at hModeFull ⊢
                    have hp := hModeFull hCF; rw [rangeSum_full] at hp; grind
              all_goals tactic =>
                intro hCF
                have hprod0 : ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB = 0 := by
                  first
                  | (have h0 : st0.cardK.toNat - k1.toNat = 0 := by
                       have hle : st0.cardK.toNat ≤ k1.toNat := by
                         first
                         | exact Nat.le_of_not_lt hc
                         | assumption
                         | exact Nat.le_of_eq (congrArg BitVec.toNat (by assumption)).symm
                       exact Nat.sub_eq_zero_of_le hle
                     rw [h0]; simp [Rat.zero_mul])
                  | (have hmu0 : f64ValRat muB = 0 := by
                       refine Classical.byContradiction fun hnz => ?_
                       have hgt := (fcmpLeaf_gt_zero_iff hmuF).mpr (by grind)
                       have hf : fcmpLeaf .gt .d muB 0#64 = false := by
                         first | assumption | (change fcmpLeaf .gt .d muB 0 = false; assumption)
                       rw [hgt] at hf; cases hf
                     simp [hmu0, Rat.mul_zero])
                rw [hprod0, Rat.zero_add]
                by_cases hcd : l0c1HasCompDist st0.flags = true
                · rw [ite_eq_left hcd] at hModeFull ⊢
                  have hp := hModeFull.1 hCF; rwa [rangeSum_full] at hp
                · rw [ite_eq_right hcd] at hModeFull ⊢
                  have hp := hModeFull hCF; rwa [rangeSum_full] at hp)
          (fun _ (conj1, ()) hConj1 => ?_)
        let baseConj : Rat :=
          evalConjBase P lam0Ws sb0.cjWs clgS tmpBetaS st0.flags st0.nComps.toNat st0.cardK.toNat
            ndTop muB k1
        sym => fsteps_nogrp; ftactic =>
          refine eval_join_same (ts := [f64])
            (fun (conj2, ()) => f64IsFinite conj2 = true → baseConj ≤ f64ValRat conj2)
            (fun Jc hJc => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcdT : l0c1HasCompDist st0.flags = true := by rw [← hCompDEq]; assumption
                    have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
                    have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
                    have hModeT := hModeFull; rw [ite_eq_left hcdT] at hModeT
                    have hmClg := eval_fin_clg_pack hmS
                    clear hmS
                    refine wp_loop_inv_same (ts := [f64, i64])
                      (fun (chC, cBV, ()) => cBV.toNat ≤ st0.nComps.toNat ∧
                        (f64IsFinite chC = true →
                          ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
                            finSum (fun k : Fin P.p =>
                              if ndTop.raw k = 2#8 then f64ValRat (sb0.cjWs.getD k.val 0#64)
                              else 0) +
                            finSum (fun c : Fin st0.nComps.toNat =>
                              if c.val < cBV.toNat then f64ValRat (clgS.getD c.val 0#64) else 0) ≤
                            f64ValRat chC))
                      (fun (_, cBV, ()) => st0.nComps.toNat - cBV.toNat)
                      (fun Jcl hJcl => by
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨Nat.zero_le _, fun hF => ?_⟩
                          rw [h0BV, eval_finSum_lt_zero, Rat.add_zero]
                          have h := hConj1 hF; rwa [ite_eq_left hcdT] at h)
                      (fun Jcl (chC, cBV, ()) ⟨hcLe, hChC⟩ ihcl => ?_)
                    by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
                    · sym => fsteps; tactic =>
                        intro hF; have h := hChC hF
                        have hcEq : cBV.toNat = st0.nComps.toNat := Nat.le_antisymm hcLe hcDone
                        rw [hcEq, eval_finSum_lt_full] at h
                        dsimp only [baseConj]; rw [ite_eq_left hcdT]; grind
                    · have hcLt : cBV.toNat < st0.nComps.toNat := Nat.lt_of_not_ge hcDone
                      have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLe
                      have hcLen : cBV.toNat < clgS.length := hclgSL ▸ n_lt_16mul hcLtP
                      have hc1 := bv64_add1_16k (Nat.le_trans (Nat.le_of_lt hcLtP) hpM)
                      have hcgF : f64IsFinite (clgS.getD cBV.toNat 0#64) = true :=
                        (hModeT.2 cBV.toNat hcLt).1
                      have hcgEq : clgS[cBV.toNat]'hcLen = clgS.getD cBV.toNat 0#64 :=
                        getElem_eq_getD clgS 0#64 hcLen rfl
                      sym =>
                        fsteps_nogrp; ftactic =>
                          refine eval_join_same (ts := [f64])
                            (fun (chN, ()) => f64IsFinite chN = true →
                              ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
                                finSum (fun k : Fin P.p =>
                                  if ndTop.raw k = 2#8 then f64ValRat (sb0.cjWs.getD k.val 0#64)
                                  else 0) +
                                finSum (fun c : Fin st0.nComps.toNat =>
                                  if c.val < cBV.toNat + 1 then f64ValRat (clgS.getD c.val 0#64)
                                  else 0) ≤ f64ValRat chN)
                            (fun Jcs hJcs => by
                              sym =>
                                fsteps_nogrp
                                · fcall hAddHi; rename_i chN hChN; fsteps_nogrp; tactic =>
                                    intro hN; obtain ⟨hCF, _, hAdd⟩ := hChN hN
                                    rw [hcgEq] at hAdd
                                    have hp := hChC hCF; rw [eval_finSum_step hcLt]; grind
                                · tactic =>
                                    intro hCF; have hp := hChC hCF
                                    have hcgLe0 := eval_gt0_false_le hcgF (by
                                      rw [← hcgEq]
                                      first
                                      | assumption
                                      | (change fcmpLeaf .gt .d (clgS[cBV.toNat]'hcLen) 0 = false;
                                         assumption))
                                    rw [eval_finSum_step hcLt]; grind)
                            (fun _ (chN, ()) hChN => by
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hc1]; exact n_sub_succ_lt hcLt
                                · tactic => exact ⟨hc1 ▸ hcLt,
                                    fun hF => by rw [hc1]; exact hChN hF⟩)
                · tactic =>
                    have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
                    intro hF; have h := hConj1 hF
                    dsimp only [baseConj]
                    simp only [hcdF, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
            (fun _ (conj2, ()) hConj2 => ?_)
          exact eval_fin_mp_wp hAddLo hAddHi hSubLo hSubHiPos hsbWf hM1 hmuF hCompDEq
            hclgSL hmmaxSL hmcntSL htbSL hClgKeep hk1LeK
            ⟨hk1Full, hCFull, hDFull, hFlFull, hModeFull, hMpFull⟩ hConj2 hmS hErrWork hOkWork

/-! ## 4. Column-Scan WP Lemmas (`evalColAstMp`, `evalColAstUndec`, `evalColAst`, `evalColLoop`) -/

private def evalColSh (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (Rstatic : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 8#64) st0.cert.D_lo ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆ Rstatic)

private def evalColMem (stPtr topPtr errC : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (topInit : List (BitVec 8)) (clg mmax mcnt tmpB : List (BitVec 64))
    (Rstatic R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
  cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
  cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
  array (t := i8) topPtr topInit ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
  array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
  array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pTmpBeta tmpB ⋆
  evalColSh stPtr st0 sb0 Rstatic ⋆ R

private def evalAstCore (stPtr errC : BitVec 64) (st0 : BwenL0C1StateStruct)
    (clg mmax mcnt tmpB : List (BitVec 64)) (Rast : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
  cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
  cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ array64 st0.pTileClG clg ⋆
  array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆
  array64 st0.pTmpBeta tmpB ⋆ Rast

private theorem eval_col_pack {stPtr topPtr errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo errC sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m) :
    evalColMem stPtr topPtr errC st0 sb0 topInit clg mmax mcnt tmpBeta Rstatic R m := by
  unfold evalWorkMem at h; unfold evalColMem evalColSh Shield; fperm h

private theorem eval_col_unpack {stPtr topPtr errC : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg mmax mcnt tmpBeta : List (BitVec 64)} {Rstatic R : Mem 64 → Prop} {m : Mem 64}
    (h : evalColMem stPtr topPtr errC st0 sb0 topInit clg mmax mcnt tmpBeta Rstatic R m) :
    evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo errC sb0.tileF64Ws
      clg mmax mcnt tmpBeta Rstatic R m := by
  unfold evalWorkMem; unfold evalColMem evalColSh Shield at h; fperm h

private abbrev EvalErrAst (P : UnifiedProb) (stPtr : BitVec 64)
    (st0 : BwenL0C1StateStruct) (Rast R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (errC : BitVec 64) (clg mmax mcnt tmpB : List (BitVec 64)) (m' : Mem 64),
    clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 →
    mcnt.length = l0c1TileB * 64 → tmpB.length = P.p →
    (evalAstCore stPtr errC st0 clg mmax mcnt tmpB Rast ⋆ R) m' → Q (false, ()) m'

private abbrev EvalAstPost (P : UnifiedProb) (lam0Ws compWs cjWs clgS : List (BitVec 64))
    (stPtr muB k1 fixLam0 ch' jBV : BitVec 64) (st0 : BwenL0C1StateStruct) (ndTop : L0C1Node P.p)
    (Rast R : Mem 64 → Prop) (mN : Mem 64) : Prop :=
  ∃ clgN mmaxN mcntN tmpBN : List (BitVec 64),
    (evalAstCore stPtr st0.cert.err_code st0 clgN mmaxN mcntN tmpBN Rast ⋆ R) mN ∧
    clgN.length = l0c1TileB * P.p ∧ mmaxN.length = l0c1TileB * 64 ∧
    mcntN.length = l0c1TileB * 64 ∧ tmpBN.length = P.p ∧
    (∀ k, P.p ≤ k → clgN.getD k 0#64 = clgS.getD k 0#64) ∧
    EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (f64ValRat muB) (jBV.toNat + 1) k1 fixLam0 ch' clgN mmaxN mcntN cjWs tmpBN

private abbrev EvalJbAst (P : UnifiedProb) (lam0Ws compWs cjWs clgS : List (BitVec 64))
    (stPtr muB k1 fixLam0 jBV : BitVec 64) (st0 : BwenL0C1StateStruct) (ndTop : L0C1Node P.p)
    (Rast R : Mem 64 → Prop) (Jb : Cont [f64]) : Prop :=
  ∀ (ch' : BitVec 64) (mN : Mem 64),
    EvalAstPost P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 ch' jBV st0 ndTop Rast R mN →
    Jb (ch', ()) mN

private abbrev EvalJStepAst (P : UnifiedProb) (lam0Ws compWs cjWs clgS : List (BitVec 64))
    (stPtr muB jBV : BitVec 64) (st0 : BwenL0C1StateStruct) (ndTop : L0C1Node P.p)
    (Rast R : Mem 64 → Prop) (J : Cont [i64, f64, f64]) : Prop :=
  (∀ (k1' fl' ch' : BitVec 64) (clgN mmaxN mcntN tmpBN : List (BitVec 64)) (mN : Mem 64),
    (evalAstCore stPtr st0.cert.err_code st0 clgN mmaxN mcntN tmpBN Rast ⋆ R) mN →
    clgN.length = l0c1TileB * P.p → mmaxN.length = l0c1TileB * 64 →
    mcntN.length = l0c1TileB * 64 → tmpBN.length = P.p →
    (∀ k, P.p ≤ k → clgN.getD k 0#64 = clgS.getD k 0#64) →
    EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (f64ValRat muB) (jBV.toNat + 1) k1' fl' ch' clgN mmaxN mcntN cjWs tmpBN →
    J (k1', fl', ch', ()) mN) ∧ True

private theorem eval_col_ast_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {lam0Ptr compPtr stPtr muB k1 fixLam0 conjHi jBV cj gBV gjHi : BitVec 64}
    {compDB : Bool} {Jb : Cont [f64]}
    {P : UnifiedProb} {lam0Ws compWs cjWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {ndTop : L0C1Node P.p}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rast R : Mem 64 → Prop} {mA : Mem 64} {gF : Fin 64}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hgBV : gBV.toNat = gF.val)
    (hAstG : ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + gF.val))
    (hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8)
    (hmmNe : ndTop.mm ≠ 0#64)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hcjEq : cj = cjWs.getD jBV.toNat 0#64)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjWs tmpBetaS)
    (hcjF : f64IsFinite cj = true) (hgjF : f64IsFinite gjHi = true)
    (hgjGe : f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) ≤ f64ValRat gjHi)
    (hmA : (evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaS Rast ⋆ R) mA)
    (hErrA : EvalErrAst P stPtr st0 Rast R Q)
    (hJb : EvalJbAst P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 jBV st0 ndTop Rast R Jb) :
    wp Γ Q X (evalColAstMpSub lam0Ptr muB stPtr compDB conjHi jBV cj (Jb, ()) gBV gjHi) mA := by
  unfold evalColAstMpSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hNe2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by rw [hAstG]; exact (bv8_3_add_ne gF).2.2
  have hNe0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 0#8 := by rw [hAstG]; exact (bv8_3_add_ne gF).1
  have hgFC : gF.val < mcntS.length := hmcntSL.symm ▸ n_lt_16mul gF.isLt
  have hgFM : gF.val < mmaxS.length := hmmaxSL.symm ▸ n_lt_16mul gF.isLt
  have hgLenC : gBV.toNat < mcntS.length := hgBV.symm ▸ hgFC
  have hgLenM : gBV.toNat < mmaxS.length := hgBV.symm ▸ hgFM
  unfold evalAstCore at hmA
  refine eval_join_group (ts := [])
    (fun () mM =>
      ∃ mmaxM : List (BitVec 64),
        (evalAstCore stPtr st0.cert.err_code st0 clgS mmaxM mcntS tmpBetaS Rast ⋆ R) mM ∧
        mmaxM.length = l0c1TileB * 64 ∧
        (∀ g : Fin 64, g ≠ gF → mmaxM.getD g.val 0#64 = mmaxS.getD g.val 0#64) ∧
        f64IsFinite (mmaxM.getD gF.val 0#64) = true ∧
        f64ValRat cj - lam0 jF ≤ f64ValRat (mmaxM.getD gF.val 0#64) ∧
        (0 < (mcntS.getD gF.val 0#64).toNat →
          f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat (mmaxM.getD gF.val 0#64)))
    (fun Jm hJm => by
      refine eval_join_group (ts := [])
        (fun () m1 => m1 = mA ∧
          (0 < (mcntS.getD gF.val 0#64).toNat →
            f64ValRat (mmaxS.getD gF.val 0#64) ≤ f64ValRat gjHi))
        (fun Js1 hJs1 => by
          sym =>
            fsteps_nogrp
            · tactic =>
                refine ⟨rfl, fun hpos => ?_⟩
                have h0 : mcntS[gBV.toNat]'hgLenC = 0#64 := by assumption
                rw [getElem_eq_getD mcntS 0#64 hgLenC rfl, hgBV] at h0
                rw [h0] at hpos; simp at hpos
            · tactic =>
                refine ⟨rfl, fun hpos => ?_⟩
                have hmF := ((hScanS.2.2.2.2.2 hmmNe gF).2 hpos).1
                have hgt : fcmpLeaf .gt .d gjHi (mmaxS[gBV.toNat]'hgLenM) = true := by assumption
                rw [getElem_eq_getD mmaxS 0#64 hgLenM rfl, hgBV] at hgt
                exact Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hgjF hmF).mp hgt)
            · tactic =>
                have hpos : 0 < (mcntS.getD gF.val 0#64).toNat := by
                  rw [← hgBV, ← getElem_eq_getD mcntS 0#64 hgLenC rfl]
                  have hne : mcntS[gBV.toNat]'hgLenC ≠ 0#64 := by assumption
                  exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
                have hmF := ((hScanS.2.2.2.2.2 hmmNe gF).2 hpos).1
                have hle := eval_gt_false_le hgjF hmF (by
                  rw [← hgBV, ← getElem_eq_getD mmaxS 0#64 hgLenM rfl]; assumption)
                exact ⟨mmaxS, (by unfold evalAstCore; exact hmA), hmmaxSL, fun _ _ => rfl, hmF,
                  by grind, fun _ => Rat.le_refl⟩)
        (fun _ () _ ⟨rfl, hMono⟩ => by
          sym => fsteps_nogrp; tactic =>
            refine ⟨mmaxS.set gF.val gjHi, by unfold evalAstCore; rw [← hgBV]; fperm!,
              by simp [hmmaxSL],
              (fun g hne => by
                rw [list_set_getD_eq _ _ _ _ _ hgFM]
                simp [show g.val ≠ gF.val from fun h => hne (Fin.ext h)]),
              (by rw [list_set_getD_eq _ _ _ _ _ hgFM]; simp [hgjF]),
              (by rw [list_set_getD_eq _ _ _ _ _ hgFM]; simp only [↓reduceIte]; exact hgjGe),
              (fun hpos => by
                rw [list_set_getD_eq _ _ _ _ _ hgFM]; simp only [↓reduceIte]; exact hMono hpos)⟩))
    (fun _ () mM ⟨mmaxM, hmM, hmmaxML, hmmaxOth, hmmaxGF, hmmaxGGe, hmmaxGMono⟩ => ?_)
  unfold evalAstCore at hmM
  have hmcntLtP : (mcntS.getD gF.val 0#64).toNat ≤ P.p := by
    rw [(hScanS.2.2.2.2.2 hmmNe gF).1]; exact finCount_le_card _
  have hmcntInc : ((mcntS.getD gF.val 0#64) + 1#64).toNat = (mcntS.getD gF.val 0#64).toNat + 1 :=
    bv64_add1_16k (Nat.le_trans hmcntLtP hpM)
  let mcntM := mcntS.set gF.val (mcntS.getD gF.val 0#64 + 1#64)
  have hmcntML : mcntM.length = l0c1TileB * 64 := by simp [mcntM, hmcntSL]
  have hMpStep : ndTop.mm ≠ 0#64 → ∀ g : Fin 64,
      (mcntM.getD g.val 0#64).toNat = (mcntS.getD g.val 0#64).toNat +
        (if ndTop.raw ⟨jBV.toNat, hjLt⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + g.val) →
        f64IsFinite (mmaxM.getD g.val 0#64) = true ∧
        f64ValRat (cjWs.getD jBV.toNat 0#64) - lam0 ⟨jBV.toNat, hjLt⟩ ≤
          f64ValRat (mmaxM.getD g.val 0#64) ∧
        (0 < (mcntS.getD g.val 0#64).toNat →
          f64ValRat (mmaxS.getD g.val 0#64) ≤ f64ValRat (mmaxM.getD g.val 0#64))) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
        mmaxM.getD g.val 0#64 = mmaxS.getD g.val 0#64) := by
    intro _ g
    dsimp only [mcntM]; rw [list_set_getD_eq _ _ _ _ _ hgFC]
    by_cases hgg : g = gF
    · subst hgg; simp only [↓reduceIte]
      refine ⟨by rw [hAstG]; simp only [beq_self_eq_true, ↓reduceIte, hmcntInc],
        fun _ => ⟨hmmaxGF, by rw [← hcjEq]; exact hmmaxGGe, hmmaxGMono⟩, fun h => absurd hAstG h⟩
    · have hneV : g.val ≠ gF.val := fun h => hgg (Fin.ext h)
      have hneT : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) := by
        rw [hAstG]; intro heq; have h1 := congrArg BitVec.toNat heq
        have hlt8 : ∀ x : Fin 64, 3 + x.val < 256 := fun x =>
          Nat.lt_trans (Nat.add_lt_add_left x.isLt 3) (d_true rfl : 3 + 64 < 256)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hlt8 gF), Nat.mod_eq_of_lt (hlt8 g)] at h1
        exact hgg (Fin.ext (Nat.add_left_cancel h1).symm)
      simp [hneV, hneT]; exact hmmaxOth g hgg
  have hmcntMEq : mcntM = mcntS.set gBV.toNat (mcntS[gBV.toNat]'hgLenC + 1#64) := by
    dsimp only [mcntM]; rw [← hgBV, getElem_eq_getD mcntS 0#64 hgLenC rfl]
  sym =>
    fsteps_nogrp; ftactic =>
      refine eval_join_group (ts := [f64])
        (fun (ch', ()) mN =>
          EvalAstPost P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 ch' jBV st0 ndTop Rast R mN)
        (fun Jc hJc => ?_)
        (fun _ (ch', ()) mN h => hJb ch' mN h)
      sym =>
        fsteps_nogrp
        · -- `comp_d`: skip `conj_hi`!
          tactic =>
            have hcdT : l0c1HasCompDist st0.flags = true := by rw [← hCompDEq]; assumption
            have hMode := hScanS.2.2.2.2.1; rw [ite_eq_left hcdT] at hMode
            refine ⟨clgS, mmaxM, mcntM, tmpBetaS, by unfold evalAstCore; rw [hmcntMEq]; fperm!,
              hclgSL, hmmaxML, hmcntML, htbSL, fun _ _ => rfl, ?_⟩
            refine evalScanInv_step_active hjLt (hcjEq ▸ hcjF) (fun _ _ => rfl)
              (fun h0 => absurd h0 hNe0) hScanS (by simp [hNe2])
              (fun hF => by simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
              (by
                rw [ite_eq_left hcdT]
                exact ⟨fun hF => by
                    simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩,
                  fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl, fun _ h0 => absurd h0 hNe0⟩⟩)
              hMpStep
        · -- `!comp_d`: `dh = sub_hi(cj, add_lo(lam0[j], mu))`
          ftactic =>
            refine eval_wp_ro_lam0
              (P := evalAstCore stPtr st0.cert.err_code st0 clgS mmaxM mcntM tmpBetaS Rast)
              (by unfold evalAstCore; rw [hmcntMEq]; fperm!) hRo fun ⟨RlM, hRlM⟩ => ?_
            sym =>
              fsteps_nogrp
              fcall hAddLo; rename_i lmLo hLmLo
              fcall hSubHi; rename_i dh hDh
              fsteps
              · -- `is_finite(dh) && dh > 0.0`
                fcall hAddHi; rename_i chN hChN; fsteps; tactic =>
                  have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
                  have hdhF : f64IsFinite dh = true :=
                    (f64IsFinite_iff_expMask dh).mpr (by assumption)
                  have hdhPos : 0 < f64ValRat dh := (fcmpLeaf_gt_zero_iff hdhF).mp (by assumption)
                  obtain ⟨_, hlmF, hdhGe⟩ := hDh hdhF
                  obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                  rw [getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl] at hlmLe
                  rw [hcjEq] at hdhGe
                  refine ⟨clgS, mmaxM, mcntM, tmpBetaS,
                    by unfold evalAstCore; rw [hmcntMEq]; fperm!,
                    hclgSL, hmmaxML, hmcntML, htbSL, fun _ _ => rfl, ?_⟩
                  refine evalScanInv_step_active hjLt (hcjEq ▸ hcjF) (fun _ _ => rfl)
                    (fun h0 => absurd h0 hNe0) hScanS (by simp [hNe2])
                    (fun hF => by simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                    (by
                      rw [ite_eq_right (by rw [hcdF]; decide)]; intro hF
                      simp [hNotF0, hNe2, hNe0]; obtain ⟨hCh0, _, hAdd⟩ := hChN hF
                      exact ⟨hCh0, eval_add_max_le hlmLe hdhGe (Rat.le_of_lt hdhPos) hAdd⟩)
                    hMpStep
              · -- `is_finite(dh) && !(dh > 0.0)`
                tactic =>
                  have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
                  have hdhF : f64IsFinite dh = true :=
                    (f64IsFinite_iff_expMask dh).mpr (by assumption)
                  obtain ⟨_, hlmF, hdhGe⟩ := hDh hdhF
                  obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                  rw [getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl] at hlmLe
                  rw [hcjEq] at hdhGe
                  have hdhLe0 := eval_gt0_false_le hdhF (by
                    first | assumption | (change fcmpLeaf .gt .d dh 0 = false; assumption))
                  refine ⟨clgS, mmaxM, mcntM, tmpBetaS,
                    by unfold evalAstCore; rw [hmcntMEq]; fperm!,
                    hclgSL, hmmaxML, hmcntML, htbSL, fun _ _ => rfl, ?_⟩
                  refine evalScanInv_step_active hjLt (hcjEq ▸ hcjF) (fun _ _ => rfl)
                    (fun h0 => absurd h0 hNe0) hScanS (by simp [hNe2])
                    (fun hF => by simp [hNe2]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
                    (by
                      rw [ite_eq_right (by rw [hcdF]; decide)]; intro hF
                      simp [hNotF0, hNe2, hNe0]
                      exact ⟨hF, eval_add_max_le_self hlmLe hdhGe hdhLe0⟩)
                    hMpStep
              · -- `!is_finite(dh)`: error 5!
                tactic =>
                  exact hErrA 5#64 clgS mmaxM mcntM tmpBetaS _ hclgSL hmmaxML hmcntML htbSL
                    (by unfold evalAstCore; rw [hmcntMEq]; fperm!)

private theorem eval_col_ast_undec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {lam0Ptr compPtr stPtr muB k1 fixLam0 conjHi jBV dh : BitVec 64}
    {compDB : Bool} {Jb : Cont [f64]}
    {P : UnifiedProb} {lam0Ws compWs cjWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {ndTop : L0C1Node P.p}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rast R : Mem 64 → Prop} {mA : Mem 64}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hAst0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 0#8)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hcjF : f64IsFinite (cjWs.getD jBV.toNat 0#64) = true)
    (hdhF : f64IsFinite dh = true)
    (hdhGe : f64ValRat (cjWs.getD jBV.toNat 0#64) - f64ValRat (lam0Ws.getD jBV.toNat 0#64) -
      f64ValRat muB ≤ f64ValRat dh)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjWs tmpBetaS)
    (hmA : (evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaS Rast ⋆ R) mA)
    (hJb : EvalJbAst P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 jBV st0 ndTop Rast R Jb) :
    wp Γ Q X (evalColAstUndecSub compPtr stPtr compDB conjHi jBV (Jb, ()) dh) mA := by
  unfold evalColAstUndecSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hMpU : ndTop.mm ≠ 0#64 → ∀ g : Fin 64,
      (mcntS.getD g.val 0#64).toNat = (mcntS.getD g.val 0#64).toNat +
        (if ndTop.raw ⟨jBV.toNat, hjLt⟩ == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + g.val) →
        f64IsFinite (mmaxS.getD g.val 0#64) = true ∧
        f64ValRat (cjWs.getD jBV.toNat 0#64) - lam0 ⟨jBV.toNat, hjLt⟩ ≤
          f64ValRat (mmaxS.getD g.val 0#64) ∧
        (0 < (mcntS.getD g.val 0#64).toNat →
          f64ValRat (mmaxS.getD g.val 0#64) ≤ f64ValRat (mmaxS.getD g.val 0#64))) ∧
      (ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ BitVec.ofNat 8 (3 + g.val) →
        mmaxS.getD g.val 0#64 = mmaxS.getD g.val 0#64) :=
    fun _ g => ⟨by simp [hAst0, (bv8_3_add_ne g).1.symm],
      fun h => absurd (hAst0.symm.trans h) (bv8_3_add_ne g).1.symm, fun _ => rfl⟩
  refine eval_join_same (ts := [f64])
    (fun (dhp, ()) => f64IsFinite dhp = true ∧ 0 ≤ f64ValRat dhp ∧
      f64ValRat (cjWs.getD jBV.toNat 0#64) - lam0 jF - f64ValRat muB ≤ f64ValRat dhp)
    (fun Jp hJp => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hpos : 0 < f64ValRat dh := (fcmpLeaf_gt_zero_iff hdhF).mp (by assumption)
            exact ⟨hdhF, Rat.le_of_lt hpos, hdhGe⟩
        · tactic =>
            have hle0 := eval_gt0_false_le hdhF (by
              first | assumption | (change fcmpLeaf .gt .d dh 0 = false; assumption))
            exact ⟨f64IsFinite_zero,
              (by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl),
              (by change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]; grind)⟩)
    (fun _ (dhp, ()) ⟨hdhpF, hdhpNN, hdhpGe⟩ => ?_)
  let tmpBetaN := tmpBetaS.set jBV.toNat dhp
  have htbNL : tmpBetaN.length = P.p := by simp [tmpBetaN, htbSL]
  have hjTb : jBV.toNat < tmpBetaS.length := htbSL.symm ▸ hjLt
  have htbKeep : ∀ k : Fin P.p, k.val < jBV.toNat →
      tmpBetaN.getD k.val 0#64 = tmpBetaS.getD k.val 0#64 := fun k hk => by
    dsimp only [tmpBetaN]; rw [list_set_getD_eq _ _ _ _ _ hjTb]; simp [Nat.ne_of_lt hk]
  have htbAtJ : tmpBetaN.getD jBV.toNat 0#64 = dhp := by
    dsimp only [tmpBetaN]; rw [list_set_getD_eq _ _ _ _ _ hjTb]; simp
  have htbCur : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 0#8 →
      f64IsFinite (tmpBetaN.getD jBV.toNat 0#64) = true ∧
      0 ≤ f64ValRat (tmpBetaN.getD jBV.toNat 0#64) ∧
      f64ValRat (cjWs.getD jBV.toNat 0#64) - lam0 ⟨jBV.toNat, hjLt⟩ - f64ValRat muB ≤
        f64ValRat (tmpBetaN.getD jBV.toNat 0#64) := fun _ => by
    rw [htbAtJ]; exact ⟨hdhpF, hdhpNN, hdhpGe⟩
  have hFlKeep : f64IsFinite fixLam0 = true → f64IsFinite fixLam0 = true ∧
      f64ValRat fixLam0 ≤ f64ValRat fixLam0 + (if ndTop.raw ⟨jBV.toNat, hjLt⟩ = 2#8 then
        lam0 ⟨jBV.toNat, hjLt⟩ else 0) :=
    fun hF => by simp [hAst0]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩
  have hChKeep : f64IsFinite conjHi = true → f64IsFinite conjHi = true ∧
      f64ValRat conjHi + (if ndTop.raw ⟨jBV.toNat, hjLt⟩ = 2#8 then
        f64ValRat (cjWs.getD jBV.toNat 0#64) else 0) ≤ f64ValRat conjHi :=
    fun hF => by simp [hAst0]; exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩
  unfold evalAstCore at hmA
  sym =>
    fsteps_nogrp; ftactic =>
      clear hmA
      refine eval_join_group (ts := [f64])
        (fun (ch', ()) mN =>
          EvalAstPost P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 ch' jBV st0 ndTop Rast R mN)
        (fun Jd hJd => ?_)
        (fun _ (ch', ()) mN h => by sym => fsteps_nogrp; tactic => exact h)
      sym =>
        fsteps_nogrp
        · -- `dhp > 0.0`
          ftactic =>
            by_cases hcdB : l0c1HasCompDist st0.flags = true
            · refine eval_wp_ro_comp
                (P := evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaN Rast)
                (by unfold evalAstCore; dsimp only [tmpBetaN]; fperm!)
                hRo hcdB fun ⟨RcD, hRcD⟩ => ?_
              have hcompL' := hcompL hcdB
              have hcdBT : compDB = true := by rw [hCompDEq, hcdB]
              have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdB] at hVcd
              have hcidLt : compId jF < st0.nComps.toNat := hVcd.2.2 jF
              have hcidEq : (compWs.getD jBV.toNat 0#64).toNat = compId jF := by
                dsimp only [compId]; rw [ite_eq_left hcdB]
              have hjComp : jBV.toNat < compWs.length := hcompL'.symm ▸ hjLt
              have hcidLtP : compId jF < P.p := Nat.lt_of_lt_of_le hcidLt hVcd.2.1
              have hcidClg : compId jF < clgS.length := hclgSL.symm ▸ n_lt_16mul hcidLtP
              have hcidLen : (compWs[jBV.toNat]'hjComp).toNat < clgS.length := by
                rw [getElem_eq_getD compWs 0#64 hjComp rfl, hcidEq]; exact hcidClg
              have hMode := hScanS.2.2.2.2.1; rw [ite_eq_left hcdB] at hMode
              sym =>
                fsteps
                · tactic =>
                    let clgN := clgS.set (compId jF) dhp
                    refine ⟨clgN, mmaxS, mcntS, tmpBetaN, by
                      unfold evalAstCore; dsimp only [clgN, tmpBetaN]
                      rw [← hcidEq, ← getElem_eq_getD compWs 0#64 hjComp rfl]; fperm!,
                      by simp [clgN, hclgSL], hmmaxSL, hmcntSL, htbNL,
                      fun k hk => by
                        dsimp only [clgN]; rw [list_set_getD_eq _ _ _ _ _ hcidClg]
                        simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le hcidLtP hk)], ?_⟩
                    refine evalScanInv_step_active hjLt hcjF htbKeep htbCur hScanS (by simp [hAst0])
                      hFlKeep
                      (by
                        rw [ite_eq_left hcdB]; refine ⟨hChKeep, fun c hc => ?_⟩
                        dsimp only [clgN]; rw [list_set_getD_eq _ _ _ _ _ hcidClg]
                        by_cases hcc : c = compId jF
                        · subst hcc; simp only [↓reduceIte]
                          have hcgF := (hMode.2 (compId jF) hcidLt).1
                          have hgt2 : fcmpLeaf .gt .d dhp
                              (clgS[(compWs[jBV.toNat]'hjComp).toNat]'hcidLen) = true := by
                            assumption
                          rw [getElem_eq_getD clgS 0#64 hcidLen rfl,
                            getElem_eq_getD compWs 0#64 hjComp rfl, hcidEq] at hgt2
                          have hgtC := (fcmpLeaf_eq_rat_gt hdhpF hcgF).mp hgt2
                          exact ⟨hdhpF, Rat.le_of_lt hgtC,
                            fun _ _ => by rw [htbAtJ]; exact Rat.le_refl⟩
                        · simp only [hcc, ↓reduceIte]
                          exact ⟨(hMode.2 c hc).1, Rat.le_refl, fun hcj _ => absurd hcj.symm hcc⟩)
                      hMpU
                · tactic =>
                    have hcgF := (hMode.2 (compId jF) hcidLt).1
                    have hdhpLe := eval_gt_false_le hdhpF hcgF (by
                      rw [← hcidEq, ← getElem_eq_getD compWs 0#64 hjComp rfl,
                        ← getElem_eq_getD clgS 0#64 hcidLen rfl]; assumption)
                    refine ⟨clgS, mmaxS, mcntS, tmpBetaN,
                      by unfold evalAstCore; dsimp only [tmpBetaN]; fperm!,
                      hclgSL, hmmaxSL, hmcntSL, htbNL, fun _ _ => rfl, ?_⟩
                    refine evalScanInv_step_active hjLt hcjF htbKeep htbCur hScanS (by simp [hAst0])
                      hFlKeep
                      (by
                        rw [ite_eq_left hcdB]
                        exact ⟨hChKeep, fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl, fun hcj _ => by
                          subst hcj; rw [htbAtJ]; exact hdhpLe⟩⟩)
                      hMpU
            · have hcdBF : compDB = false := by rw [hCompDEq]; exact Bool.eq_false_iff.mpr hcdB
              sym =>
                fsteps
                fcall hAddHi; rename_i chN hChN; fsteps; tactic =>
                  refine ⟨clgS, mmaxS, mcntS, tmpBetaN,
                    by unfold evalAstCore; dsimp only [tmpBetaN]; fperm!,
                    hclgSL, hmmaxSL, hmcntSL, htbNL, fun _ _ => rfl, ?_⟩
                  refine evalScanInv_step_active hjLt hcjF htbKeep htbCur hScanS (by simp [hAst0])
                    hFlKeep
                    (by
                      rw [ite_eq_right hcdB]; intro hF; rw [htbAtJ]; simp [hAst0]
                      obtain ⟨hCh0, _, hAdd⟩ := hChN hF; exact ⟨hCh0, hAdd⟩)
                    hMpU
        · -- `!(dhp > 0.0)`: `f64ValRat dhp = 0`!
          tactic =>
            have hdhp0 : f64ValRat dhp = 0 :=
              Rat.le_antisymm (eval_gt0_false_le hdhpF (by
                first | assumption | (change fcmpLeaf .gt .d dhp 0 = false; assumption))) hdhpNN
            refine ⟨clgS, mmaxS, mcntS, tmpBetaN,
              by unfold evalAstCore; dsimp only [tmpBetaN]; fperm!,
              hclgSL, hmmaxSL, hmcntSL, htbNL, fun _ _ => rfl, ?_⟩
            refine evalScanInv_step_active hjLt hcjF htbKeep htbCur hScanS (by simp [hAst0])
              hFlKeep
              (by
                by_cases hcd : l0c1HasCompDist st0.flags = true
                · have hMode := hScanS.2.2.2.2.1; rw [ite_eq_left hcd] at hMode
                  rw [ite_eq_left hcd]
                  exact ⟨hChKeep, fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl,
                    fun _ _ => by rw [htbAtJ, hdhp0]; exact (hMode.2 c hc).2.1⟩⟩
                · rw [ite_eq_right hcd]; intro hF; rw [htbAtJ, hdhp0]; simp [hAst0]
                  exact ⟨hF, by rw [Rat.add_zero]; exact Rat.le_refl⟩)
              hMpU

private theorem eval_col_ast_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {lam0Ptr compPtr stPtr muB k1 fixLam0 conjHi jBV cj : BitVec 64}
    {astB : BitVec 8} {compDB : Bool} {J : Cont [i64, f64, f64]}
    {P : UnifiedProb} {lam0Ws compWs cjWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {ndTop : L0C1Node P.p}
    {clgS mmaxS mcntS tmpBetaS : List (BitVec 64)}
    {Rast R : Mem 64 → Prop} {mA : Mem 64}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hjLt : jBV.toNat < P.p) (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hAstEq : astB = ndTop.raw ⟨jBV.toNat, hjLt⟩)
    (hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwfTop : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) ndTop)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (htbSL : tmpBetaS.length = P.p)
    (hcjEq : cj = cjWs.getD jBV.toNat 0#64)
    (hcjF : f64IsFinite cj = true)
    (hScanS : EvalScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      ndTop (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS cjWs tmpBetaS)
    (hmA : (evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaS Rast ⋆ R) mA)
    (hErrA : EvalErrAst P stPtr st0 Rast R Q)
    (hJStep : EvalJStepAst P lam0Ws compWs cjWs clgS stPtr muB jBV st0 ndTop Rast R J) :
    wp Γ Q X (evalColAstSub lam0Ptr compPtr muB stPtr compDB k1 fixLam0 conjHi jBV astB
      (J, ()) cj) mA := by
  unfold evalColAstSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 := by
    have hle : k1.toNat ≤ P.p := by rw [hScanS.1]; exact finCount_le_card _
    exact bv64_add1_16k (Nat.le_trans hle hpM)
  have hRoA := dualRo_lift (m := mA)
    (P := evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaS Rast) hmA hRo
  obtain ⟨⟨RlD, hRlD⟩, _⟩ := hRoA
  have hmAU : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pTmpBeta tmpBetaS ⋆ Rast ⋆ R) mA := by unfold evalAstCore at hmA; exact hmA
  refine eval_join_group (ts := [i64, f64, f64])
    (fun (k1', fl', ch', ()) mN =>
      EvalAstPost P lam0Ws compWs cjWs clgS stPtr muB k1' fl' ch' jBV st0 ndTop Rast R mN)
    (fun Ja hJa => ?_)
    (fun _ (k1', fl', ch', ()) mN ⟨clgN, mmaxN, mcntN, tmpBN, hmN, h1, h2, h3, h4, hck, hSc⟩ =>
      hJStep.1 k1' fl' ch' clgN mmaxN mcntN tmpBN mN hmN h1 h2 h3 h4 hck hSc)
  sym =>
    fsteps_nogrp
    · -- `ast == 2` (`FIXED1`)
      fcall hAddLo; rename_i flN hFlN
      fsteps_nogrp
      fcall hAddHi; rename_i chN hChN
      fsteps_nogrp; tactic =>
        have hf1 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 2#8 := by
          rw [← hAstEq]; exact eval_bv8_eq_of_w32 (b := 2#8) (by assumption)
        refine ⟨clgS, mmaxS, mcntS, tmpBetaS, hmA, hclgSL, hmmaxSL, hmcntSL, htbSL,
          fun _ _ => rfl, ?_⟩
        refine evalScanInv_step_active hjLt (hcjEq ▸ hcjF) (fun _ _ => rfl)
          (fun h0 => absurd (hf1.symm.trans h0) (by decide)) hScanS
          (by simp [hf1, hk1Inc])
          (fun hF => by
            obtain ⟨hFl0, _, hAdd⟩ := hFlN hF
            rw [getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl] at hAdd
            simp [hf1]; exact ⟨hFl0, hAdd⟩)
          (by
            by_cases hcd : l0c1HasCompDist st0.flags = true
            · have hMode := hScanS.2.2.2.2.1; rw [ite_eq_left hcd] at hMode; rw [ite_eq_left hcd]
              refine ⟨(fun hF => by
                obtain ⟨hCh0, _, hAdd⟩ := hChN hF; rw [hcjEq] at hAdd
                simp [hf1]; exact ⟨hCh0, hAdd⟩),
                fun c hc => ⟨(hMode.2 c hc).1, Rat.le_refl,
                  fun _ h0 => absurd (hf1.symm.trans h0) (by decide)⟩⟩
            · rw [ite_eq_right hcd]; intro hF
              obtain ⟨hCh0, _, hAdd⟩ := hChN hF; rw [hcjEq] at hAdd; simp [hf1]; exact ⟨hCh0, hAdd⟩)
          (fun _ g => ⟨by simp [hf1, (bv8_3_add_ne g).2.2.symm], fun h =>
            absurd (hf1.symm.trans h) (bv8_3_add_ne g).2.2.symm, fun _ => rfl⟩)
    · -- `ast != 2`
      ftactic =>
        refine eval_join_group (ts := [f64])
          (fun (ch', ()) mN =>
            EvalAstPost P lam0Ws compWs cjWs clgS stPtr muB k1 fixLam0 ch' jBV st0 ndTop Rast R mN)
          (fun Jb hJb => ?_)
          (fun _ (ch', ()) mN h => by sym => fsteps_nogrp; tactic => exact h)
        sym =>
          fsteps_nogrp
          · -- `ast >= 3 && g >= 64`: error 8!
            tactic =>
              exact hErrA 8#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL
                (by unfold evalAstCore; fperm!)
          · -- `ast >= 3 && g < 64`: `gj_hi = f64_sub_hi(cj, lam0[j])`
            fcall hSubHi; rename_i gjHi hGjHi
            fsteps_nogrp
            · ftactic =>
                have hgjF : f64IsFinite gjHi = true :=
                  (f64IsFinite_iff_expMask gjHi).mpr (by assumption)
                have hgjGe : f64ValRat cj - lam0 jF ≤ f64ValRat gjHi := by
                  have h := (hGjHi hgjF).2.2
                  rwa [getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl] at h
                have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by
                  rw [← hAstEq]
                  first
                  | exact Nat.le_of_not_lt (by assumption)
                  | assumption
                  | (rw [← eval_bv8_w32_toNat]; first
                    | exact Nat.le_of_not_lt (by assumption) | assumption)
                have hgLt64 : (ndTop.raw jF).toNat - 3 < 64 := by rw [← hAstEq]; assumption
                let gF : Fin 64 := ⟨(ndTop.raw jF).toNat - 3, hgLt64⟩
                have hgIdx : gF.val = astB.toNat - 3 := by dsimp only [gF, jF]; rw [hAstEq]
                have hAstG : ndTop.raw ⟨jBV.toNat, hjLt⟩ = BitVec.ofNat 8 (3 + gF.val) := by
                  apply BitVec.eq_of_toNat_eq; dsimp only [gF, jF] at hsGe3 ⊢
                  rw [BitVec.toNat_ofNat, Nat.add_sub_cancel' hsGe3,
                    Nat.mod_eq_of_lt (ndTop.raw ⟨jBV.toNat, hjLt⟩).isLt]
                have hNe2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by
                  rw [hAstG]; exact (bv8_3_add_ne gF).2.2
                have hNe0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 0#8 := by
                  rw [hAstG]; exact (bv8_3_add_ne gF).1
                have hmmNe : ndTop.mm ≠ 0#64 := by
                  rcases hwfTop.1 jF with h0 | h1 | h2 | ⟨g', _, hbt⟩
                  · exact absurd h0 hNe0
                  · exact absurd h1 hNotF0
                  · exact absurd h2 hNe2
                  · intro hz; rw [hz] at hbt; simp at hbt
                have hgBV : (BitVec.setWidth 64 (BitVec.setWidth 32 astB - 3#32)).toNat =
                    gF.val := by rw [hgIdx]; exact eval_bv8_sub3_toNat (hAstEq ▸ hsGe3)
                exact eval_col_ast_mp_wp hAddLo hAddHi hSubHi hRo hpM hlam0L hjLt hCompDEq hgBV
                  hAstG hNotF0 hmmNe hclgSL hmmaxSL hmcntSL htbSL hcjEq hScanS hcjF hgjF hgjGe
                  hmA hErrA (fun ch' mN h => hJb (ch', ()) mN h)
            · tactic =>
                exact hErrA 5#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL
                  (by unfold evalAstCore; fperm!)
          · -- `ast == 0` (`UNDEC`)
            fcall hAddLo; rename_i lmLo hLmLo
            fcall hSubHi; rename_i dh hDh
            fsteps_nogrp
            · ftactic =>
                have hdhF : f64IsFinite dh = true :=
                  (f64IsFinite_iff_expMask dh).mpr (by assumption)
                obtain ⟨_, hlmF, hdhGe0⟩ := hDh hdhF
                obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
                rw [getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl] at hlmLe
                rw [hcjEq] at hdhGe0
                have hdhGe : f64ValRat (cjWs.getD jBV.toNat 0#64) -
                    f64ValRat (lam0Ws.getD jBV.toNat 0#64) - f64ValRat muB ≤ f64ValRat dh := by
                  grind
                have hAst0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 0#8 := by
                  have hne2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 2#8 := by
                    rw [← hAstEq]; exact eval_bv8_ne_of_w32 (b := 2#8) (by assumption)
                  have hlt3 : (ndTop.raw ⟨jBV.toNat, hjLt⟩).toNat < 3 := by
                    rw [← hAstEq]
                    first
                    | assumption
                    | exact Nat.lt_of_not_ge (by assumption)
                    | (rw [← eval_bv8_w32_toNat]; first
                      | assumption | exact Nat.lt_of_not_ge (by assumption))
                  exact eval_bv8_eq0_of_lt3 hlt3 hNotF0 hne2
                exact eval_col_ast_undec_wp hAddHi hRo hcompL hjLt hCompDEq hAst0 hValid
                  hclgSL hmmaxSL hmcntSL htbSL (hcjEq ▸ hcjF) hdhF hdhGe hScanS hmA
                  (fun ch' mN h => hJb (ch', ()) mN h)
            · tactic =>
                exact hErrA 5#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL
                  (by unfold evalAstCore; fperm!)

private theorem eval_col_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lam0Ptr compPtr stPtr topPtr muB : BitVec 64} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {P : UnifiedProb} {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {clg3 mmax4 mcnt4 : List (BitVec 64)}
    {Rstatic R : Mem 64 → Prop} {m4 : Mem 64}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwfTop : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (htopL : topInit.length = bwenAlign8 P.p)
    (hclg3L : clg3.length = l0c1TileB * P.p) (hmmax4L : mmax4.length = l0c1TileB * 64)
    (hmcnt4L : mcnt4.length = l0c1TileB * 64)
    (hcl3Ok : l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg3.getD c 0#64 = 0#64)
    (hcl3Keep : ∀ k, P.p ≤ k → clg3.getD k 0#64 = sb0.tileClGWs.getD k 0#64)
    (hmp4Ok : (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
      (st0.sp.toNat - 1)).mm ≠ 0#64 → ∀ g : Fin 64, (mcnt4.getD g.val 0#64).toNat = 0)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (hm4 : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
      clg3 mmax4 mcnt4 sb0.tmpBetaWs Rstatic R m4)
    (hErrWork : EvalErrWork P stPtr topPtr st0 sb0 topInit Rstatic R Q)
    (hOkWork : EvalOkWork P lam0Ws compWs stPtr topPtr muB st0 sb0 topInit Rstatic R Q) :
    wp Γ Q X (evalColLoopSub lam0Ptr compPtr muB stPtr ps.p st0.cardK topPtr
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      compDB) m4 := by
  unfold evalColLoopSub
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos hSubHiPos
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hCjL : sb0.cjWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTbL : sb0.tmpBetaWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hm4Col := eval_col_pack hm4
  clear hm4
  refine wp_loop_inv (ts := [i64, f64, f64, i64])
    (fun (k1, fixLam0, conjHi, jBV, ()) mS =>
      ∃ clgS mmaxS mcntS tmpBetaS : List (BitVec 64),
        evalColMem stPtr topPtr st0.cert.err_code st0 sb0 topInit clgS mmaxS mcntS tmpBetaS
          Rstatic R mS ∧
        clgS.length = l0c1TileB * P.p ∧ mmaxS.length = l0c1TileB * 64 ∧
        mcntS.length = l0c1TileB * 64 ∧ tmpBetaS.length = P.p ∧ jBV.toNat ≤ P.p ∧
        (∀ k, P.p ≤ k → clgS.getD k 0#64 = sb0.tileClGWs.getD k 0#64) ∧
        EvalScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop (f64ValRat muB)
          jBV.toNat k1 fixLam0 conjHi clgS mmaxS mcntS sb0.cjWs tmpBetaS)
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun Jl hJl => by
      sym => fsteps; tactic =>
        refine ⟨clg3, mmax4, mcnt4, sb0.tmpBetaWs, hm4Col, hclg3L, hmmax4L, hmcnt4L, hTbL,
          Nat.zero_le _, hcl3Keep, ?_⟩
        rw [h0BV]
        exact evalScanInv_init
          (fun hcd c hc => by rw [hcl3Ok hcd c hc]; exact ⟨f64IsFinite_zero, f64ValRat_zero⟩)
          hmp4Ok)
    (fun Jl (k1, fixLam0, conjHi, jBV, ()) mS
      ⟨clgS, mmaxS, mcntS, tmpBetaS, hmS, hclgSL, hmmaxSL, hmcntSL, htbSL, hjLe, hClgKeep,
        hScanS⟩ ihl => ?_)
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
    rw [hjEq] at hScanS
    sym =>
      fstep; fstep; ftactic =>
        fsplit_wp (eval_fin_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hpM hsbWf hKLe hM1
          hmuF hmuNN hCompDEq hValid hclgSL hmmaxSL hmcntSL htbSL hClgKeep hScanS
          (eval_col_unpack hmS) hErrWork hOkWork)
  · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_16k (Nat.le_trans (Nat.le_of_lt hjLt) hpM)
    have hjTop : jBV.toNat < topInit.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
    have hAstEq : topInit[jBV.toNat]'hjTop = ndTop.raw ⟨jBV.toNat, hjLt⟩ := by
      rw [getElem_eq_getD topInit 0#8 hjTop rfl]; exact hTopEq ⟨jBV.toNat, hjLt⟩
    unfold evalColMem at hmS
    sym =>
      fsteps_nogrp; fstep; ftactic =>
        have hJStep : (∀ (k1' fl' ch' : BitVec 64) (clgN mmaxN mcntN tmpBN : List (BitVec 64))
            (mN : Mem 64),
            evalColMem stPtr topPtr st0.cert.err_code st0 sb0 topInit clgN mmaxN mcntN tmpBN
              Rstatic R mN →
            clgN.length = l0c1TileB * P.p → mmaxN.length = l0c1TileB * 64 →
            mcntN.length = l0c1TileB * 64 → tmpBN.length = P.p →
            (∀ k, P.p ≤ k → clgN.getD k 0#64 = clgS.getD k 0#64) →
            EvalScanInv P lam0 st0.flags st0.nComps.toNat compId ndTop (f64ValRat muB)
              (jBV.toNat + 1) k1' fl' ch' clgN mmaxN mcntN sb0.cjWs tmpBN →
            J (k1', fl', ch', ()) mN) ∧ True := ⟨by
          intro k1' fl' ch' clgN mmaxN mcntN tmpBN mN hmN h1 h2 h3 h4 hck hScN
          apply hJ (k1', fl', ch', ()) mN
          sym =>
            fsteps_nogrp
            · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
            · tactic =>
                refine ⟨clgN, mmaxN, mcntN, tmpBN, hmN, h1, h2, h3, h4,
                  hj1 ▸ hjLt, fun k hk => (hck k hk).trans (hClgKeep k hk),
                  by rw [hj1]; exact hScN⟩, trivial⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- `ast != 1` && `is_finite(cj)`
            ftactic =>
              have hNotF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ ≠ 1#8 := by
                rw [← hAstEq]; exact eval_bv8_ne_of_w32 (b := 1#8) (by assumption)
              have hjCj : jBV.toNat < sb0.cjWs.length := hCjL.symm ▸ hjLt
              have hcjEq : sb0.cjWs[jBV.toNat]'hjCj = sb0.cjWs.getD jBV.toNat 0#64 :=
                getElem_eq_getD sb0.cjWs 0#64 hjCj rfl
              have hcjF : f64IsFinite (sb0.cjWs[jBV.toNat]'hjCj) = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              let Rast : Mem 64 → Prop :=
                Shield (cell64 (stPtr + 168#64) st0.pCjBuf ⋆ array (t := i8) topPtr topInit ⋆
                  array64 st0.pCjBuf sb0.cjWs ⋆ evalColSh stPtr st0 sb0 Rstatic)
              have hmA : (evalAstCore stPtr st0.cert.err_code st0 clgS mmaxS mcntS tmpBetaS Rast ⋆
                  R) mS := by dsimp only [Rast]; unfold evalAstCore Shield; fperm hmS
              have hErrA : EvalErrAst P stPtr st0 Rast R Q := by
                intro errC clg mmax mcnt tmpB m' h1 h2 h3 h4 hm'
                dsimp only [Rast] at hm'; unfold evalAstCore Shield at hm'
                exact hErrWork errC clg mmax mcnt tmpB m' h1 h2 h3 h4
                  (eval_col_unpack (by unfold evalColMem; fperm hm'))
              have hJStepA : EvalJStepAst P lam0Ws compWs sb0.cjWs clgS stPtr muB jBV st0 ndTop
                  Rast R J :=
                ⟨fun k1' fl' ch' clgN mmaxN mcntN tmpBN mN hmN h1 h2 h3 h4 hck hSc => by
                  dsimp only [Rast] at hmN; unfold evalAstCore Shield at hmN
                  exact hJStep.1 k1' fl' ch' clgN mmaxN mcntN tmpBN mN
                    (by unfold evalColMem; fperm hmN) h1 h2 h3 h4 hck hSc, trivial⟩
              exact eval_col_ast_wp hAddLo hAddHi hSubHi hRo hpM hlam0L hcompL hjLt hCompDEq
                hAstEq hNotF0 hValid hwfTop hclgSL hmmaxSL hmcntSL htbSL hcjEq hcjF hScanS
                hmA hErrA hJStepA
          · -- `ast != 1` && `!is_finite(cj)`: error 4 (`L0C1_ERR_DUAL_INFEAS`)!
            tactic =>
              exact hErrWork 4#64 clgS mmaxS mcntS tmpBetaS _ hclgSL hmmaxSL hmcntSL htbSL
                (eval_col_unpack (by unfold evalColMem; fperm!))
          · -- `ast == 1` (`FIXED0`): skip!
            tactic =>
              have hF0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 1#8 := by
                rw [← hAstEq]; exact eval_bv8_eq_of_w32 (b := 1#8) (by assumption)
              exact hJStep.1 k1 fixLam0 conjHi clgS mmaxS mcntS tmpBetaS mS
                (by unfold evalColMem; exact hmS)
                hclgSL hmmaxSL hmcntSL htbSL (fun _ _ => rfl)
                (evalScanInv_skip_fixed0 hjLt hF0 hScanS)

/-! ## 5. Entry Point & `l0c1_eval_cj_top_wp` (`<= std3`) -/

public section

theorem l0c1_eval_cj_top_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, l0c1EvalCjTopSpec xs m Q X →
      Func.wp Γ l0c1_eval_cj_top_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, muB, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL, hsbWf, hStrEq,
     hKLe, hM1, _hMM, _hplenEq, hsp1, hspLe, hmdLe, hmuF, hmuNN, _hfitF, _hpHiF,
     ⟨hValid, _hlam0Fin, hwfTop⟩, hQ⟩
  unfold Func.wp l0c1_eval_cj_top_body
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p :=
    hsbWf.2.2.2.2.2.1
  have hSmmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hClgL : sb0.tileClGWs.length = l0c1TileB * P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
  have hMmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcntL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTbL : sb0.tmpBetaWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv64_sub1_toNat hsp1
  have hspLtMd : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 (d_true rfl)) hspLe
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hmdLe (Nat.add_le_add_right hpM 2))
      (n_align8_le_16392 hpM)) (d_true rfl)
  have hTopSp := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL (hspm1.symm ▸ hspLtMd) hStrEq hProdStack
  let topPtr : BitVec 64 := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topInit : List (BitVec 8) :=
    (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := eval_i8_row_len hSaL hspLtMd
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit, ndTop, decodeL0C1Node]; rw [hStrEq]
    exact eval_i8_row_getD (Nat.lt_of_lt_of_le k.isLt (n_le_align8 P.p))
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hTopEqSep : (array (t := i8) topPtr topInit ⋆ RsaRest) =
      array (t := i8) st0.pStackAssign sb0.stackAssignBs := by
    rw [hTopSp, hspm1]; dsimp only [topPtr, topInit, RsaRest]; unfold Shield; rfl
  let RprobBufs : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbEntry : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmEntry : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobBufs ⋆
      evalStCells stPtr st0 st0.cert.D_lo st0.cert.err_code ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbEntry ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_eval] at hm
    dsimp only [RprobBufs, RsbEntry]; unfold evalStCells Shield; fperm hm
  let Rstatic := evalStaticSh probPtr stPtr ps pb st0 sb0 RsaRest
  have hPackBack : ∀ (dLoBit errC : BitVec 64) (tf clg mmax mcnt tmpB : List (BitVec 64))
      (m' : Mem 64),
      evalWorkMem stPtr topPtr st0 sb0 topInit dLoBit errC tf clg mmax mcnt tmpB Rstatic R m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with D_lo := dLoBit, err_code := errC } }
          { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax,
                     tileMpCntWs := mcnt, tmpBetaWs := tmpB } ⋆ R) m' := by
    intro dLoBit errC tf clg mmax mcnt tmpB m' hm'
    unfold evalWorkMem at hm'; dsimp only [Rstatic] at hm'
    unfold evalStaticSh Shield at hm'
    have hSaRej : (array (t := i8) topPtr topInit ⋆ RsaRest) =
        array (t := i8) st0.pStackAssign sb0.stackAssignBs := hTopEqSep
    unfold L0C1StateMem; rw [← l0c1StMem_join_eval stPtr st0 dLoBit errC, ← hSaRej]
    unfold evalStCells; fperm hm'
  have hMkWf : ∀ (tf clg mmax mcnt tmpB : List (BitVec 64)),
      tf.length = 128 → clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 →
      mcnt.length = l0c1TileB * 64 → tmpB.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax,
                   tileMpCntWs := mcnt, tmpBetaWs := tmpB } :=
    fun _ _ _ _ _ h1 h2 h3 h4 h5 =>
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
       hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.1, h1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, h2, h3, h4,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h5⟩
  have hErrWork : EvalErrWork P stPtr topPtr st0 sb0 topInit Rstatic R Q :=
    fun errC clg mmax mcnt tmpB m' h2 h3 h4 h5 hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := errC } }
      { sb0 with tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, tmpBetaWs := tmpB }
      m' hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf _ _ _ _ _ hsbWf.2.2.2.2.2.2.2.2.2.1 h2 h3 h4 h5)
      (hPackBack st0.cert.D_lo errC sb0.tileF64Ws clg mmax mcnt tmpB m' hm') (fun h => nomatch h)
  have hOkWork : EvalOkWork P lam0Ws compWs stPtr topPtr muB st0 sb0 topInit Rstatic R Q :=
    fun dLoBit tf clg mmax mcnt tmpB m' h1 h2 h3 h4 h5 hm' hck hpost =>
    hQ true { st0 with cert := { st0.cert with D_lo := dLoBit } }
      { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax,
                 tileMpCntWs := mcnt, tmpBetaWs := tmpB }
      m' hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf tf clg mmax mcnt tmpB h1 h2 h3 h4 h5)
      (hPackBack dLoBit st0.cert.err_code tf clg mmax mcnt tmpB m' hm') (fun _ => ⟨hck, hpost⟩)
  have hmWork0 : evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code
      sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.tmpBetaWs Rstatic R mem := by
    unfold L0C1StateMem at hm; rw [l0c1StMem_split_eval, ← hTopEqSep] at hm
    unfold evalWorkMem; dsimp only [Rstatic]; unfold evalStaticSh Shield; fperm hm
  clear hm
  sym => fsteps_nogrp; ftactic =>
    clear hmEntry
    have hspSmm : st0.sp.toNat - 1 < sb0.stackMmWs.length := hSmmL.symm ▸ hspLtMd
    have hMmEq : sb0.stackMmWs[st0.sp.toNat - 1]'hspSmm = ndTop.mm :=
      getElem_eq_getD sb0.stackMmWs 0#64 hspSmm rfl
    have hCompDEq : (st0.flags &&& 2#64 != 0#64) = l0c1HasCompDist st0.flags := rfl
    -- Init loop 1: `if (comp_d) { while (c < n_comps) tile_cl_g[c] = 0.0; }`
    refine eval_join_group (ts := [])
      (fun () m3 =>
        ∃ clg3 : List (BitVec 64),
          evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
            clg3 sb0.tileMpMaxWs sb0.tileMpCntWs sb0.tmpBetaWs Rstatic R m3 ∧
          clg3.length = l0c1TileB * P.p ∧
          (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg3.getD c 0#64 = 0#64) ∧
          (∀ k, P.p ≤ k → clg3.getD k 0#64 = sb0.tileClGWs.getD k 0#64))
      (fun Jc hJc => by
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcdT : l0c1HasCompDist st0.flags = true := by
                have hne : st0.flags &&& 2#64 ≠ 0#64 := by assumption
                simp [l0c1HasCompDist, l0c1FlagCompDist, hne]
              have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
              have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
              have hm0Clg := eval_fin_clg_pack hmWork0
              clear hmWork0
              refine wp_loop_inv (ts := [i64])
                (fun (cBV, ()) mC =>
                  ∃ clgC : List (BitVec 64),
                    (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
                      array64 st0.pTileClG clgC ⋆
                      evalFinClgSh stPtr topPtr st0 sb0 topInit sb0.tileMpMaxWs sb0.tileMpCntWs
                        sb0.tmpBetaWs Rstatic R) mC ∧
                    clgC.length = l0c1TileB * P.p ∧ cBV.toNat ≤ st0.nComps.toNat ∧
                    (∀ c < cBV.toNat, clgC.getD c 0#64 = 0#64) ∧
                    (∀ k, P.p ≤ k → clgC.getD k 0#64 = sb0.tileClGWs.getD k 0#64))
                (fun (cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
                (fun Jcl hJcl => by sym => fsteps; tactic =>
                  exact ⟨sb0.tileClGWs, hm0Clg, hClgL, Nat.zero_le _,
                    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
                (fun Jcl (cBV, ()) mC ⟨clgC, hmC, hclgCL, hcLe, hclSo, hclKeep⟩ ihcl => ?_)
              by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
              · sym => fsteps; tactic =>
                  exact ⟨clgC, eval_fin_clg_unpack hmC, hclgCL,
                    fun _ c hc => hclSo c (Nat.le_antisymm hcLe hcDone ▸ hc), hclKeep⟩
              · have hcLt : cBV.toNat < st0.nComps.toNat := Nat.lt_of_not_ge hcDone
                have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLe
                have hcLen : cBV.toNat < clgC.length := hclgCL.symm ▸ n_lt_16mul hcLtP
                have hc1 := bv64_add1_16k (Nat.le_trans (Nat.le_of_lt hcLtP) hpM)
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hc1]; exact n_sub_succ_lt hcLt
                  · tactic =>
                      refine ⟨clgC.set cBV.toNat 0#64, by fperm!, by simp [hclgCL],
                        hc1 ▸ hcLt, fun c hc => ?_, fun k hk => ?_⟩
                      · rw [hc1] at hc; rw [list_set_getD_eq _ _ _ _ _ hcLen]
                        by_cases hcc : c = cBV.toNat
                        · simp [hcc]
                        · simp [hcc]; exact hclSo c (n_lt_succ_ne hc hcc)
                      · rw [list_set_getD_eq _ _ _ _ _ hcLen]
                        simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le hcLtP hk)]; exact hclKeep k hk
          · tactic =>
              have hcdF : l0c1HasCompDist st0.flags = false := by
                have hz : st0.flags &&& 2#64 = 0#64 := by assumption
                simp [l0c1HasCompDist, l0c1FlagCompDist, hz]
              exact ⟨sb0.tileClGWs, hmWork0, hClgL, (fun h => by rw [hcdF] at h; cases h),
                fun _ _ => rfl⟩)
      (fun _ () m3 ⟨clg3, hm3, hclg3L, hcl3Ok, hcl3Keep⟩ => ?_)
    -- Init loop 2: `if (mm != 0) { while (g < 64) { tile_mp_max[g] = -inf; tile_mp_cnt[g] = 0; } }`
    sym => fsteps_nogrp; ftactic =>
      refine eval_join_group (ts := [])
        (fun () m4 =>
          ∃ mmax4 mcnt4 : List (BitVec 64),
            evalWorkMem stPtr topPtr st0 sb0 topInit st0.cert.D_lo st0.cert.err_code sb0.tileF64Ws
              clg3 mmax4 mcnt4 sb0.tmpBetaWs Rstatic R m4 ∧
            mmax4.length = l0c1TileB * 64 ∧ mcnt4.length = l0c1TileB * 64 ∧
            (ndTop.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt4.getD g.val 0#64).toNat = 0))
        (fun Jm hJm => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm3Mp := eval_fin_mp_pack hm3
                clear hm3
                refine wp_loop_inv (ts := [i64])
                  (fun (gBV, ()) mG =>
                    ∃ mmaxG mcntG : List (BitVec 64),
                      (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                        cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                        array64 st0.pTileMpMax mmaxG ⋆ array64 st0.pTileMpCnt mcntG ⋆
                        evalFinMpSh stPtr topPtr st0 sb0 topInit clg3 sb0.tmpBetaWs Rstatic R) mG ∧
                      mmaxG.length = l0c1TileB * 64 ∧ mcntG.length = l0c1TileB * 64 ∧
                      gBV.toNat ≤ 64 ∧
                      ∀ g : Fin 64, g.val < gBV.toNat → (mcntG.getD g.val 0#64).toNat = 0)
                  (fun (gBV, ()) _ => 64 - gBV.toNat)
                  (fun Jg hJg => by sym => fsteps; tactic =>
                    exact ⟨sb0.tileMpMaxWs, sb0.tileMpCntWs, hm3Mp, hMmaxL, hMcntL, Nat.zero_le _,
                      fun _ h => absurd h (Nat.not_lt_zero _)⟩)
                  (fun Jg (gBV, ()) mG ⟨mmaxG, mcntG, hmG, hmmaxGL, hmcntGL, hgLe, hmpSo⟩ ihg => ?_)
                by_cases hgDone : 64 ≤ gBV.toNat
                · sym => fsteps; tactic =>
                    exact ⟨mmaxG, mcntG, eval_fin_mp_unpack hmG, hmmaxGL, hmcntGL,
                      fun _ g => hmpSo g (Nat.lt_of_lt_of_le g.isLt hgDone)⟩
                · have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hgDone
                  have hgLen1 : gBV.toNat < mmaxG.length := hmmaxGL.symm ▸ n_lt_16mul hgLt
                  have hgLen2 : gBV.toNat < mcntG.length := hmcntGL.symm ▸ n_lt_16mul hgLt
                  have hg1 := bv64_add1_toNat gBV
                    (Nat.lt_trans (Nat.succ_lt_succ hgLt) (d_true rfl : 64 + 1 < 2 ^ 64))
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hg1]; exact n_sub_succ_lt hgLt
                    · tactic =>
                        refine ⟨mmaxG.set gBV.toNat ivNInfBits, mcntG.set gBV.toNat 0#64,
                          by subst_vars; dsimp only [ivNInfBits]; fperm!,
                          by simp [hmmaxGL], by simp [hmcntGL], hg1 ▸ hgLt, fun g hg => ?_⟩
                        rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ hgLen2]
                        by_cases hgg : g.val = gBV.toNat
                        · simp [hgg]
                        · simp [hgg]; exact hmpSo g (n_lt_succ_ne hg hgg)
            · tactic =>
                have hmm0 : ndTop.mm = 0#64 := by rw [← hMmEq]; assumption
                exact ⟨sb0.tileMpMaxWs, sb0.tileMpCntWs, hm3, hMmaxL, hMcntL,
                  fun h => absurd hmm0 h⟩)
        (fun _ () m4 ⟨mmax4, mcnt4, hm4, hmmax4L, hmcnt4L, hmp4Ok⟩ => ?_)
      sym =>
        fsteps_nogrp; ftactic =>
          rw [hMmEq]
          fsplit_wp (eval_col_loop_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hRo hPp hpM hlam0L
            hcompL hsbWf hKLe hM1 hmuF hmuNN hCompDEq hValid hwfTop htopL hclg3L hmmax4L
            hmcnt4L hcl3Ok hcl3Keep hmp4Ok hTopEq hm4 hErrWork hOkWork)

end

#assert_std3 l0c1_eval_cj_top_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.EvalCjTop
