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
public import LeanQbe.T.Examples.Flint.Proofs.ArbTrans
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
# FrameCalc WP Proofs for `arb_sin_cos` & `arb_atanh` (`2` Fns) (`Proofs/ArbTransTrig.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_sin_cos` (nullable, aliasing-safe simultaneous sine/cosine) and `arb_atanh` (with
finite-output domain soundness `vres.isFinite = true → ∀ r ∈ vx, -1 < r ∧ r < 1`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.Arb LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Helpers for `arb_sin_cos` & `arb_atanh` -/

private abbrev toArbSlotTr := @arbTrans_arbAt_to_slot_sep
private abbrev toMagSlotTr := @arbTrans_magAt_to_slot_sep
private abbrev toArfSlotTr := @arbTrans_arfAt_to_slot_sep
private abbrev monoArbTr := @arbTrans_arbAt_mono_sep
private abbrev monoRestTr := @arbTrans_arbUnaryRest_mono_sep
private abbrev restDisjTr := @arbTrans_arbUnaryRest_disj_sep
private abbrev restEqTr := @arbTrans_arbUnaryRest_eq_sep
private abbrev binDisjTr := @arbTrans_arbBinRest_disj_sep
private abbrev binLeftTr := @arbTrans_arbBinRest_self_left_sep
private abbrev monoArfTr := @arbTrans_monoArf
private abbrev monoScRestTr := @arbTrans_monoScRest
private abbrev monoOptArbTr := @arbTrans_monoOptArb
private abbrev arbSlot_ne_arbAt_tr := @arbTrans_arbSlot_ne_arbAt
private abbrev arbAt_ne_arbAt_tr := @arbTrans_arbAt_ne_arbAt
private abbrev arbVal_eq_indet_of_all := @arbTrans_arbVal_eq_indet_of_all
private abbrev rat_zero_sub_one_tr := @arbTrans_rat_zero_sub_one
private abbrev rat_inv_one_tr := @arbTrans_rat_inv_one
private abbrev sc_tail_sub := @arbTrans_sc_tail_sub
private abbrev optArbSlot_ne_zero := @arbTrans_optArbSlot_ne_zero
private abbrev arbAt_to_optArbAt := @arbTrans_arbAt_to_optArbAt
private abbrev arbSlot_to_optArbSlot := @arbTrans_arbSlot_to_optArbSlot
private abbrev optArbSlot_eq_zero_to_at := @arbTrans_optArbSlot_eq_zero_to_at
private abbrev optArbAt_to_optArbSlot := @arbTrans_optArbAt_to_optArbSlot
private abbrev sinPartialSum_one := @arbTrans_sinPartialSum_one
private abbrev cosPartialSum_one := @arbTrans_cosPartialSum_one
private abbrev sinPartialSum_succ := @arbTrans_sinPartialSum_succ
private abbrev cosPartialSum_succ := @arbTrans_cosPartialSum_succ
private abbrev sin_term_step := @arbTrans_sin_term_step
private abbrev cos_term_step := @arbTrans_cos_term_step
private abbrev sin_denom_toInt := @arbTrans_sin_denom_toInt
private abbrev cos_denom_toInt := @arbTrans_cos_denom_toInt
private abbrev sc_taylor_tail_sound := @arbTrans_sc_taylor_tail_sound
private abbrev rat_div_fact_abs := @arbTrans_rat_div_fact_abs
private abbrev sc_widen_lipschitz := @arbTrans_sc_widen_lipschitz
private abbrev sc_quadrant_sound := @arbTrans_sc_quadrant_sound

private theorem if_false_eq_true_tr {α : Sort _} (a b : α) :
    (if false = true then a else b) = b := rfl
local macro "step_ptr_off" : tactic => `(tactic| (
  try dsimp only [op1, op2]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]
  rw [wp_let_mul_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]
  rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]))
local macro "step_neg_sext" : tactic => `(tactic| (
  try dsimp only [op1]
  rw [wp_let_neg_eq]; dsimp only [Ty.hasFloat, Arg.val, lift1]; try rw [if_false_eq_true_tr]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]))
local macro "step_sext" : tactic => `(tactic| (
  try dsimp only [op1]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩; dsimp only [Arg.val, lift1, ite_false]))
local macro "step_add" : tactic => `(tactic| (
  try dsimp only [op2]
  rw [wp_let_add_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]))
local macro "step_sub" : tactic => `(tactic| (
  try dsimp only [op2]
  rw [wp_let_sub_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]))
local macro "step_mul" : tactic => `(tactic| (
  try dsimp only [op2]
  rw [wp_let_mul_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]))
local macro "step_load" : tactic => `(tactic| (
  rw [wp_load]; dsimp only [Ty.hasFloat, ite_false, Arg.val]))
private def ArbValRelTr (v : ArbVal) (mv : ArfVal) (rv : Option Rat) : Prop :=
  match v with
  | .ball b => mv = .finite b.mid ∧ rv = some b.rad
  | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none
private theorem scUnpackArb_to_slot {st : PoolState} {p : BitVec 64} {mv : ArfVal}
    {rv : Option Rat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ P) m) : (ArbSlot p ⋆ P) m := by
  have h := toArfSlotTr (by framecalc using hm : (ArfAt st p mv ⋆ _) m)
  have h := toMagSlotTr (by framecalc using h : (MagAt (p + 24#64) rv ⋆ _) m)
  exact arb_slot_pack (by framecalc using h : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ _) m)
private theorem scCtx_pack {ctx poolPtr scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} (m : Mem 64)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 528#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 528)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 528#64) (scrCap - 528) ⋆ P) m) :
    (ArbCtxPtrs ctx poolPtr st (scrPtr + 528#64) (scrCap - 528) ⋆ P) m :=
  arbCtxPtrs_pack hcap2 hpos2 hfit2 hm
private theorem ne01_tr : (0#64 : BitVec 64) ≠ 1#64 := by decide
local macro "drop_arb" h:ident m:ident p:term:max : tactic => `(tactic|
  have $h := toArbSlotTr (by framecalc using $h : (ArbAt _ $p _ ⋆ _) $m))
local macro "drop_mag" h:ident m:ident p:term:max : tactic => `(tactic|
  have $h := toMagSlotTr (by framecalc using $h : (MagAt $p _ ⋆ _) $m))
local macro "mono_arb" h:ident he:term:max m:ident p:term:max : tactic => `(tactic|
  have $h := monoArbTr $he (by framecalc using $h : (ArbAt _ $p _ ⋆ _) $m))
local macro "mono_sc" h:ident he:term:max m:ident : tactic => `(tactic|
  have $h := monoScRestTr $he (by framecalc using $h : (ArbSinCosRest _ _ _ _ _ ⋆ _) $m))
local macro "rest_disj" h:ident hne:term:max m:ident : tactic => `(tactic|
  have $h := restDisjTr $hne (by framecalc using $h : (ArbUnaryRest _ _ _ _ ⋆ _) $m))
local macro "rest_eq" h:ident m:ident : tactic => `(tactic|
  have $h := restEqTr (by framecalc using $h : (ArbUnaryRest _ _ _ _ ⋆ _) $m))
local macro "bin_left" h:ident hne:term:max m:ident : tactic => `(tactic|
  have $h := binLeftTr $hne (by framecalc using $h : (ArbBinRest _ _ _ _ _ _ ⋆ _) $m))
local macro "bin_disj" h:ident h1:term:max h2:term:max h3:term:max m:ident : tactic => `(tactic|
  have $h := binDisjTr $h1 $h2 $h3 (by framecalc using $h : (ArbBinRest _ _ _ _ _ _ ⋆ _) $m))
local macro "unpack_arb" h:ident m:ident p:term:max : tactic => `(tactic|
  have $h := scUnpackArb_to_slot
    (by framecalc using $h : (ArfAt _ $p _ ⋆ MagAt ($p + 24#64) _ ⋆ _) $m))
local macro "ne_slot" h:ident hm:ident m:ident p:term:max q:term:max : tactic => `(tactic|
  have $h : $p ≠ $q := arbSlot_ne_arbAt_tr
    (by framecalc using $hm : (ArbSlot $p ⋆ ArbAt _ $q _ ⋆ _) $m))
local macro "ne_at" h:ident hm:ident m:ident p:term:max q:term:max : tactic => `(tactic|
  have $h : $p ≠ $q := arbAt_ne_arbAt_tr
    (by framecalc using $hm : (ArbAt _ $p _ ⋆ ArbAt _ $q _ ⋆ _) $m))
local macro "pre_disj" h:ident hne:term:max hm:ident m:ident p:term:max q:term:max : tactic =>
  `(tactic| have $h := arbUnaryPre_of_disj $hne
    (by framecalc using $hm : (ArbSlot $p ⋆ ArbAt _ $q _ ⋆ _) $m))
private theorem arbSinCosPre_to_fresh_arf_mid {st : PoolState} {w sPtr cPtr xPtr : BitVec 64}
    {bx : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot w ⋆ ArbSinCosPre st sPtr cPtr xPtr (.ball bx) ⋆ R) m) :
    ∃ Extra : Mem 64 → Prop,
      (ArfUnaryPre st w xPtr (.finite bx.mid) ⋆ MagSlot (w + 24#64) ⋆ Extra ⋆ R) m ∧
      (∀ m' P, (ArfUnaryRest st w xPtr (.finite bx.mid) ⋆ Extra ⋆ P) m' →
        (OptArbSlot sPtr ⋆ OptArbSlot cPtr ⋆
          ArbSinCosRest st sPtr cPtr xPtr (.ball bx) ⋆ P) m') := by
  have hmws := arb_slot_unpack (by framecalc using hm : (ArbSlot w ⋆ _) m)
  unfold ArbSinCosPre OptArbSlot at hmws
  unfold ArfUnaryPre ArfUnaryRest ArbSinCosRest OptArbSlot
  have hneOfAt : ∀ P', (ArfSlot w ⋆ ArfAt st xPtr (.finite bx.mid) ⋆ P') m → w ≠ xPtr := by
    intro P' h heq; subst heq
    obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using h : (ArfSlot w ⋆ _) m)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st w _ ⋆ _) m)
    exact arbTrans_sep_cell64_disjoint (by framecalc using hv : (cell64 w _ ⋆ cell64 w _ ⋆ _) m)
  have hKeep : ∀ {Q' : Mem 64 → Prop}
      (h0 : ((ArfSlot w ⋆ MagSlot (w + 24#64)) ⋆ (ArbAt st xPtr (.ball bx) ⋆ Q') ⋆ R) m),
      ∃ Extra : Mem 64 → Prop,
        ((if w = xPtr then ArfAt st w (.finite bx.mid)
          else ArfSlot w ⋆ ArfAt st xPtr (.finite bx.mid)) ⋆
          MagSlot (w + 24#64) ⋆ Extra ⋆ R) m ∧
        (∀ m' P, ((if w = xPtr then emp else ArfAt st xPtr (.finite bx.mid)) ⋆ Extra ⋆ P) m' →
          (Q' ⋆ ArbAt st xPtr (.ball bx) ⋆ P) m') := by
    intro Q' h0
    obtain ⟨_, _, ⟨rfl, rfl⟩, hmx⟩ :=
      arb_at_unpack (by framecalc using h0 : (ArbAt st xPtr (.ball bx) ⋆ _) m)
    have hwx : w ≠ xPtr := hneOfAt _ (by framecalc using hmx)
    simp only [hwx, ↓reduceIte]
    refine ⟨MagAt (xPtr + 24#64) (some bx.rad) ⋆ Q', by framecalc using hmx, fun m' P hm' => by
      have h3 := arb_at_pack (v := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm' :
        (ArfAt st xPtr (.finite bx.mid) ⋆ MagAt (xPtr + 24#64) (some bx.rad) ⋆ _) m')
      framecalc using h3⟩
  have hDrop : ∀ {q : BitVec 64}
      (h0 : ((ArfSlot w ⋆ MagSlot (w + 24#64)) ⋆
        (ArbAt st xPtr (.ball bx) ⋆ (if q = 0#64 then emp else ArbSlot q)) ⋆ R) m),
      ∃ Extra : Mem 64 → Prop,
        ((if w = xPtr then ArfAt st w (.finite bx.mid)
          else ArfSlot w ⋆ ArfAt st xPtr (.finite bx.mid)) ⋆
          MagSlot (w + 24#64) ⋆ Extra ⋆ R) m ∧
        (∀ m' P, ((if w = xPtr then emp else ArfAt st xPtr (.finite bx.mid)) ⋆ Extra ⋆ P) m' →
          (ArbSlot xPtr ⋆ (if q = 0#64 then emp else ArbSlot q) ⋆ emp ⋆ P) m') := by
    intro q h0
    obtain ⟨_, _, ⟨rfl, rfl⟩, hmx⟩ :=
      arb_at_unpack (by framecalc using h0 : (ArbAt st xPtr (.ball bx) ⋆ _) m)
    have hwx : w ≠ xPtr := hneOfAt _ (by framecalc using hmx)
    simp only [hwx, ↓reduceIte]
    refine ⟨MagAt (xPtr + 24#64) (some bx.rad) ⋆ (if q = 0#64 then emp else ArbSlot q),
      by framecalc using hmx, fun m' P hm' => by
        have h3 := scUnpackArb_to_slot (by
          framecalc using hm' : (ArfAt st xPtr _ ⋆ MagAt (xPtr + 24#64) _ ⋆ _) m')
        framecalc using h3⟩
  by_cases hs : sPtr = xPtr
  · subst hs; simp only [true_or, ↓reduceIte] at hmws ⊢
    by_cases h0 : sPtr = 0#64
    · subst h0; simp only [↓reduceIte] at hmws ⊢
      obtain ⟨Ex, h1, h2⟩ := hKeep (by framecalc using hmws)
      exact ⟨Ex, h1, fun m' P hm' => by have := h2 m' P hm'; framecalc using this⟩
    · simp only [h0, ↓reduceIte] at hmws ⊢; exact hDrop (by framecalc using hmws)
  · simp only [hs, ↓reduceIte] at hmws ⊢
    by_cases hc : cPtr = xPtr
    · subst hc; simp only [or_true, ↓reduceIte] at hmws ⊢
      by_cases h0 : cPtr = 0#64
      · subst h0; simp only [↓reduceIte] at hmws ⊢
        obtain ⟨Ex, h1, h2⟩ := hKeep (by framecalc using hmws)
        exact ⟨Ex, h1, fun m' P hm' => by have := h2 m' P hm'; framecalc using this⟩
      · simp only [h0, ↓reduceIte] at hmws ⊢
        obtain ⟨Ex, h1, h2⟩ := hDrop (by framecalc using hmws)
        exact ⟨Ex, h1, fun m' P hm' => by have := h2 m' P hm'; framecalc using this⟩
    · have hne : ¬ (xPtr = sPtr ∨ xPtr = cPtr) := fun h => h.elim (hs ·.symm) (hc ·.symm)
      simp only [hc, hne, ↓reduceIte] at hmws ⊢
      obtain ⟨Ex, h1, h2⟩ := hKeep (Q' := (if sPtr = 0#64 then emp else ArbSlot sPtr) ⋆
        (if cPtr = 0#64 then emp else ArbSlot cPtr)) (by framecalc using hmws)
      exact ⟨Ex, h1, fun m' P hm' => by have := h2 m' P hm'; framecalc using this⟩
private theorem wp_opt_indet_sc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec) (hwf : st.Wf)
    (hm : (OptArbSlot p ⋆ R) m) {k : Expr Val Cont rs}
    (hK : ∀ m', (OptArbAt st p .indet ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p) (Arg.imm 0#64)) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.call (as := [i64]) (bs := []) "arb_indeterminate" (Arg.var p, ()) fun _ =>
          .jump Js.1 ()) (.jump Js.1 ())) m := by
  refine wp_join0 (fun m' => (OptArbAt st p .indet ⋆ R) m') (fun _ m' hm' => by
    dsimp only [Blocks.get_here]; exact hK m' hm') ?_
  intro _ hJ; fbranch hpNz hp0
  · change p ≠ 0#64 at hpNz; unfold OptArbSlot at hm; simp only [hpNz, ↓reduceIte] at hm
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, R, hwf, hm, fun m' hm' => by
      dsimp only; wp_unfold
      exact hJ m' (by unfold OptArbAt; simp only [hpNz, ↓reduceIte]; exact hm')⟩
  · change p = 0#64 at hp0; unfold OptArbSlot at hm; simp only [hp0, ↓reduceIte] at hm
    wp_unfold; exact hJ m (by unfold OptArbAt; simp only [hp0, ↓reduceIte]; exact hm)
private theorem wp_opt_unit_ball_sc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagOne : Γ.Has "mag_one" magOneSpec) (hwf : st.Wf)
    (hm : (OptArbSlot p ⋆ R) m) {k : Expr Val Cont rs}
    (hK : ∀ m', (OptArbAt st p (.ball ⟨0, 1, by decide⟩) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p) (Arg.imm 0#64)) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var p, ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 24#64)) fun pr =>
          Expr.call (as := [i64]) (bs := []) "mag_one" (Arg.var pr.1, ()) fun _ =>
            .jump Js.1 ()) (.jump Js.1 ())) m := by
  refine wp_join0 (fun m' => (OptArbAt st p (.ball ⟨0, 1, by decide⟩) ⋆ R) m') (fun _ m' hm' => by
    dsimp only [Blocks.get_here]; exact hK m' hm') ?_
  intro _ hJ; fbranch hpNz hp0
  · change p ≠ 0#64 at hpNz; unfold OptArbSlot at hm; simp only [hpNz, ↓reduceIte] at hm
    have hmSp := arb_slot_unpack hm
    refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwf, by framecalc using hmSp, fun m1 hm1 => ?_⟩; dsimp only; wp_unfold
    refine wp_call_spec hMagOne ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hm1, fun m2 hm2 => by
      dsimp only; wp_unfold
      have hm2p := arb_at_pack (v := .ball ⟨0, 1, by decide⟩) ⟨rfl, rfl⟩
        (by framecalc using hm2 : (ArfAt st p (.finite 0) ⋆ MagAt (p + 24#64) (some 1) ⋆ _) m2)
      exact hJ m2 (by unfold OptArbAt; simp only [hpNz, ↓reduceIte]; exact hm2p)⟩
  · change p = 0#64 at hp0; unfold OptArbSlot at hm; simp only [hp0, ↓reduceIte] at hm
    wp_unfold; exact hJ m (by unfold OptArbAt; simp only [hp0, ↓reduceIte]; exact hm)
private theorem atanhSlots_to_region (am w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot am ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ P) m') : (region am 16 ⋆ region w 160 ⋆ P) m' := by
  have h1 := sep_mono (P' := region am 16) (fun _ => magSlot_to_region16)
    (by framecalc using hm' : (MagSlot am ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 4 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 4 ⋆ _) m')
  framecalc using h2
private def ScBase (w : BitVec 64) : Mem 64 → Prop :=
  ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64)
private theorem scSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ ArbSlot (w + 400#64) ⋆
      ArbSlot (w + 440#64) ⋆ P) m') : (region mw 48 ⋆ region w 480 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 3 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc, BitVec.reduceAdd]; framecalc using hm' :
      (arbTrans_magSlots mw 3 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 12 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd]; framecalc using h1 :
      (arbTrans_arbSlots w 12 ⋆ _) m')
  framecalc using h2
private theorem scSlots_to_region_base (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ ScBase w ⋆
      ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
      ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ ArbSlot (w + 400#64) ⋆
      ArbSlot (w + 440#64) ⋆ P) m') : (region mw 48 ⋆ region w 480 ⋆ P) m' := by
  unfold ScBase at hm'; exact scSlots_to_region mw w m' (by framecalc using hm')
local macro "to_reg" p:term:max w:term:max m:ident h:ident : tactic => `(tactic| (
  have hc := scSlots_to_region $p $w $m (by framecalc using $h); framecalc using hc))
local macro "to_reg_base" p:term:max w:term:max m:ident h:ident : tactic => `(tactic| (
  have hc := scSlots_to_region_base $p $w $m (by framecalc using $h); framecalc using hc))

/-! ## 1. `arb_atanh_wp` (`44`) -/

private abbrev AtanhLogPost (ctx poolPtr scrPtr w res x : BitVec 64) (st : PoolState)
    (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) (ok1 : BitVec 64) (mA : Mem 64) : Prop :=
  ∃ (st1 : PoolState) (vlog : ArbVal),
    st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
    (ok1 = 1#64 →
      (∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1 →
        vlog.contains (cLog ((1 + r) / (1 - r)))) ∧
      (vlog.isFinite = true → ∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1)) ∧
    ((if ok1 = 1#64 then ArbAt st1 (w + 120#64) vlog ⋆ MagSlot scrPtr ⋆
        ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64)
      else region scrPtr 16 ⋆ region w 160) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 176#64) (scrCap - 176) ⋆
      ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mA

private theorem atanh_log_chain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hAdd : Γ.Has "arb_add" arbAddFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec) (hLog : Γ.Has "arb_log" arbLogFullSpec)
    (hwf : st.Wf) (hwpLe26 : wp_.toNat ≤ 2 ^ 26)
    (hm4 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 176#64) (scrCap - 176) ⋆
      ArbAt st w (.ball (RatBall.point 1)) ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
      ArbSlot (w + 120#64) ⋆ MagSlot scrPtr ⋆ ArbUnaryPre st res x (.ball bx) ⋆ R) m4)
    {J1 : Cont [i64]} {e0 e1 e2 e3 : Expr Val Cont rs}
    (he0 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
      (Arg.var ctx, Arg.var (w + 40#64), Arg.var w, Arg.var x, Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J1 (Arg.imm 0#64, ())) e1) m' → wp Γ Q X e0 m')
    (he1 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
      (Arg.var ctx, Arg.var (w + 80#64), Arg.var w, Arg.var x, Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J1 (Arg.imm 0#64, ())) e2) m' → wp Γ Q X e1 m')
    (he2 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
      (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 40#64), Arg.var (w + 80#64),
        Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J1 (Arg.imm 0#64, ())) e3) m' → wp Γ Q X e2 m')
    (he3 : ∀ m', wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_log"
      (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 120#64), Arg.var wp_, ()) fun r =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump J1 (Arg.imm 0#64, ())) (.jump J1 (Arg.imm 1#64, ()))) m' →
      wp Γ Q X e3 m')
    (hJ1 : ∀ ok1 mA, AtanhLogPost ctx poolPtr scrPtr w res x st scrCap bx R ok1 mA →
      J1 (ok1, ()) mA) :
    wp Γ Q X e0 m4 := by
  have hUnPre : ∀ (st' : PoolState) (wDst : BitVec 64) (P : Mem 64 → Prop) (m' : Mem 64),
      (ArbSlot wDst ⋆ ArbAt st' w (.ball (RatBall.point 1)) ⋆
        ArbUnaryPre st' res x (.ball bx) ⋆ P) m' →
      ∃ Extra : PoolState → Mem 64 → Prop,
        (∀ s1 s2 m'', s1.Extends s2 → Extra s1 m'' → Extra s2 m'') ∧
        (ArbBinPre st' wDst w x (.ball (RatBall.point 1)) (.ball bx) ⋆ Extra st' ⋆ P) m' ∧
        (∀ s' m'' Q', (ArbBinRest s' wDst w x (.ball (RatBall.point 1)) (.ball bx) ⋆
            Extra s' ⋆ Q') m'' →
          (ArbAt s' w (.ball (RatBall.point 1)) ⋆ ArbUnaryPre s' res x (.ball bx) ⋆ Q') m'') := by
    intro st' wDst P m' h; unfold ArbUnaryPre at h ⊢; unfold ArbBinPre ArbBinRest
    by_cases hrxEq : res = x <;> (
      simp only [hrxEq, ↓reduceIte] at h ⊢
      ne_slot h1 h m' wDst w; ne_slot h2 h m' wDst x; ne_at h3 h m' w x
      simp only [h1, h2, h3, ↓reduceIte])
    · exact ⟨fun _ => emp, fun _ _ _ _ hp => hp, by dsimp only; framecalc using h,
        fun _ _ _ hp => by dsimp only at hp; framecalc using hp⟩
    · exact ⟨fun _ => ArbSlot res, fun _ _ _ _ hp => hp, by dsimp only; framecalc using h,
        fun _ _ _ hp => by dsimp only at hp; framecalc using hp⟩
  have hFailAt : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (MagSlot scrPtr ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
        ArbSlot (w + 120#64) ⋆ ArbCtxPtrs ctx poolPtr stF (scrPtr + 176#64) (scrCap - 176) ⋆
        ArbSlot res ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump J1 (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJ1 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := atanhSlots_to_region scrPtr w mF (by framecalc using hmF); framecalc using hc⟩
  refine he0 m4 ?_
  obtain ⟨Ex1, hEx1M, hmAdd, hBack1⟩ := hUnPre st (w + 40#64) _ m4 (by framecalc using hm4)
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 176#64, st, scrCap - 176, .ball (RatBall.point 1), .ball bx, _,
    hwf, by framecalc using hmAdd, fun ok1a st1a v1p m5 _ hwf1a hExt1a => ?_⟩
  constructor
  · intro h1 hadd _ hm5; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have hm5e := sep_mono (P' := Ex1 st1a) (fun _ h => hEx1M st st1a _ hExt1a h)
      (by framecalc using hm5 : (Ex1 st ⋆ _) m5)
    have hm5b := hBack1 st1a m5 _ (by framecalc using hm5e)
    obtain ⟨Ex2, hEx2M, hmSub, hBack2⟩ := hUnPre st1a (w + 80#64) _ m5 (by framecalc using hm5b)
    refine he1 m5 ?_; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 176#64, st1a, scrCap - 176, .ball (RatBall.point 1), .ball bx, _,
      hwf1a, by framecalc using hmSub, fun ok1b st1b v1m m6 _ hwf1b hExt1b => ?_⟩
    have hExt1ab := PoolState.Extends.trans hExt1a hExt1b
    constructor
    · intro h1 hsub _ hm6; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have hm6e := sep_mono (P' := Ex2 st1b) (fun _ h => hEx2M st1a st1b _ hExt1b h)
        (by framecalc using hm6 : (Ex2 st1a ⋆ _) m6)
      have hm6b := hBack2 st1b m6 _ (by framecalc using hm6e)
      have hm6p := monoArbTr hExt1b (by framecalc using hm6b : (ArbAt st1a (w + 40#64) _ ⋆ _) m6)
      have hm6s := (arbUnaryPre_extract (by
        framecalc using hm6p : (ArbUnaryPre st1b res x _ ⋆ _) m6)).2
      ne_slot hw31 hm6s m6 (w + 120#64) (w + 40#64)
      ne_slot hw32 hm6s m6 (w + 120#64) (w + 80#64)
      ne_at hw12 hm6s m6 (w + 40#64) (w + 80#64)
      refine he2 m6 ?_; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 176#64, st1b, scrCap - 176, v1p, v1m, _, hwf1b,
        by unfold ArbBinPre; simp only [hw31, hw32, hw12, ↓reduceIte]; framecalc using hm6s,
        fun ok1c st1c vq m7 _ hwf1c hExt1c => ?_⟩
      have hExt1abc := PoolState.Extends.trans hExt1ab hExt1c
      constructor
      · intro h1 hdiv hdivDom hm7; subst h1; dsimp only; fbranch h0' hne'
        · exact absurd h0' (by decide)
        have h := hm7; bin_disj h hw31 hw32 hw12 m7
        have hm7r := monoRestTr hExt1c (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) m7)
        have hmUL := arbUnaryPre_of_eq (by
          framecalc using hm7r : (ArbAt st1c (w + 120#64) vq ⋆ _) m7)
        refine he3 m7 ?_; refine wp_call_spec hLog ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 176#64, st1c, scrCap - 176, vq, _, hwf1c,
          (fun _ h => by cases h; exact hwpLe26), by framecalc using hmUL,
          fun ok1 st1 vlog m8 _ hwf1 hExt1 => ?_⟩
        have hExt1all := PoolState.Extends.trans hExt1abc hExt1
        constructor
        · intro h1 hlog hlogDom hm8; subst h1; dsimp only; fbranch h0' hne'
          · exact absurd h0' (by decide)
          have h := hm8; rest_eq h m8
          have h := monoRestTr hExt1 (by framecalc using h : (ArbUnaryRest st1c res x _ ⋆ _) m8)
          drop_arb h m8 w; drop_arb h m8 (w + 40#64); drop_arb h m8 (w + 80#64)
          have h1pm : ∀ r, CReal.inBall r bx → v1p.contains (1 + r) ∧ v1m.contains (1 - r) :=
            fun r hr => ⟨by
                have h' := hadd (CReal.ofRat 1) r (CReal.inBall_point 1) hr trivial
                dsimp only at h'; rwa [CReal.ofRat_one] at h',
              by have h' := hsub (CReal.ofRat 1) r (CReal.inBall_point 1) hr trivial
                 dsimp only at h'; rwa [CReal.ofRat_one] at h'⟩
          wp_unfold; refine hJ1 1#64 m8 ⟨st1, vlog, hwf1, hExt1all, Or.inr rfl, fun _ => ⟨?_, ?_⟩,
            by simp only [↓reduceIte]; framecalc using h⟩
          · intro r hr ⟨hgt, hlt⟩
            obtain ⟨h1p, h1m⟩ := h1pm r hr
            have h1mPos : (0 : CReal) < 1 - r := by grind
            have hqIn : vq.contains ((1 + r) / (1 - r)) := hdiv _ _ h1p h1m (by grind)
            have hinvPos : (0 : CReal) < (1 - r)⁻¹ := by
              rcases CReal.le_total 0 (1 - r)⁻¹ with hle | hge
              · refine ⟨hle, fun h0 => ?_⟩
                have := CReal.mul_inv_cancel (show 1 - r ≠ 0 by grind)
                rw [← h0, CReal.mul_zero] at this; exact CReal.one_ne_zero this.symm
              · exfalso; have := CReal.mul_le_mul_of_nonneg_left hge h1mPos.1
                rw [CReal.mul_inv_cancel (show 1 - r ≠ 0 by grind), CReal.mul_zero] at this
                have := CReal.zero_lt_one; grind
            exact hlog _ hqIn (by rw [CReal.div_eq_mul_inv]; exact creal_mul_pos (by grind) hinvPos)
          · intro hfin r hr
            have hvqFin : vq.isFinite = true := by
              cases hvq : vq with
              | ball _ => rfl
              | indet => exfalso; exact (hlogDom rfl hfin 0 (by rw [hvq]; trivial)).2 rfl
            obtain ⟨h1p, h1m⟩ := h1pm r hr
            have hne : 1 - r ≠ 0 := hdivDom rfl hvqFin (1 + r) (1 - r) h1p h1m
            exact atanh_dom_of_quot_pos hne (hlogDom rfl hfin _ (hdiv _ _ h1p h1m hne))
        · intro h0 hm8; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
          have h := hm8; rest_eq h m8
          have h := monoRestTr hExt1 (by framecalc using h : (ArbUnaryRest st1c res x _ ⋆ _) m8)
          drop_arb h m8 w; drop_arb h m8 (w + 40#64); drop_arb h m8 (w + 80#64)
          exact hFailAt st1 m8 hwf1 hExt1all (by framecalc using h)
      · intro h0 hm7; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := hm7; bin_disj h hw31 hw32 hw12 m7
        have h := monoRestTr hExt1c (by framecalc using h : (ArbUnaryRest st1b res x _ ⋆ _) m7)
        drop_arb h m7 w; drop_arb h m7 (w + 40#64); drop_arb h m7 (w + 80#64)
        exact hFailAt st1c m7 hwf1c hExt1abc (by framecalc using h)
    · intro h0 hm6; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have hm6e := sep_mono (P' := Ex2 st1b) (fun _ h => hEx2M st1a st1b _ hExt1b h)
        (by framecalc using hm6 : (Ex2 st1a ⋆ _) m6)
      have hm6b := hBack2 st1b m6 _ (by framecalc using hm6e)
      have h := (arbUnaryPre_extract (by
        framecalc using hm6b : (ArbUnaryPre st1b res x _ ⋆ _) m6)).2
      drop_arb h m6 w; drop_arb h m6 (w + 40#64)
      exact hFailAt st1b m6 hwf1b hExt1ab (by framecalc using h)
  · intro h0 hm5; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have hm5e := sep_mono (P' := Ex1 st1a) (fun _ h => hEx1M st st1a _ hExt1a h)
      (by framecalc using hm5 : (Ex1 st ⋆ _) m5)
    have hm5b := hBack1 st1a m5 _ (by framecalc using hm5e)
    have h := (arbUnaryPre_extract (by framecalc using hm5b : (ArbUnaryPre st1a res x _ ⋆ _) m5)).2
    drop_arb h m5 w; exact hFailAt st1a m5 hwf1a hExt1a (by framecalc using h)

public section

theorem arb_atanh_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hAtanhSmall : Γ.Has "arb_atanh_small" arbAtanhSmallFullSpec)
    (hOne : Γ.Has "arb_one" arbOneSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hLog : Γ.Has "arb_log" arbLogFullSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbAtanhFullSpec xs m Q X → Func.wp Γ arb_atanh.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 25 := hprec _ rfl
  dsimp only [Func.wp, arb_atanh, arb_atanh_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 16) (sz2 := 160) (n2 := 4#64) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h176Le _ _ hm2; let am := scrPtr; let w := scrPtr + 16#64
  have hm2M := sep_mono (P' := MagSlot am) (fun _ => region16_to_magSlot)
    (by framecalc using hm2 : (region am 16 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 4 (by decide)
    (by framecalc using hm2M : (region w 160 ⋆ _) m2)
  simp only [arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 176#64) (scrCap - 176) ⋆ _) m2)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx2, by framecalc using hm2U, fun vam m3 _ _ hm3 => ?_⟩
  dsimp only
  have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 176#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 176)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 176#64) (scrCap - 176) ⋆ _) m3)
  obtain ⟨amM, amE, _, _, hld0, hld1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm3C : (MagAt am vam ⋆ _) m3))
  have hm3s := toMagSlotTr (by framecalc using hm3C : (MagAt am _ ⋆ _) m3)
  have hw1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
  have hw2_40 : BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide
  have hw3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → (∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1 → vres.contains (cAtanh r)) ∧
        (vres.isFinite = true → ∀ r, CReal.inBall r bx → -(1 : CReal) < r ∧ r < 1)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 176#64) (scrCap - 176) ⋆
        region am 16 ⋆ region w 160 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hsound, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 16) (sz2 := 160)
        hcap58 hscrPos hscrFit h176Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 176#64) (scrCap - 176) ⋆
            region scrPtr 16 ⋆ region (scrPtr + 16#64) 160 ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtF).1 rfl
          (hsound rfl).1 (fun _ hf r hr => (hsound rfl).2 hf r hr) (by framecalc using hctxF)) ?_
  intro _ hJf
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hAtanhSmall ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 176#64, st, scrCap - 176, .ball bx, _, hwf,
      (fun _ h => by cases h; omega), by framecalc using hm3s,
      fun okF stF vres mF _ hwfF hExtF => ?_⟩
    constructor
    · intro h1 hat hdom hmF; subst h1; dsimp only; wp_unfold
      exact hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl, fun _ => ⟨hat, fun hf => hdom rfl hf⟩,
        by simp only [↓reduceIte]
           have hc := atanhSlots_to_region am w mF (by framecalc using hmF); framecalc using hc⟩
    · intro h0 hmF; subst h0; dsimp only; wp_unfold
      exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl, fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := atanhSlots_to_region am w mF (by framecalc using hmF); framecalc using hc⟩
  intro _ hJsm
  step_load; refine ⟨amM, hld0, ?_⟩; fbranch hm0 hmNz; · wp_unfold; exact hJsm trivial
  step_add; step_load; refine ⟨amE, hld1, ?_⟩; step_neg_sext
  fbranch heLt heGe; · wp_unfold; exact hJsm trivial
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJlg; wp_unfold
    refine ⟨amE, hld1, ?_⟩; fbranch heEq heNe; rotate_left; · exact hJlg trivial
    refine ⟨amM, hld0, ?_⟩; fbranch hmLe hmGt; · exact hJsm trivial
    · exact hJlg trivial
  intro _ _; dsimp only [Blocks.get_here]
  have hwpLe26 : (prec + 16#64).toNat ≤ 2 ^ 26 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  step_add; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm3s, fun m4 hm4 => ?_⟩; dsimp only
  refine wp_join_vars1 (AtanhLogPost ctx poolPtr scrPtr w res x st scrCap bx R) ?_ ?_; rotate_left
  · intro _ hJ1
    exact atanh_log_chain_wp (w := w) (wp_ := prec + 16#64) hAdd hSub hDiv hLog hwf hwpLe26
      (by framecalc using hm4)
      (fun _ h => by step_ptr_off; rw [hw1_40]; exact h)
      (fun _ h => by step_ptr_off; rw [hw2_40]; exact h)
      (fun _ h => by
        step_ptr_off; step_ptr_off; step_ptr_off; rw [hw3_40, hw1_40, hw2_40]; exact h)
      (fun _ h => by step_ptr_off; step_ptr_off; rw [hw3_40]; exact h) hJ1
  intro _ ok1 mA ⟨st1, vlog, hwf1, hExt1, hok101, hvlogSpec, hmA⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars1 _ (fun _ okF mF hPost => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJf okF mF hPost) ?_
  intro _ hJf; fbranch hok1Nz hok10; rotate_left
  · change ok1 = 0#64 at hok10; subst hok10
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
    wp_unfold; exact hJf 0#64 mA ⟨st1, .indet, hwf1, hExt1, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmA⟩
  have hok1Eq : ok1 = 1#64 := hok101.resolve_left hok1Nz; subst hok1Eq
  simp only [↓reduceIte] at hmA
  have hmU3 := arbUnaryPre_of_eq (by framecalc using hmA : (ArbAt st1 (w + 120#64) vlog ⋆ _) mA)
  wp_unfold; rw [hw3_40]; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, vlog, _, hwf1, hmU3, fun vhalf mB hsc hfinH _ hmB => ?_⟩; dsimp only
  have hmBu := hmB; rest_eq hmBu mB
  ne_slot hresNeW3 hmBu mB res (w + 120#64); pre_disj hmUR hresNeW3 hmBu mB res (w + 120#64)
  wp_unfold; rw [hw3_40]; refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 176#64, st1, scrCap - 176, vhalf, _, hwf1,
    by framecalc using hmUR, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt1 hExtF
  have hPackAt : ∀ {P : Mem 64 → Prop},
      (P ⋆ ArbUnaryRest stF res (w + 120#64) vhalf ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 176#64) (scrCap - 176) ⋆ MagSlot am ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) mF →
      (P ⋆ ArbCtxPtrs ctx poolPtr stF (scrPtr + 176#64) (scrCap - 176) ⋆
        region am 16 ⋆ region w 160 ⋆ ArbUnaryRest stF res x (.ball bx) ⋆ R) mF := fun hm => by
    have h := hm; rest_disj h hresNeW3 mF
    have h := monoRestTr hExtF (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mF)
    drop_arb h mF (w + 120#64)
    have hc := atanhSlots_to_region am w mF (by framecalc using h); framecalc using hc
  constructor
  · intro h1 hrnd hfinR hmF; subst h1; dsimp only; wp_unfold
    refine hJf 1#64 mF ⟨stF, vres, hwfF, hExtAll, Or.inr rfl, fun _ => ⟨?_, ?_⟩,
      by simp only [↓reduceIte]; exact hPackAt (by framecalc using hmF)⟩
    · intro r hr hdom
      have h1 := hsc _ ((hvlogSpec rfl).1 r hr hdom)
      have hd : dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = 1 / 2 := by
        rw [show (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = -1 by decide]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm, ← cAtanh_eq_half_cLog_staged hdom.1 hdom.2] at h1
      exact hrnd _ h1
    · intro hfin; exact (hvlogSpec rfl).2 (hfinH (hfinR hfin))
  · intro h0 hmF; subst h0; dsimp only; wp_unfold
    exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtAll, Or.inl rfl, fun h => absurd h (by decide), by
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
      exact hPackAt (by framecalc using hmF)⟩

end

/-! ## 2. `arb_sin_cos_wp` (`43`) Private Helpers -/

private abbrev ScPost (Q : Post [i64]) (ctx poolPtr scrPtr sOut cOut x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
    rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
    (rc = 1#64 →
      (∀ rx : CReal, ArbVal.contains rx (.ball bx) →
        vs.contains (cSin rx) ∧ vc.contains (cCos rx)) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ OptArbAt st' sOut vs ⋆
        OptArbAt st' cOut vc ⋆ ArbSinCosRest st' sOut cOut x (.ball bx) ⋆ R) m' →
        Q (1#64, ()) m') ∧
    (rc = 0#64 →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ OptArbSlot sOut ⋆
        OptArbSlot cOut ⋆ ArbSinCosRest st' sOut cOut x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')

private abbrev ScKRedPost (ctx poolPtr scrPtr w sOut cOut x : BitVec 64) (st : PoolState)
    (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) (k ok1 : BitVec 64) (mA : Mem 64) : Prop :=
  ∃ (st1 : PoolState) (vr : ArbVal),
    st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
    (ok1 = 1#64 → vr.contains (CReal.ofRat bx.mid -
      CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi))) ∧
    ((if ok1 = 1#64 then
        ArbAt st1 (w + 160#64) vr ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆
        MagSlot (scrPtr + 32#64) ⋆ ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st1 sOut cOut x (.ball bx) ⋆ R) mA
private theorem sc_k_reduce_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr w sOut cOut x wp_ ib : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vam : Option Rat} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hOne : Γ.Has "arb_one" arbOneSpec) (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hGetFloor : Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64) (hwf : st.Wf)
    (hm5r : (ArbCtxPtrs ctx poolPtr st (scrPtr + 528#64) (scrCap - 528) ⋆
      ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ MagAt scrPtr vam ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆
      ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64) ⋆
      ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆
      ArbSlot (w + 360#64) ⋆ ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st sOut cOut x (.ball bx) ⋆ R) m5)
    {Jk : Cont [i64, i64]}
    (hJk : ∀ k ok1 mA, ScKRedPost ctx poolPtr scrPtr w sOut cOut x st scrCap bx R k ok1 mA →
      Jk (k, ok1, ()) mA)
    {eKRed : Expr Val Cont rs} {ePprec : Tup Val [i64] → Expr Val Cont rs}
    {eHalf ePi : BitVec 64 → Expr Val Cont rs}
    {eMul2Pi : BitVec 64 → Tup Val [i64] → Tup Cont [[i64]] → Expr Val Cont rs}
    {eDiv : BitVec 64 → BitVec 64 → Tup Cont [[i64]] → Expr Val Cont rs}
    {eAdd : BitVec 64 → Tup Cont [[i64]] → Expr Val Cont rs}
    {eFloor : BitVec 64 → Tup Val [i64] → Tup Cont [[i64, i64]] → Expr Val Cont rs}
    {eMulSi : BitVec 64 → BitVec 64 → Tup Val [i64] → Tup Cont [[i64]] → Expr Val Cont rs}
    {eSub : BitVec 64 → Tup Cont [[i64]] → Expr Val Cont rs}
    (heKRed : ∀ m', wp Γ Q X (
      Expr.let_ (op2 (OpCode.add i64) (Arg.var wp_) (Arg.var ib)) fun a1 =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var a1.1) (Arg.imm 24#64)) fun p0 =>
      .group (sig := [[i64]])
        (fun _ => .cons (fun pp => ePprec pp) .nil)
        (fun Jpp =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
            (Arg.var p0.1) (Arg.imm 65536#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Jpp.1 (Arg.imm 65536#64, ()))
            (.jump Jpp.1 (Arg.var p0.1, ())))) m' → wp Γ Q X eKRed m')
    (hePprec : ∀ (pp : BitVec 64) m',
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arb_one" (Arg.var (w + 120#64), ())
        fun _ => eHalf pp) m' → wp Γ Q X (ePprec (pp, ())) m')
    (heHalf : ∀ (pp : BitVec 64) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
        (Arg.var (w + 120#64), Arg.var (w + 120#64),
          Arg.var (BitVec.signExtend 64 (-1#32)), ()) fun _ => ePi pp) m' →
      wp Γ Q X (eHalf pp) m')
    (hePi : ∀ (pp : BitVec 64) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_pi"
        (Arg.var ctx, Arg.var (w + 40#64), Arg.var pp, ()) fun rPi =>
        .group (sig := [[i64]]) (fun _ => .cons (fun rOk =>
          .group (sig := [[i64, i64]])
            (fun _ => .cons (fun p => .jump Jk (Arg.var p.1, Arg.var p.2.1, ())) .nil)
            (fun Jk' =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var rOk.1) (Arg.imm 0#64))
                fun c => Expr.jnz (Arg.var c.1) (eFloor pp rOk Jk')
                  (.jump Jk'.1 (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)),
                    Arg.var rOk.1, ())))) .nil)
          (fun Ja =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var rPi.1) (Arg.imm 0#64))
              fun c => Expr.jnz (Arg.var c.1) (eMul2Pi pp rPi Ja)
                (.jump Ja.1 (Arg.var rPi.1, ())))) m' → wp Γ Q X (ePi pp) m')
    (heMul2Pi : ∀ (pp okPi : BitVec 64) (Ja : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
        (Arg.var (w + 40#64), Arg.var (w + 40#64),
          Arg.var (BitVec.signExtend 64 (-1#32)), ()) fun _ =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun r => .jump Ja.1 (Arg.var r.1, ())) .nil)
          (fun Ja2 => eDiv pp okPi Ja2)) m' → wp Γ Q X (eMul2Pi pp (okPi, ()) Ja) m')
    (heDiv : ∀ (pp okPi : BitVec 64) (Ja2 : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var w, Arg.var (w + 40#64),
          Arg.var (ib + 64#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Ja2.1 (Arg.imm 0#64, ())) (eAdd okPi Ja2)) m' →
      wp Γ Q X (eDiv pp okPi Ja2) m')
    (heAdd : ∀ (okPi : BitVec 64) (Ja2 : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var (w + 80#64), Arg.var (w + 120#64),
          Arg.var (ib + 64#64), ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64)) fun c =>
          Expr.jnz (Arg.var c.1) (.jump Ja2.1 (Arg.imm 0#64, ()))
            (.jump Ja2.1 (Arg.var okPi, ()))) m' → wp Γ Q X (eAdd okPi Ja2) m')
    (heFloor : ∀ (pp okA : BitVec 64) (Jk' : Tup Cont [[i64, i64]]) m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arf_get_si_floor"
          (Arg.var v, Arg.var (w + 80#64), ()) fun rk =>
          .group (sig := [[i64]])
            (fun _ => .cons (fun r2 => .jump Jk'.1 (Arg.var rk.1, Arg.var r2.1, ())) .nil)
            (fun Jb => eMulSi pp okA rk Jb)) m') →
      wp Γ Q X (eFloor pp (okA, ()) Jk') m')
    (heMulSi : ∀ (pp okA k : BitVec 64) (Jb : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul_si"
        (Arg.var ctx, Arg.var (w + 80#64), Arg.var (w + 40#64), Arg.var k, Arg.var pp, ())
        fun r1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
          fun c => Expr.jnz (Arg.var c.1) (.jump Jb.1 (Arg.imm 0#64, ()))
            (eSub okA Jb)) m' → wp Γ Q X (eMulSi pp okA (k, ()) Jb) m')
    (heSub : ∀ (okA : BitVec 64) (Jb : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
        (Arg.var ctx, Arg.var (w + 160#64), Arg.var w, Arg.var (w + 80#64), Arg.var wp_, ())
        fun r => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0#64))
          fun c => Expr.jnz (Arg.var c.1) (.jump Jb.1 (Arg.imm 0#64, ()))
            (.jump Jb.1 (Arg.var okA, ()))) m' → wp Γ Q X (eSub okA Jb) m') :
    wp Γ Q X eKRed m5 := by
  refine heKRed m5 ?_
  step_add; step_add
  fjoin_vars (inv := fun pprec m6 => m5 = m6 ∧ pprec.toNat ≤ 2 ^ 27); rotate_left
  · wp_unfold; fbranch hgt hle
    · exact hJ 65536#64 m5 ⟨rfl, by decide⟩
    · have h65 : (65536#64 : BitVec 64).toNat = 65536 := by decide
      exact hJ _ m5 ⟨rfl, by omega⟩
  rintro ⟨rfl, hpprecLe⟩
  refine hePprec pprec m5 ?_
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm5r, fun m6 hm6 => ?_⟩; dsimp only
  refine heHalf pprec m6 ?_
  have hmU3 := arbUnaryPre_of_eq (by framecalc using hm6 : (ArbAt st (w + 120#64) _ ⋆ _) m6)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball (RatBall.point 1), _, hwf, hmU3, fun vhalf m7 _ _ _ hm7 => ?_⟩; dsimp only
  have h := restEqTr (by framecalc using hm7 : (ArbUnaryRest st (w + 120#64) _ _ ⋆ _) m7)
  have hm7m := toMagSlotTr (by framecalc using h : (MagAt scrPtr _ ⋆ _) m7)
  refine hePi pprec m7 ?_
  refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 528#64, st, scrCap - 528, _, hwf, hpprecLe,
    by framecalc using hm7m, fun okPi stPi vpi m8 _ hwfPi hExtPi => ?_⟩
  have hAfterA : ∀ okA m9, (∃ (stA : PoolState) (vpih vq : ArbVal),
      stA.Wf ∧ stPi.Extends stA ∧ (okA = 0#64 ∨ okA = 1#64) ∧
      (okA = 1#64 → vpih.contains (CReal.ofRat (1 / 2) * cPi)) ∧
      ((if okA = 1#64 then
          ArbAt stA w (.ball (RatBall.point bx.mid)) ⋆ ArbAt stA (w + 40#64) vpih ⋆
          ArbAt stA (w + 80#64) vq ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ ArbSlot (w + 120#64) ⋆
          ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
          ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆
          ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
        else region scrPtr 48 ⋆ region w 480) ⋆
        ArbCtxPtrs ctx poolPtr stA (scrPtr + 528#64) (scrCap - 528) ⋆
        OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stA sOut cOut x (.ball bx) ⋆ R) m9) →
      wp Γ Q X (.group (sig := [[i64, i64]])
        (fun _ => .cons (fun p => .jump Jk (Arg.var p.1, Arg.var p.2.1, ())) .nil)
        (fun Jk' =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var okA) (Arg.imm 0#64))
            fun c => Expr.jnz (Arg.var c.1) (eFloor pprec (okA, ()) Jk')
              (.jump Jk'.1 (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)),
                Arg.var okA, ())))) m9 := by
    intro okA m9 ⟨stA, vpih, vq, hwfA, hExtA, hokA01, hvpih, hm9⟩
    have hExtPiA := PoolState.Extends.trans hExtPi hExtA
    refine wp_join_vars2 (ScKRedPost ctx poolPtr scrPtr w sOut cOut x st scrCap bx R)
      (fun _ k ok1 mA hP => by dsimp only [Blocks.get_here]; wp_unfold; exact hJk k ok1 mA hP) ?_
    intro Jk' hJk'
    fbranch hokANz hokA0; rotate_left
    · change okA = 0#64 at hokA0; subst hokA0
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hm9
      wp_unfold; exact hJk' _ 0#64 m9 ⟨stA, .indet, hwfA, hExtPiA, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm9⟩
    have hokA1 : okA = 1#64 := hokA01.resolve_left hokANz; subst hokA1
    simp only [↓reduceIte] at hm9
    obtain ⟨_, _, _, hm9U⟩ := arbCtxPtrs_unpack (by
      framecalc using hm9 : (ArbCtxPtrs ctx poolPtr stA (scrPtr + 528#64) (scrCap - 528) ⋆ _) m9)
    obtain ⟨mvq, _, _, hrfq, _⟩ :=
      ArbReads.of_arbAt (by framecalc using hm9U : (ArbAt stA (w + 80#64) vq ⋆ _) m9)
    refine heFloor pprec 1#64 (Jk', ()) m9 ⟨poolPtr, loadVal_cell64 (by framecalc using hm9U), ?_⟩
    refine wp_call_spec hGetFloor ?_; dsimp only [vals, Arg.val]
    refine ⟨stA, mvq, _, hwfA, hrfq, by framecalc using hm9U, fun k stB m10 hwfB hExtB hm10 => ?_⟩
    dsimp only; have hExtPiB := PoolState.Extends.trans hExtPiA hExtB
    refine wp_join_vars1 (fun ok1 =>
        ScKRedPost ctx poolPtr scrPtr w sOut cOut x st scrCap bx R k ok1)
      (fun _ ok1 mA hP => by dsimp only [Blocks.get_here]; wp_unfold; exact hJk' k ok1 mA hP) ?_
    intro Jb hJb
    have h := scCtx_pack m10 hcap2 hpos2 hfit2 (by framecalc using hm10)
    mono_arb h hExtB m10 w; mono_arb h hExtB m10 (w + 40#64)
    drop_arb h m10 (w + 80#64); mono_sc h hExtB m10
    ne_slot hw21 h m10 (w + 80#64) (w + 40#64); pre_disj hmUM hw21 h m10 (w + 80#64) (w + 40#64)
    have hFailB : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
        (region scrPtr 48 ⋆ region w 480 ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
          OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stF sOut cOut x (.ball bx) ⋆ R) mF →
        wp Γ Q X (.jump Jb (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
      wp_unfold; exact hJb 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
        fun h => absurd h (by decide), by simp only [ne01_tr, ↓reduceIte]; framecalc using hmF⟩
    refine heMulSi pprec 1#64 k (Jb, ()) m10 ?_; refine wp_call_spec hMulSi ?_
    dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 528#64, stB, scrCap - 528, vpih, _, hwfB,
      by framecalc using hmUM, fun okB1 stB1 vkpih m11 _ hwfB1 hExtB1 => ?_⟩
    have hExtPiB1 := PoolState.Extends.trans hExtPiB hExtB1
    constructor
    · intro h1 hmulK hm11; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := hm11; rest_disj h hw21 m11; mono_arb h hExtB1 m11 w; mono_sc h hExtB1 m11
      ne_slot hw40 h m11 (w + 160#64) w; ne_slot hw42 h m11 (w + 160#64) (w + 80#64)
      ne_at hw02 h m11 w (w + 80#64)
      refine heSub 1#64 (Jb, ()) m11 ?_; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 528#64, stB1, scrCap - 528, .ball (RatBall.point bx.mid), vkpih, _,
        hwfB1, by unfold ArbBinPre; simp only [hw40, hw42, hw02, ↓reduceIte]; framecalc using h,
        fun ok1 st1 vr m12 _ hwf1 hExt1 => ?_⟩
      have hExtAll := PoolState.Extends.trans hExtPiB1 hExt1
      constructor
      · intro h1 hsub _ hm12; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := hm12; bin_disj h hw40 hw42 hw02 m12; mono_sc h hExt1 m12
        drop_arb h m12 w; drop_arb h m12 (w + 40#64); drop_arb h m12 (w + 80#64)
        have hkp : vkpih.contains (CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi)) := by
          have h' := hmulK _ (hvpih rfl); rwa [CReal.mul_comm] at h'
        wp_unfold; exact hJb 1#64 m12 ⟨st1, vr, hwf1, hExtAll, Or.inr rfl,
          fun _ => hsub _ _ (CReal.inBall_point bx.mid) hkp trivial,
          by simp only [↓reduceIte]; unfold ScBase; framecalc using h⟩
      · intro h0 hm12; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := hm12; bin_disj h hw40 hw42 hw02 m12; mono_sc h hExt1 m12
        drop_mag h m12 (scrPtr + 16#64)
        drop_arb h m12 w; drop_arb h m12 (w + 40#64); drop_arb h m12 (w + 80#64)
        exact hFailB st1 m12 hwf1 hExtAll (by to_reg scrPtr w m12 h)
    · intro h0 hm11; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := hm11; rest_disj h hw21 m11; mono_sc h hExtB1 m11; drop_mag h m11 (scrPtr + 16#64)
      drop_arb h m11 w; drop_arb h m11 (w + 40#64)
      exact hFailB stB1 m11 hwfB1 hExtPiB1 (by to_reg scrPtr w m11 h)
  constructor
  · intro h1 hpi hm8; subst h1; dsimp only
    refine wp_join_vars1 _ (fun _ okA m9 h => by
      dsimp only [Blocks.get_here]; exact hAfterA okA m9 h) ?_
    intro Ja hJa; fbranch hnz h0'; rotate_left; · exact absurd h0' (by decide)
    have h := hm8; mono_arb h hExtPi m8 w; mono_arb h hExtPi m8 (w + 120#64); mono_sc h hExtPi m8
    have hmU1 := arbUnaryPre_of_eq (by framecalc using h : (ArbAt stPi (w + 40#64) vpi ⋆ _) m8)
    refine heMul2Pi pprec 1#64 (Ja, ()) m8 ?_; refine wp_call_spec hMul2 ?_
    dsimp only [vals, Arg.val]
    refine ⟨stPi, vpi, _, hwfPi, hmU1, fun vpih m8a hscP _ _ hm8a => ?_⟩; dsimp only
    have hm8au := hm8a; rest_eq hm8au m8a
    have hvpih : vpih.contains (CReal.ofRat (1 / 2) * cPi) := by
      have h := hscP _ hpi
      have hd : dyadicVal 1 (BitVec.signExtend 64 (-1#32)).toInt = 1 / 2 := by
        rw [show (BitVec.signExtend 64 (-1#32)).toInt = -1 by decide]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]
      rw [hd, CReal.mul_comm] at h; exact h
    refine wp_join_vars1 _ (fun _ okA m9 h => by
      dsimp only [Blocks.get_here]; wp_unfold; exact hJa okA m9 h) ?_
    intro Ja2 hJa2
    have hFailA : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stPi.Extends stF →
        (region scrPtr 48 ⋆ region w 480 ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
          OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stF sOut cOut x (.ball bx) ⋆ R) mF →
        wp Γ Q X (.jump Ja2 (Arg.imm 0#64, ())) mF := fun stF mF hwfF hExtF hmF => by
      wp_unfold; exact hJa2 0#64 mF ⟨stF, .indet, .indet, hwfF, hExtF, Or.inl rfl,
        fun h => absurd h (by decide), by simp only [ne01_tr, ↓reduceIte]; framecalc using hmF⟩
    ne_slot hw20 hm8au m8a (w + 80#64) w; ne_slot hw21 hm8au m8a (w + 80#64) (w + 40#64)
    ne_at hw01 hm8au m8a w (w + 40#64)
    refine heDiv pprec 1#64 (Ja2, ()) m8a ?_; refine wp_call_spec hDiv ?_
    dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 528#64, stPi, scrCap - 528, .ball (RatBall.point bx.mid), vpih, _,
      hwfPi, by unfold ArbBinPre; simp only [hw20, hw21, hw01, ↓reduceIte]; framecalc using hm8au,
      fun okA1 stA1 vq1 m8b _ hwfA1 hExtA1 => ?_⟩
    constructor
    · intro h1 _ _ hm8b; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := hm8b; bin_disj h hw20 hw21 hw01 m8b
      mono_arb h hExtA1 m8b (w + 120#64); mono_sc h hExtA1 m8b
      ne_at hw23 h m8b (w + 80#64) (w + 120#64)
      refine heAdd 1#64 (Ja2, ()) m8b ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 528#64, stA1, scrCap - 528, vq1, vhalf, _, hwfA1,
        by unfold ArbBinPre; simp only [↓reduceIte, hw23]; framecalc using h,
        fun okA stA vq m9 _ hwfA hExtA => ?_⟩
      have hExtAall := PoolState.Extends.trans hExtA1 hExtA
      constructor
      · intro h1 _ _ hm9; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := hm9; bin_left h hw23 m9; mono_arb h hExtA m9 w; mono_arb h hExtA m9 (w + 40#64)
        mono_sc h hExtA m9; drop_arb h m9 (w + 120#64)
        wp_unfold; exact hJa2 1#64 m9 ⟨stA, vpih, vq, hwfA, hExtAall, Or.inr rfl, fun _ => hvpih,
          by simp only [↓reduceIte]; framecalc using h⟩
      · intro h0 hm9; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := hm9; bin_left h hw23 m9; mono_sc h hExtA m9; drop_mag h m9 (scrPtr + 16#64)
        drop_arb h m9 w; drop_arb h m9 (w + 40#64); drop_arb h m9 (w + 120#64)
        exact hFailA stA m9 hwfA hExtAall (by to_reg scrPtr w m9 h)
    · intro h0 hm8b; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := hm8b; bin_disj h hw20 hw21 hw01 m8b; mono_sc h hExtA1 m8b
      drop_mag h m8b (scrPtr + 16#64)
      drop_arb h m8b w; drop_arb h m8b (w + 40#64); drop_arb h m8b (w + 120#64)
      exact hFailA stA1 m8b hwfA1 hExtA1 (by to_reg scrPtr w m8b h)
  · intro h0 hm8; subst h0; dsimp only
    refine wp_join_vars1 _ (fun _ okA m9 h => by
      dsimp only [Blocks.get_here]; exact hAfterA okA m9 h) ?_
    intro _ hJa; fbranch h0' hne; · exact absurd rfl h0'
    have h := hm8; mono_sc h hExtPi m8; drop_mag h m8 (scrPtr + 16#64)
    drop_arb h m8 w; drop_arb h m8 (w + 120#64)
    wp_unfold; exact hJa 0#64 m8 ⟨stPi, .indet, .indet, hwfPi, PoolState.Extends.refl stPi,
      Or.inl rfl, fun h => absurd h (by decide), by
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        have hc := scSlots_to_region scrPtr w m8 (by framecalc using h); framecalc using hc⟩

private abbrev ScSetupPost (ctx poolPtr scrPtr w sOut cOut x ok1 : BitVec 64) (st1 : PoolState)
    (scrCap : Nat) (bx : RatBall) (vr : ArbVal) (R : Mem 64 → Prop)
    (ok2 : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (st2 : PoolState) (mv : ArfVal) (rv : Option Rat) (vu vu2 : ArbVal),
    st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧ (ok2 = 1#64 → ok1 = 1#64) ∧
    ArbValRelTr vr mv rv ∧
    (ok2 = 1#64 →
      (∀ u : Rat, mv = .finite u → (u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs) ∧
        vu.contains (CReal.ofRat u) ∧ vu2.contains (CReal.ofRat (u * u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vu = .indet ∧ vu2 = .indet)) ∧
    ((if ok2 = 1#64 then
        ArfAt st2 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ ArbAt st2 (w + 200#64) vu ⋆
        ArbAt st2 (w + 240#64) vu2 ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆
        MagSlot (scrPtr + 32#64) ⋆ ScBase w ⋆ ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆
        ArbSlot (w + 360#64) ⋆ ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st2 sOut cOut x (.ball bx) ⋆ R) mB
private def scUnitBallExitExpr (ctx scrPtr sOut cOut : BitVec 64) (scrCap : Nat) :
    Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
      Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
        (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
          (.ret (Arg.imm 1#64, ())))) .nil)
      (fun Js => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
        (Arg.var cOut) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var cOut, ()) fun _ =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var cOut) (Arg.imm 24#64)) fun pr =>
            Expr.call (as := [i64]) (bs := []) "mag_one" (Arg.var pr.1, ()) fun _ =>
              .jump Js.1 ()) (.jump Js.1 ()))) .nil)
    (fun Js => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
      (Arg.var sOut) (Arg.imm 0#64)) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var sOut, ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var sOut) (Arg.imm 24#64)) fun pr =>
          Expr.call (as := [i64]) (bs := []) "mag_one" (Arg.var pr.1, ()) fun _ =>
            .jump Js.1 ()) (.jump Js.1 ()))
private theorem sc_unit_ball_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st1 : PoolState} {ctx poolPtr scrPtr sOut cOut x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagOne : Γ.Has "mag_one" magOneSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h528Le : 48 + 480 ≤ scrCap)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hm : (region scrPtr 48 ⋆ region (scrPtr + 48#64) 480 ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st1 sOut cOut x (.ball bx) ⋆ R) m)
    (hQ : ScPost Q ctx poolPtr scrPtr sOut cOut x st scrCap bx R) :
    wp Γ Q X (scUnitBallExitExpr ctx scrPtr sOut cOut scrCap) m := by
  unfold scUnitBallExitExpr
  refine wp_opt_unit_ball_sc hArfZero hMagOne hwf1 (by framecalc using hm) fun mU1 hmU1 => ?_
  refine wp_opt_unit_ball_sc hArfZero hMagOne hwf1 (by framecalc using hmU1) fun mU2 hmU2 => ?_
  obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 48) (sz2 := 480)
    hcap58 hscrPos hscrFit h528Le (by framecalc using hmU2 :
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 528#64) (scrCap - 528) ⋆
        region scrPtr 48 ⋆ region (scrPtr + 48#64) 480 ⋆ _) mU2)
  wp_unfold; refine ⟨hok1, hok2, (hQ 1#64 st1 (.ball ⟨0, 1, by decide⟩) (.ball ⟨0, 1, by decide⟩)
    _ (Or.inr rfl) hwf1 hExt1).1 rfl (fun rx _ => ⟨?_, ?_⟩) (by framecalc using hctxF)⟩
  · have h := cSin_bounds rx; dsimp only [ArbVal.contains, CReal.inBall]
    rw [rat_zero_sub_one_tr, Rat.zero_add]; exact h
  · have h := cCos_bounds rx; dsimp only [ArbVal.contains, CReal.inBall]
    rw [rat_zero_sub_one_tr, Rat.zero_add]; exact h

private theorem sc_setup_u_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st1 : PoolState} {ctx poolPtr scrPtr w sOut cOut x wp_ ok1 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vr : ArbVal} {R : Mem 64 → Prop} {mA : Mem 64}
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagOne : Γ.Has "mag_one" magOneSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hw : w = scrPtr + 48#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h528Le : 48 + 480 ≤ scrCap)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (hok101 : ok1 = 0#64 ∨ ok1 = 1#64)
    (hmA : ((if ok1 = 1#64 then
        ArbAt st1 (w + 160#64) vr ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆
        MagSlot (scrPtr + 32#64) ⋆ ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st1 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st1 sOut cOut x (.ball bx) ⋆ R) mA)
    {eSetup : Expr Val Cont [i64]} {eAfter : Tup Val [i64] → Expr Val Cont [i64]}
    {eGetMag eCopy : Tup Cont [[i64]] → Expr Val Cont [i64]} {eUnit : Expr Val Cont [i64]}
    {kMagZ kMul : Tup Cont [[i64]] → Tup Val [] → Expr Val Cont [i64]}
    (heSetup : ∀ m', wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun ok2 => eAfter ok2) .nil)
      (fun Ju => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
        (Arg.var ok1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (eGetMag Ju) (.jump Ju.1 (Arg.var ok1, ())))) m' →
      wp Γ Q X eSetup m')
    (heGetMag : ∀ (Ju : Tup Cont [[i64]]) m',
      (∃ v, loadVal m' i64 ctx = some v ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
          (Arg.var v, Arg.var scrPtr, Arg.var (w + 160#64), ()) fun _ =>
          .group (sig := [[]]) (fun _ => .cons (fun _ => eCopy Ju) .nil) fun Jok =>
          Expr.load (t := i64) (Arg.var scrPtr) fun vm =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var vm) (Arg.imm 0#64))
            fun c1 => Expr.jnz (Arg.var c1.1)
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 8#64)) fun ae =>
               Expr.load (t := i64) (Arg.var ae.1) fun ve =>
               Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1#32)) fun s1 =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.sge i64 Ty.bool rfl)
                 (Arg.var ve) (Arg.var s1.1)) fun c2 =>
               Expr.jnz (Arg.var c2.1) eUnit (.jump Jok.1 ()))
              (.jump Jok.1 ())) m') → wp Γ Q X (eGetMag Ju) m')
    (heUnit : ∀ m', wp Γ Q X (scUnitBallExitExpr ctx scrPtr sOut cOut scrCap) m' →
      wp Γ Q X eUnit m')
    (heCopy : ∀ (Ju : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arf_set"
        (Arg.var (w + 200#64), Arg.var (w + 160#64), ()) (kMagZ Ju)) m' →
      wp Γ Q X (eCopy Ju) m')
    (hkMagZ : ∀ (Ju : Tup Cont [[i64]]) m', wp Γ Q X (Expr.call (as := [i64]) (bs := []) "mag_zero"
      (Arg.var (w + 200#64 + 24#64), ()) (kMul Ju)) m' → wp Γ Q X (kMagZ Ju ()) m')
    (hkMul : ∀ (Ju : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
        (Arg.var ctx, Arg.var (w + 240#64), Arg.var (w + 200#64), Arg.var (w + 200#64),
          Arg.var wp_, ()) fun r => .jump Ju.1 (Arg.var r.1, ())) m' → wp Γ Q X (kMul Ju ()) m')
    (hQ : ScPost Q ctx poolPtr scrPtr sOut cOut x st scrCap bx R)
    (hAfter : ∀ (ok2 : BitVec 64) (mB : Mem 64),
      ScSetupPost ctx poolPtr scrPtr w sOut cOut x ok1 st1 scrCap bx vr R ok2 mB →
      wp Γ Q X (eAfter (ok2, ())) mB) :
    wp Γ Q X eSetup mA := by
  refine heSetup mA ?_
  refine wp_join_vars1 (ScSetupPost ctx poolPtr scrPtr w sOut cOut x ok1 st1 scrCap bx vr R)
    (fun _ ok2 mB hP => by dsimp only [Blocks.get_here]; exact hAfter ok2 mB hP) ?_
  intro Ju hJu; fbranch hok1Nz hok10; rotate_left
  · change ok1 = 0#64 at hok10; subst hok10
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
    wp_unfold
    cases vr with
    | indet => exact hJu 0#64 mA ⟨st1, .nan, none, .indet, .indet, hwf1, PoolState.Extends.refl st1,
        Or.inl rfl, fun h => absurd h (by decide), Or.inr rfl, fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
    | ball b => exact hJu 0#64 mA ⟨st1, .finite b.mid, some b.rad, .indet, .indet, hwf1,
        PoolState.Extends.refl st1, Or.inl rfl, fun h => absurd h (by decide), ⟨rfl, rfl⟩,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
  have hok1Eq : ok1 = 1#64 := hok101.resolve_left hok1Nz; subst hok1Eq
  simp only [↓reduceIte] at hmA
  obtain ⟨_, _, _, hmAU⟩ := arbCtxPtrs_unpack
    (by framecalc using hmA : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 528#64) (scrCap - 528) ⋆ _) mA)
  obtain ⟨mv, rv, hrel0, hmAu⟩ := arb_at_unpack
    (by framecalc using hmAU : (ArbAt st1 (w + 160#64) vr ⋆ _) mA)
  have hrel : ArbValRelTr vr mv rv := by cases vr <;> exact hrel0
  refine heGetMag (Ju, ()) mA ⟨poolPtr, loadVal_cell64 (by framecalc using hmAu), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, mv, _, hwf1, ArfReads.of_arfAt (by framecalc using hmAu), by framecalc using hmAu,
    fun vamR mA1 hmagR hovfR hmA1 => ?_⟩; dsimp only
  have hmA1C := scCtx_pack mA1 hcap2 hpos2 hfit2 (by framecalc using hmA1)
  obtain ⟨amM, amE, hwfAm, hvalAm, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hmA1C : (MagAt scrPtr vamR ⋆ _) mA1))
  refine wp_join0_same (amM = 0#64 ∨ amE.toInt ≤ 0) ?_ ?_; rotate_left
  · intro _ hJok; wp_unfold
    refine ⟨amM, hldAm0, ?_⟩; fbranch hmNz hm0; rotate_left; · exact hJok (Or.inl hm0)
    refine ⟨amE, hldAm1, ?_⟩; fbranch heGe1 heLt1; rotate_left
    · rw [show (BitVec.signExtend 64 1#32).toInt = 1 by decide] at heLt1
      exact hJok (Or.inr (by omega))
    have h := hmA1C; unpack_arb h mA1 (w + 160#64)
    drop_mag h mA1 scrPtr; drop_mag h mA1 (scrPtr + 16#64)
    have hmA1R := scSlots_to_region_base scrPtr w mA1 (by framecalc using h)
    rw [hw] at hmA1R
    refine heUnit mA1 (sc_unit_ball_exit_wp hArfZero hMagOne hcap58 hscrPos hscrFit h528Le
      hwf1 hExt1 (by framecalc using hmA1R) hQ)
  intro _ hAmOk; dsimp only [Blocks.get_here]
  have hmvSmallOrHuge : ∀ u : Rat, mv = .finite u →
      u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs := by
    intro u hmu
    cases hvam : vamR with
    | none => exact Or.inr (hovfR u hmu hvam)
    | some qam =>
      left
      have hfin : amM ≠ magInfMan := fun h => by
        have := (magWord_val_is_inf_iff hwfAm).mpr h; rw [hvalAm, hvam] at this; cases this
      have hlt1 := magWord_lt_one_of_exp_le_zero hwfAm hfin hAmOk (hvalAm.trans hvam)
      rw [hmu, hvam] at hmagR; simp only [ArfVal.absMagOpt, magLe] at hmagR; grind
  have hmA1s := toMagSlotTr (by framecalc using hmA1C : (MagAt scrPtr _ ⋆ _) mA1)
  have hm5Sp := arb_slot_unpack (by framecalc using hmA1s : (ArbSlot (w + 200#64) ⋆ _) mA1)
  have hw54 : w + 200#64 ≠ w + 160#64 := fun heq => by
    obtain ⟨_, _, _, hu⟩ := arfSlot_unpack
      (by framecalc using hm5Sp : (ArfSlot (w + 200#64) ⋆ _) mA1)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack
      (by framecalc using hu : (ArfAt st1 (w + 160#64) _ ⋆ _) mA1)
    rw [heq] at hv
    exact arbTrans_sep_cell64_disjoint
      (by framecalc using hv : (cell64 (w + 160#64) _ ⋆ cell64 (w + 160#64) _ ⋆ _) mA1)
  refine heCopy (Ju, ()) mA1 ?_; refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, mv, _, hwf1,
    by unfold ArfUnaryPre; simp only [hw54, ↓reduceIte]; framecalc using hm5Sp,
    fun mU0 hmU0 => ?_⟩; dsimp only
  unfold ArfUnaryRest at hmU0; simp only [hw54, ↓reduceIte] at hmU0
  refine hkMagZ (Ju, ()) mU0 ?_; refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hmU0, fun mU1 hmU1 => ?_⟩; dsimp only
  obtain ⟨vu, hrelU, hmU1p⟩ := arbAt_pack_auto (by framecalc using hmU1 :
    (ArfAt st1 (w + 200#64) mv ⋆ MagAt (w + 200#64 + 24#64) (some 0) ⋆ _) mU1)
  ne_slot hw65 hmU1p mU1 (w + 240#64) (w + 200#64)
  have hmSq := arbTrans_arbBinPre_self_disj_sep hw65
    (by framecalc using hmU1p : (ArbSlot (w + 240#64) ⋆ ArbAt st1 (w + 200#64) vu ⋆ _) mU1)
  refine hkMul (Ju, ()) mU1 ?_; refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 528#64, st1, scrCap - 528, vu, vu, _, hwf1,
    by framecalc using hmSq, fun ok2 st2 vu2 mB _ hwf2 hExt2 => ?_⟩
  constructor
  · intro h1 hmul _ hmB; subst h1; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw65 (by
      framecalc using hmB : (ArbBinRest st2 (w + 240#64) (w + 200#64) (w + 200#64) vu vu ⋆ _) mB)
    have h := monoArfTr hExt2 (by framecalc using h : (ArfAt st1 (w + 160#64) _ ⋆ _) mB)
    mono_sc h hExt2 mB
    wp_unfold; refine hJu 1#64 mB ⟨st2, mv, rv, vu, vu2, hwf2, hExt2, Or.inr rfl, fun _ => rfl,
      hrel, fun _ => ⟨?_, ?_⟩, by simp only [↓reduceIte]; framecalc using h⟩
    · intro u hmu
      have hvu : vu.contains (CReal.ofRat u) := by
        cases vu with | indet => trivial | ball bu =>
          obtain ⟨h1', h2'⟩ := hrelU; rw [hmu] at h1'
          have hbu := (ArfVal.finite.inj h1').symm
          have hbr := (Option.some.inj h2').symm
          dsimp only [ArbVal.contains, CReal.inBall]
          rw [hbu, hbr, show u - 0 = u by grind, Rat.add_zero]
          exact ⟨CReal.le_refl _, CReal.le_refl _⟩
      have hvu2 : vu2.contains (CReal.ofRat (u * u)) := by
        have h' := hmul _ _ hvu hvu trivial; dsimp only at h'; rwa [← CReal.ofRat_mul] at h'
      exact ⟨hmvSmallOrHuge u hmu, hvu, hvu2⟩
    · intro hnf
      have hvuI : vu = .indet := by
        cases vu with | indet => rfl | ball bu => exact absurd hrelU.1 (hnf bu.mid)
      have hvu2I : vu2 = .indet := arbVal_eq_indet_of_all fun r => by
        have h' := hmul 1 r (by rw [hvuI]; trivial) (by rw [hvuI]; trivial) trivial
        dsimp only at h'; rwa [CReal.one_mul] at h'
      exact ⟨hvuI, hvu2I⟩
  · intro h0 hmB; subst h0; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw65 (by
      framecalc using hmB : (ArbBinRest st2 (w + 240#64) (w + 200#64) (w + 200#64) vu vu ⋆ _) mB)
    mono_sc h hExt2 mB; unpack_arb h mB (w + 160#64)
    drop_mag h mB (scrPtr + 16#64); drop_arb h mB (w + 200#64)
    wp_unfold; exact hJu 0#64 mB ⟨st2, mv, rv, .indet, .indet, hwf2, hExt2, Or.inl rfl,
      fun h => absurd h (by decide), hrel, fun h => absurd h (by decide), by
        simp only [ne01_tr, ↓reduceIte]
        have hc := scSlots_to_region_base scrPtr w mB (by framecalc using h); framecalc using hc⟩

private def scTaylorBodyExpr {rs : List Ty}
    (ctx scrPtr w sumPtr wp_ j maxJ stopExp denom : BitVec 64) (Jbrk L : Cont [i64, i64]) :
    Expr Val Cont rs :=
  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
    (Arg.var ctx, Arg.var (w + 280#64), Arg.var (w + 280#64), Arg.var (w + 240#64), Arg.var wp_, ())
    fun r1 => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
      fun c1 => Expr.jnz (Arg.var c1.1) (.jump Jbrk (Arg.imm 0#64, Arg.var j, ()))
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
          (Arg.var ctx, Arg.var (w + 280#64), Arg.var (w + 280#64), Arg.var denom, Arg.var wp_, ())
          fun r2 => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.1)
            (Arg.imm 0#64)) fun c2 => Expr.jnz (Arg.var c2.1)
              (.jump Jbrk (Arg.imm 0#64, Arg.var j, ()))
              (Expr.load (t := i64) (Arg.var ctx) fun vp =>
               Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
                 (Arg.var vp, Arg.var (scrPtr + 32#64), Arg.var (w + 280#64), ()) fun _ =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 280#64)) (Arg.imm 24#64)) fun pr =>
               Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                 (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 32#64), Arg.var pr.1, ()) fun _ =>
               .group (sig := [[]])
                 (fun _ => .cons (fun _ =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var sumPtr) (Arg.imm 24#64)) fun p1 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var sumPtr) (Arg.imm 24#64)) fun p2 =>
                   Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
                     (Arg.var p1.1, Arg.var p2.1, Arg.var (scrPtr + 32#64), ()) fun _ =>
                     .jump Jbrk (Arg.var 1#64, Arg.var j, ())) .nil)
                 (fun Js =>
                   Expr.load (t := i64) (Arg.var (scrPtr + 32#64)) fun vm =>
                   Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var vm) (Arg.imm 0#64))
                     fun c1' => Expr.jnz (Arg.var c1'.1) (.jump Js.1 ())
                       (Expr.let_ (op2 (OpCode.add i64) (Arg.var (scrPtr + 32#64)) (Arg.imm 8#64))
                          fun ae =>
                        Expr.load (t := i64) (Arg.var ae.1) fun ve =>
                        Expr.let_ (op2 (OpCode.cmp CmpOp.sle i64 Ty.bool rfl)
                          (Arg.var ve) (Arg.var stopExp)) fun c2' =>
                        Expr.jnz (Arg.var c2'.1) (.jump Js.1 ())
                          (Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
                            (Arg.var j) (Arg.var maxJ)) fun c3' =>
                           Expr.jnz (Arg.var c3'.1) (.jump Js.1 ())
                             (.group (sig := [[i64]])
                               (fun _ => .cons (fun r =>
                                 Expr.let_ (op2 (OpCode.add i64) (Arg.var j) (Arg.imm 1#64))
                                   fun jn => .jump L (Arg.var r.1, Arg.var jn.1, ())) .nil)
                               (fun Js2 =>
                                 Expr.let_ (op2 (OpCode.and i64) (Arg.var j) (Arg.imm 1#64))
                                   fun jb =>
                                 Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                                   (Arg.var jb.1) (Arg.imm 0#64)) fun cb =>
                                 Expr.jnz (Arg.var cb.1)
                                   (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                     "arb_sub" (Arg.var ctx, Arg.var sumPtr, Arg.var sumPtr,
                                       Arg.var (w + 280#64), Arg.var wp_, ()) fun r =>
                                       .jump Js2.1 (Arg.var r.1, ()))
                                   (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                     "arb_add" (Arg.var ctx, Arg.var sumPtr, Arg.var sumPtr,
                                       Arg.var (w + 280#64), Arg.var wp_, ()) fun r =>
                                       .jump Js2.1 (Arg.var r.1, ())))))))))
private abbrev ScTaylorPost (ctx poolPtr scrPtr w sumPtr sOut cOut x : BitVec 64)
    (st0 : PoolState) (scrCap : Nat) (bx : RatBall) (mv : ArfVal) (rv : Option Rat) (vu2 : ArbVal)
    (Extra : PoolState → Mem 64 → Prop) (R : Mem 64 → Prop) (targetFn : CReal → CReal)
    (okB : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (stB : PoolState) (vsum' : ArbVal),
    stB.Wf ∧ st0.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧
    (okB = 1#64 → (∀ u : Rat, mv = .finite u → vsum'.contains (targetFn (CReal.ofRat u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vsum' = .indet)) ∧
    ((if okB = 1#64 then
        ArfAt stB (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt stB (w + 240#64) vu2 ⋆ ArbAt stB sumPtr vsum' ⋆ Extra stB ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr stB (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stB sOut cOut x (.ball bx) ⋆ R) mB
private abbrev ScTaylorMem (ctx poolPtr scrPtr w sumPtr sOut cOut x : BitVec 64) (st : PoolState)
    (scrCap : Nat) (bx : RatBall) (mv : ArfVal) (rv : Option Rat) (vu2 vt vs : ArbVal)
    (Extra : PoolState → Mem 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (m : Mem 64) : Prop :=
  ((if ok = 1#64 then
      ArfAt st (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆ ArbAt st (w + 240#64) vu2 ⋆
      ArbAt st (w + 280#64) vt ⋆ ArbAt st sumPtr vs ⋆ Extra st ⋆
      MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
      ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
    else region scrPtr 48 ⋆ region w 480) ⋆
    ArbCtxPtrs ctx poolPtr st (scrPtr + 528#64) (scrCap - 528) ⋆
    OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st sOut cOut x (.ball bx) ⋆ R) m
private theorem sc_taylor_iter_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st0 stL : PoolState} {ctx poolPtr scrPtr w sumPtr sOut cOut x wp_ j maxJ stopExp denom :
      BitVec 64}
    {scrCap mDeg : Nat} {bx : RatBall} {mv : ArfVal} {rv : Option Rat}
    {vu2 vterm vsum : ArbVal} {Extra : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    {targetFn : CReal → CReal} {psumFn : Rat → Nat → Rat} {prevTerm : Rat → Rat}
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hwfL : stL.Wf) (hExtL : st0.Extends stL)
    (hm2 : 2 ≤ mDeg) (hmHi : mDeg ≤ 2 ^ 30) (hdenNe : denom.toInt ≠ 0)
    (hExtraMono : ∀ {s1 s2 m'}, s1.Extends s2 → Extra s1 m' → Extra s2 m')
    (hExtraSlot : ∀ {s m' P}, (Extra s ⋆ ArbSlot sumPtr ⋆ P) m' →
      (ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ P) m')
    (huSpec : (∀ u : Rat, mv = .finite u → (u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs) ∧
      vu2.contains (CReal.ofRat (u * u))) ∧ ((∀ u : Rat, mv ≠ .finite u) → vu2 = .indet))
    (hinvL : (∀ u : Rat, mv = .finite u →
      vterm.contains (CReal.ofRat (prevTerm u)) ∧ vsum.contains (CReal.ofRat (psumFn u j.toNat))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vterm.contains 1))
    (htermStep : ∀ u : Rat, prevTerm u * (u * u) / (denom.toInt : Rat) =
      u ^ mDeg / (natFact mDeg : Rat))
    (hpsumSucc : ∀ u : Rat, psumFn u (j.toNat + 1) =
      if j.toNat % 2 = 1 then psumFn u j.toNat - u ^ mDeg / (natFact mDeg : Rat)
      else psumFn u j.toNat + u ^ mDeg / (natFact mDeg : Rat))
    (htail : ∀ u : Rat, u.abs < 1 →
      CReal.ofRat (-(u.abs ^ mDeg / (natFact mDeg : Rat))) ≤
        targetFn (CReal.ofRat u) - CReal.ofRat (psumFn u j.toNat) ∧
      targetFn (CReal.ofRat u) - CReal.ofRat (psumFn u j.toNat) ≤
        CReal.ofRat (u.abs ^ mDeg / (natFact mDeg : Rat)))
    (hml : (ArfAt stL (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
      ArbAt stL (w + 240#64) vu2 ⋆ ArbAt stL (w + 280#64) vterm ⋆ ArbAt stL sumPtr vsum ⋆
      Extra stL ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
      ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stL sOut cOut x (.ball bx) ⋆ R) ml)
    {Jbrk L : Cont [i64, i64]}
    (hJbrk : ∀ okB jB mB, ScTaylorPost ctx poolPtr scrPtr w sumPtr sOut cOut x st0 scrCap bx mv rv
      vu2 Extra R targetFn okB mB → Jbrk (okB, jB, ()) mB)
    (hBack : ∀ (okN : BitVec 64) (mN : Mem 64) (stN : PoolState) (vterm' vsum' : ArbVal),
      j.toNat < maxJ.toNat → stN.Wf → st0.Extends stN → (okN = 0#64 ∨ okN = 1#64) →
      (okN = 1#64 → (∀ u : Rat, mv = .finite u →
          vterm'.contains (CReal.ofRat (u ^ mDeg / (natFact mDeg : Rat))) ∧
          vsum'.contains (CReal.ofRat (psumFn u (j.toNat + 1)))) ∧
        ((∀ u : Rat, mv ≠ .finite u) → vterm' = .indet)) →
      ScTaylorMem ctx poolPtr scrPtr w sumPtr sOut cOut x stN scrCap bx mv rv vu2 vterm' vsum'
        Extra R okN mN → L (okN, j + 1#64, ()) mN)
    {eIter : Expr Val Cont rs}
    (heIter : ∀ m', wp Γ Q X (scTaylorBodyExpr ctx scrPtr w sumPtr wp_ j maxJ stopExp denom Jbrk L)
      m' → wp Γ Q X eIter m') :
    wp Γ Q X eIter ml := by
  refine heIter ml ?_; unfold scTaylorBodyExpr
  have hFailT : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (region scrPtr 48 ⋆ region w 480 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
        OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stF sOut cOut x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump Jbrk (Arg.imm 0#64, Arg.var j, ())) mF := fun stF mF hwfF hExtF hmF => by
    wp_unfold; exact hJbrk 0#64 j mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by simp only [ne01_tr, ↓reduceIte]; framecalc using hmF⟩
  ne_at h76 hml ml (w + 280#64) (w + 240#64)
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 528#64, stL, scrCap - 528, vterm, vu2, _, hwfL,
    by unfold ArbBinPre; simp only [↓reduceIte, h76]; framecalc using hml,
    fun ok1a st1a vterm1 mL1 _ hwf1a hExt1a => ?_⟩
  constructor
  · intro h1 hmulT _ hmL1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := hmL1; bin_left h h76 mL1
    have h := monoArfTr hExt1a (by framecalc using h : (ArfAt stL (w + 160#64) _ ⋆ _) mL1)
    mono_arb h hExt1a mL1 sumPtr
    have h := sep_mono (P' := Extra st1a) (fun _ => hExtraMono hExt1a)
      (by framecalc using h : (Extra stL ⋆ _) mL1)
    mono_sc h hExt1a mL1
    have hmUD := arbUnaryPre_of_eq (by
      framecalc using h : (ArbAt st1a (w + 280#64) vterm1 ⋆ _) mL1)
    refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 528#64, st1a, scrCap - 528, vterm1, _, hwf1a,
      by framecalc using hmUD, fun ok1b st1b vterm2 mL2 _ hwf1b hExt1b => ?_⟩
    have hExtL2 := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1a hExt1b)
    constructor
    · intro h1 hdivT hmL2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := hmL2; rest_eq h mL2
      have h := monoArfTr hExt1b (by framecalc using h : (ArfAt st1a (w + 160#64) _ ⋆ _) mL2)
      mono_arb h hExt1b mL2 (w + 240#64); mono_arb h hExt1b mL2 sumPtr
      have h := sep_mono (P' := Extra st1b) (fun _ => hExtraMono hExt1b)
        (by framecalc using h : (Extra st1a ⋆ _) mL2)
      mono_sc h hExt1b mL2
      have ht2Fin : ∀ u : Rat, mv = .finite u →
          vterm2.contains (CReal.ofRat (u ^ mDeg / (natFact mDeg : Rat))) := fun u hmu => by
        have h1' := hmulT _ _ (hinvL.1 u hmu).1 (huSpec.1 u hmu).2 trivial; dsimp only at h1'
        have h2' := hdivT _ h1' hdenNe
        rw [← CReal.ofRat_mul, ← CReal.ofRat_div, htermStep u] at h2'; exact h2'
      have ht2NonFin : (∀ u : Rat, mv ≠ .finite u) → vterm2 = .indet := fun hnf => by
        refine arbVal_eq_indet_of_all fun r => ?_
        have hdNe : CReal.ofRat (denom.toInt : Rat) ≠ 0 := fun h0 => by
          have hq : (denom.toInt : Rat) = 0 := CReal.ofRat_inj.mp (h0.trans CReal.ofRat_zero.symm)
          have : (denom.toInt : Rat) ≠ 0 := by
            intro hz; apply hdenNe; exact Rat.intCast_inj.mp (hz.trans Rat.intCast_zero.symm)
          exact this hq
        have h1' : vterm1.contains (r * CReal.ofRat (denom.toInt : Rat)) := by
          have h := hmulT 1 (r * CReal.ofRat (denom.toInt : Rat)) (hinvL.2 hnf)
            (by rw [huSpec.2 hnf]; trivial) trivial
          dsimp only at h; rwa [CReal.one_mul] at h
        have h2' := hdivT _ h1' hdenNe
        rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hdNe, CReal.mul_one] at h2'
      obtain ⟨_, _, _, hmL2U⟩ := arbCtxPtrs_unpack (by
        framecalc using h : (ArbCtxPtrs ctx poolPtr st1b (scrPtr + 528#64) (scrCap - 528) ⋆ _) mL2)
      obtain ⟨mvt2, rvt2, hrelT2_raw, hmL2sp⟩ :=
        arb_at_unpack (by framecalc using hmL2U : (ArbAt st1b (w + 280#64) vterm2 ⋆ _) mL2)
      have hrelT2 : ArbValRelTr vterm2 mvt2 rvt2 := by cases vterm2 <;> exact hrelT2_raw
      step_load; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmL2sp), ?_⟩
      refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨st1b, mvt2, _, hwf1b, ArfReads.of_arfAt (by framecalc using hmL2sp),
        by framecalc using hmL2sp, fun vtm mL3 hmagT _ hmL3 => ?_⟩
      dsimp only; step_add
      refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hmL3))
        (MagReads.of_magAt (by framecalc using hmL3))
        (toMagSlotTr (by framecalc using hmL3 : (MagAt (scrPtr + 32#64) vtm ⋆ _) mL3))
        fun vtb mL4 htbAdd hmL4 => ?_
      have hmL4p := arb_at_pack (v := vterm2) (by cases vterm2 <;> exact hrelT2)
        (by framecalc using hmL4 :
          (ArfAt st1b (w + 280#64) mvt2 ⋆ MagAt (w + 280#64 + 24#64) rvt2 ⋆ _) mL4)
      have hmL4C := scCtx_pack mL4 hcap2 hpos2 hfit2 (by framecalc using hmL4p)
      obtain ⟨tbm, tbe, hwfTb, hvalTb, hldTb0, hldTb1⟩ := MagReads.load_pair
        (MagReads.of_magAt (by framecalc using hmL4C : (MagAt (scrPtr + 32#64) vtb ⋆ _) mL4))
      have htbIndet : vterm2 = .indet → vtb = none := fun hi => by
        rw [hi] at hrelT2; rcases hrelT2 with hnf' | hrn
        · have hvmN : vtm = none := by
            cases mvt2 with
            | finite q => exact absurd rfl (hnf' q)
            | posInf | negInf | nan => cases vtm <;> simp [ArfVal.absMagOpt, magLe] at hmagT ⊢
          subst hvmN; cases rvt2 <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢
        · subst hrn; cases vtm <;> cases vtb <;> simp [magAddOpt, magLe] at htbAdd ⊢
      have htbFin : ∀ u : Rat, mv = .finite u →
          magLe (some (u.abs ^ mDeg / (natFact mDeg : Rat))) vtb := fun u hmu => by
        have h1 := arb_bound_abs_of_ball (ht2Fin u hmu)
          (fun b hb => by subst hb; obtain ⟨rfl, rfl⟩ := hrelT2; exact hmagT)
          (fun b hb => by subst hb; obtain ⟨rfl, rfl⟩ := hrelT2; exact htbAdd) htbIndet
        rwa [rat_div_fact_abs] at h1
      have htbNonFin : (∀ u : Rat, mv ≠ .finite u) → vtb = none := fun hnf =>
        htbIndet (ht2NonFin hnf)
      refine wp_join0_same True ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]
        step_add; step_add
        refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmL4C))
          (by framecalc using hmL4C) fun vsum' mL5 hadd hnone hind hmL5 => ?_
        have h := hmL5; drop_mag h mL5 (scrPtr + 32#64); drop_arb h mL5 (w + 280#64)
        wp_unfold; refine hJbrk 1#64 j mL5 ⟨st1b, vsum', hwf1b, hExtL2, Or.inr rfl,
          fun _ => ⟨fun u hmu => sc_taylor_tail_sound hadd hnone hind (huSpec.1 u hmu).1 hm2 hmHi
            hwfTb hvalTb (htbFin u hmu) (hinvL.1 u hmu).2 (htail u),
            fun hnf => hnone (htbNonFin hnf)⟩, by simp only [↓reduceIte]; framecalc using h⟩
      intro _ hJstop; wp_unfold
      refine ⟨tbm, hldTb0, ?_⟩; fbranch hm0 hmNz; · exact hJstop trivial
      refine ⟨tbe, hldTb1, ?_⟩; fbranch heLe heGt; · exact hJstop trivial
      fbranch hjGe hjLt; · exact hJstop trivial
      ne_at hsNeT hmL4C mL4 sumPtr (w + 280#64)
      refine wp_join_vars1 (fun ok2 mL5 => ∃ (st2' : PoolState) (vsum' : ArbVal),
          st2'.Wf ∧ st1b.Extends st2' ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
          (ok2 = 1#64 → ∀ u : Rat, mv = .finite u →
            vsum'.contains (CReal.ofRat (psumFn u (j.toNat + 1)))) ∧
          ScTaylorMem ctx poolPtr scrPtr w sumPtr sOut cOut x st2' scrCap bx mv rv vu2 vterm2 vsum'
            Extra R ok2 mL5)
        (fun _ ok2 mL5 ⟨st2', vsum', hwf2', hExt2', hok201', hsum', hmL5⟩ => by
          dsimp only [Blocks.get_here]; wp_unfold
          exact hBack ok2 mL5 st2' vterm2 vsum' hjLt hwf2' (PoolState.Extends.trans hExtL2 hExt2')
            hok201' (fun h1 => ⟨fun u hmu => ⟨ht2Fin u hmu, hsum' h1 u hmu⟩, ht2NonFin⟩) hmL5) ?_
      intro Js' hJs
      have hStep : ∀ (ok2 : BitVec 64) (st2' : PoolState) (vsum' : ArbVal) (mL5 : Mem 64),
          st2'.Wf → st1b.Extends st2' →
          (ok2 = 1#64 → (∀ u : Rat, mv = .finite u →
              vsum'.contains (CReal.ofRat (psumFn u (j.toNat + 1)))) →
            (ArbCtxPtrs ctx poolPtr st2' (scrPtr + 528#64) (scrCap - 528) ⋆
              ArbAt st2' sumPtr vsum' ⋆ ArbBinRest st2' sumPtr sumPtr (w + 280#64) vsum vterm2 ⋆
              ArfAt st1b (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
              ArbAt st1b (w + 240#64) vu2 ⋆ Extra st1b ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
              MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆ ScBase w ⋆ ArbSlot (w + 200#64) ⋆
              ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64) ⋆ OptArbSlot sOut ⋆ OptArbSlot cOut ⋆
              ArbSinCosRest st1b sOut cOut x (.ball bx) ⋆ R) mL5 →
            wp Γ Q X (.jump Js' (Arg.var 1#64, ())) mL5) ∧
          (ok2 = 0#64 →
            (ArbCtxPtrs ctx poolPtr st2' (scrPtr + 528#64) (scrCap - 528) ⋆ ArbSlot sumPtr ⋆
              ArbBinRest st2' sumPtr sumPtr (w + 280#64) vsum vterm2 ⋆
              ArfAt st1b (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
              ArbAt st1b (w + 240#64) vu2 ⋆ Extra st1b ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
              MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆ ScBase w ⋆ ArbSlot (w + 200#64) ⋆
              ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64) ⋆ OptArbSlot sOut ⋆ OptArbSlot cOut ⋆
              ArbSinCosRest st1b sOut cOut x (.ball bx) ⋆ R) mL5 →
            wp Γ Q X (.jump Js' (Arg.var 0#64, ())) mL5) := fun ok2 st2' vsum' mL5 hwf2' hExt2' =>
        ⟨fun _ hok hmL5 => by
          have h := hmL5; bin_left h hsNeT mL5
          have h := monoArfTr hExt2' (by framecalc using h : (ArfAt st1b (w + 160#64) _ ⋆ _) mL5)
          mono_arb h hExt2' mL5 (w + 240#64)
          have h := sep_mono (P' := Extra st2') (fun _ => hExtraMono hExt2')
            (by framecalc using h : (Extra st1b ⋆ _) mL5)
          mono_sc h hExt2' mL5; drop_mag h mL5 (scrPtr + 32#64)
          wp_unfold; exact hJs 1#64 mL5 ⟨st2', vsum', hwf2', hExt2', Or.inr rfl, fun _ => hok,
            by unfold ScTaylorMem; simp only [↓reduceIte]; framecalc using h⟩,
         fun _ hmL5 => by
          have h := hmL5; bin_left h hsNeT mL5; mono_sc h hExt2' mL5
          unpack_arb h mL5 (w + 160#64)
          drop_mag h mL5 (scrPtr + 16#64); drop_mag h mL5 (scrPtr + 32#64)
          drop_arb h mL5 (w + 240#64); drop_arb h mL5 (w + 280#64)
          have h := hExtraSlot (by framecalc using h : (Extra st1b ⋆ ArbSlot sumPtr ⋆ _) mL5)
          wp_unfold; exact hJs 0#64 mL5 ⟨st2', .indet, hwf2', hExt2', Or.inl rfl,
            fun h => absurd h (by decide), by
              unfold ScTaylorMem; simp only [ne01_tr, ↓reduceIte]; to_reg_base scrPtr w mL5 h⟩⟩
      fbranch hodd heven
      · have hmod1 : j.toNat % 2 = 1 := by
          have : (j &&& 1#64).toNat ≠ 0 := fun h0 => hodd (BitVec.eq_of_toNat_eq h0)
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod] at this; omega
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 528#64, st1b, scrCap - 528, vsum, vterm2, _, hwf1b,
          by unfold ArbBinPre; simp only [↓reduceIte, hsNeT]; framecalc using hmL4C,
          fun ok2 st2' vsum' mL5 _ hwf2' hExt2' =>
          ⟨fun h1 hsub _ hmL5 => by
            subst h1; dsimp only; refine (hStep 1#64 st2' vsum' mL5 hwf2' hExt2').1 rfl
              (fun u hmu => ?_) (by framecalc using hmL5)
            rw [hpsumSucc u]; simp only [hmod1, ↓reduceIte, CReal.ofRat_sub]
            exact hsub _ _ (hinvL.1 u hmu).2 (ht2Fin u hmu) trivial,
           fun h0 hmL5 => by
            subst h0; dsimp only
            exact (hStep 0#64 st2' vsum' mL5 hwf2' hExt2').2 rfl (by framecalc using hmL5)⟩⟩
      · have hmod0 : j.toNat % 2 = 0 := by
          have := congrArg BitVec.toNat heven
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
            show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at this; exact this
        refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 528#64, st1b, scrCap - 528, vsum, vterm2, _, hwf1b,
          by unfold ArbBinPre; simp only [↓reduceIte, hsNeT]; framecalc using hmL4C,
          fun ok2 st2' vsum' mL5 _ hwf2' hExt2' =>
          ⟨fun h1 hadd _ hmL5 => by
            subst h1; dsimp only; refine (hStep 1#64 st2' vsum' mL5 hwf2' hExt2').1 rfl
              (fun u hmu => ?_) (by framecalc using hmL5)
            rw [hpsumSucc u, ite_eq_right (by omega), CReal.ofRat_add]
            exact hadd _ _ (hinvL.1 u hmu).2 (ht2Fin u hmu) trivial,
           fun h0 hmL5 => by
            subst h0; dsimp only
            exact (hStep 0#64 st2' vsum' mL5 hwf2' hExt2').2 rfl (by framecalc using hmL5)⟩⟩
    · intro h0 hmL2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := hmL2; rest_eq h mL2; mono_sc h hExt1b mL2; unpack_arb h mL2 (w + 160#64)
      drop_mag h mL2 (scrPtr + 16#64); drop_arb h mL2 (w + 240#64); drop_arb h mL2 sumPtr
      have h := hExtraSlot (by framecalc using h : (Extra st1a ⋆ ArbSlot sumPtr ⋆ _) mL2)
      exact hFailT st1b mL2 hwf1b hExtL2 (by to_reg_base scrPtr w mL2 h)
  · intro h0 hmL1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := hmL1; bin_left h h76 mL1; mono_sc h hExt1a mL1; unpack_arb h mL1 (w + 160#64)
    drop_mag h mL1 (scrPtr + 16#64); drop_arb h mL1 (w + 240#64); drop_arb h mL1 sumPtr
    have h := hExtraSlot (by framecalc using h : (Extra stL ⋆ ArbSlot sumPtr ⋆ _) mL1)
    exact hFailT st1a mL1 hwf1a (PoolState.Extends.trans hExtL hExt1a)
      (by to_reg_base scrPtr w mL1 h)

/-- Unified Taylor loop wrapper shared by both `sin` and `cos` in `arb_sin_cos`. -/
private theorem sc_taylor_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st0 : PoolState} {ctx poolPtr scrPtr w sumPtr sOut cOut x wp_ ok0 maxJ stopExp : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {mv : ArfVal} {rv : Option Rat} {vu2 vt0 vs0 : ArbVal}
    {Extra : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {targetFn : CReal → CReal} {psumFn : Rat → Nat → Rat} {termFn : Rat → Nat → Rat}
    {degFn : Nat → Nat} {denomFn : BitVec 64 → BitVec 64}
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSub : Γ.Has "arb_sub" arbSubFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hmaxJHi : maxJ.toNat ≤ 2 ^ 29) (hwf0 : st0.Wf) (hok001 : ok0 = 0#64 ∨ ok0 = 1#64)
    (hExtraMono : ∀ {s1 s2 m'}, s1.Extends s2 → Extra s1 m' → Extra s2 m')
    (hExtraSlot : ∀ {s m' P}, (Extra s ⋆ ArbSlot sumPtr ⋆ P) m' →
      (ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ P) m')
    (huSpec : ok0 = 1#64 → (∀ u : Rat, mv = .finite u →
        (u.abs < 1 ∨ dyadicVal 1 (magExpBound - 1) ≤ u.abs) ∧ vu2.contains (CReal.ofRat (u * u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vu2 = .indet))
    (hInit : ok0 = 1#64 → (∀ u : Rat, mv = .finite u →
        vt0.contains (CReal.ofRat (termFn u 1)) ∧ vs0.contains (CReal.ofRat (psumFn u 1))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vt0.contains 1))
    (hDeg : ∀ j : Nat, 1 ≤ j → j ≤ maxJ.toNat + 1 → 2 ≤ degFn j ∧ degFn j ≤ 2 ^ 30)
    (hDenNe : ∀ j : BitVec 64, 1 ≤ j.toNat → j.toNat ≤ maxJ.toNat + 1 → (denomFn j).toInt ≠ 0)
    (hStep : ∀ (j : BitVec 64) (u : Rat), 1 ≤ j.toNat → j.toNat ≤ maxJ.toNat + 1 →
      termFn u j.toNat * (u * u) / ((denomFn j).toInt : Rat) =
        u ^ degFn j.toNat / (natFact (degFn j.toNat) : Rat))
    (hTermNext : ∀ (j : Nat) (u : Rat), 1 ≤ j →
      termFn u (j + 1) = u ^ degFn j / (natFact (degFn j) : Rat))
    (hPsumSucc : ∀ (j : Nat) (u : Rat), psumFn u (j + 1) =
      if j % 2 = 1 then psumFn u j - u ^ degFn j / (natFact (degFn j) : Rat)
      else psumFn u j + u ^ degFn j / (natFact (degFn j) : Rat))
    (hTail : ∀ (j : Nat) (u : Rat), 1 ≤ j → u.abs < 1 →
      CReal.ofRat (-(u.abs ^ degFn j / (natFact (degFn j) : Rat))) ≤
        targetFn (CReal.ofRat u) - CReal.ofRat (psumFn u j) ∧
      targetFn (CReal.ofRat u) - CReal.ofRat (psumFn u j) ≤
        CReal.ofRat (u.abs ^ degFn j / (natFact (degFn j) : Rat)))
    (hm0 : ScTaylorMem ctx poolPtr scrPtr w sumPtr sOut cOut x st0 scrCap bx mv rv vu2 vt0 vs0
      Extra R ok0 m0)
    {eLoop : Expr Val Cont rs} {eAfter : Tup Val [i64, i64] → Expr Val Cont rs}
    {eBody : Tup Cont [[i64, i64]] → Tup Cont [[i64, i64]] → Tup Val [i64, i64] → Expr Val Cont rs}
    (heLoop : ∀ m', wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => .cons (fun vs => eAfter vs) .nil)
      (fun Jbrk => .group (sig := [[i64, i64]])
        (fun L => .cons (fun vs =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var vs.1) (Arg.imm 0#64))
            fun c => Expr.jnz (Arg.var c.1) (eBody Jbrk L vs)
              (.jump Jbrk.1 (Arg.var vs.1, Arg.var vs.2.1, ()))) .nil)
        (fun L => .jump L.1 (Arg.var ok0, Arg.imm 1#64, ())))) m' → wp Γ Q X eLoop m')
    (heBody : ∀ (Jbrk L : Tup Cont [[i64, i64]]) (j : BitVec 64) m',
      wp Γ Q X (scTaylorBodyExpr ctx scrPtr w sumPtr wp_ j maxJ stopExp (denomFn j) Jbrk.1 L.1)
        m' → wp Γ Q X (eBody Jbrk L (1#64, j, ())) m')
    (hAfter : ∀ (okB jB : BitVec 64) (mB : Mem 64), (okB = 1#64 → ok0 = 1#64) →
      ScTaylorPost ctx poolPtr scrPtr w sumPtr sOut cOut x st0 scrCap bx mv rv vu2 Extra R
        targetFn okB mB → wp Γ Q X (eAfter (okB, jB, ())) mB) :
    wp Γ Q X eLoop m0 := by
  refine heLoop m0 ?_
  refine wp_join_vars2 (fun okB _ mB => (okB = 1#64 → ok0 = 1#64) ∧
      ScTaylorPost ctx poolPtr scrPtr w sumPtr sOut cOut x st0 scrCap bx mv rv vu2 Extra R
        targetFn okB mB)
    (fun _ okB jB mB ⟨h10, hP⟩ => by dsimp only [Blocks.get_here]; exact hAfter okB jB mB h10 hP) ?_
  intro Jbrk hJbrk
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas vs ml =>
    ∃ (stL : PoolState) (vterm vsum : ArbVal),
      stL.Wf ∧ st0.Extends stL ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧ (vs.1 = 1#64 → ok0 = 1#64) ∧
      1 ≤ vs.2.1.toNat ∧ vs.2.1.toNat ≤ maxJ.toNat + 1 ∧ meas = maxJ.toNat + 1 - vs.2.1.toNat ∧
      (vs.1 = 1#64 → (∀ u : Rat, mv = .finite u →
          vterm.contains (CReal.ofRat (termFn u vs.2.1.toNat)) ∧
          vsum.contains (CReal.ofRat (psumFn u vs.2.1.toNat))) ∧
        ((∀ u : Rat, mv ≠ .finite u) → vterm.contains 1)) ∧
      ScTaylorMem ctx poolPtr scrPtr w sumPtr sOut cOut x stL scrCap bx mv rv vu2 vterm vsum
        Extra R vs.1 ml
  refine wp_loop_group Inv ?_ ?_
  · rintro L _ ⟨ok, j, ⟨⟩⟩ ml hBack
      ⟨stL, vterm, vsum, hwfL, hExtL, hok01, hokL0, hj1, hjLe, rfl, hinvL, hml⟩
    dsimp only [Blocks.get_here] at hokL0 hj1 hjLe hinvL hBack ⊢
    fbranch hokNz hok0; rotate_left
    · change ok = 0#64 at hok0; subst hok0
      unfold ScTaylorMem at hml
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
      wp_unfold; exact hJbrk 0#64 j ml ⟨fun h => absurd h (by decide),
        stL, .indet, hwfL, hExtL, Or.inl rfl, fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
    have hok1 : ok = 1#64 := hok01.resolve_left hokNz; subst hok1
    unfold ScTaylorMem at hml; simp only [↓reduceIte] at hml
    have hok0Eq : ok0 = 1#64 := hokL0 rfl
    exact sc_taylor_iter_wp (w := w) (sumPtr := sumPtr) (wp_ := wp_) (j := j) (maxJ := maxJ)
      (stopExp := stopExp) (denom := denomFn j) (mDeg := degFn j.toNat) (Extra := Extra)
      (targetFn := targetFn) (psumFn := psumFn) (prevTerm := fun u => termFn u j.toNat)
      hMul hDivSi hGetMag hMagAdd hSub hAdd hcap2 hpos2 hfit2 hwfL hExtL
      (hDeg j.toNat hj1 hjLe).1 (hDeg j.toNat hj1 hjLe).2 (hDenNe j hj1 hjLe)
      (fun he h => hExtraMono he h) (fun h => hExtraSlot h) (huSpec hok0Eq) (hinvL rfl)
      (fun u => hStep j u hj1 hjLe) (hPsumSucc j.toNat) (hTail j.toNat · hj1) hml
      (fun okB jB mB hP => hJbrk okB jB mB ⟨fun _ => hok0Eq, hP⟩)
      (fun okN mN stN vt' vs' hjLt hwfN hExtN hokN01 hinvN hmN => by
        have hj1' : (j + 1#64).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact hBack (maxJ.toNat + 1 - (j + 1#64).toNat) (okN, j + 1#64, ()) mN (by rw [hj1']; omega)
          ⟨stN, vt', vs', hwfN, hExtN, hokN01, fun _ => hok0Eq, by dsimp only; omega,
            by dsimp only; omega, rfl, fun h1 => ⟨fun u hmu => by
              dsimp only; rw [hj1', hTermNext j.toNat u hj1]; exact (hinvN h1).1 u hmu,
              fun hnf => by rw [(hinvN h1).2 hnf]; trivial⟩, hmN⟩)
      (heBody (Jbrk, ()) (L, ()) j)
  · intro _ hL; wp_unfold
    refine hL maxJ.toNat (ok0, 1#64, ()) m0 ⟨st0, vt0, vs0, hwf0, PoolState.Extends.refl st0,
      hok001, fun h => h, by dsimp only; decide,
      by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
      by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
      fun h1 => by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hInit h1, hm0⟩

private abbrev ScQuadPost (ctx poolPtr scrPtr w sOut cOut x : BitVec 64) (st4 : PoolState)
    (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) (ok5 : BitVec 64) (mQ1 : Mem 64) : Prop :=
  ∃ (st5 : PoolState) (vrs vrc : ArbVal),
    st5.Wf ∧ st4.Extends st5 ∧ (ok5 = 0#64 ∨ ok5 = 1#64) ∧
    (ok5 = 1#64 → vrs.contains (cSin (CReal.ofRat bx.mid)) ∧
      vrc.contains (cCos (CReal.ofRat bx.mid))) ∧
    ((if ok5 = 1#64 then
        ArbAt st5 (w + 400#64) vrs ⋆ ArbAt st5 (w + 440#64) vrc ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st5 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st5 sOut cOut x (.ball bx) ⋆ R) mQ1
private theorem sc_quadrant_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st4 : PoolState} {ctx poolPtr scrPtr w sOut cOut x k ok4 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vr vsv vcv : ArbVal} {mv : ArfVal} {rv : Option Rat} {rTarget : CReal}
    {R : Mem 64 → Prop} {mQ0 : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hNeg : Γ.Has "arb_neg" arbNegFullSpec)
    (hcap2 : scrCap - 528 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 528#64).toNat)
    (hfit2 : (scrPtr + 528#64).toNat + (scrCap - 528) < 2 ^ 64)
    (hwf4 : st4.Wf) (hok401 : ok4 = 0#64 ∨ ok4 = 1#64)
    (hθEq : rTarget + CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi) =
      CReal.ofRat bx.mid)
    (hrel : ArbValRelTr vr mv rv) (hvrIn : ok4 = 1#64 → vr.contains rTarget)
    (hsvSpec : ok4 = 1#64 → (∀ u : Rat, mv = .finite u → vsv.contains (cSin (CReal.ofRat u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vsv = .indet))
    (hcvSpec : ok4 = 1#64 → (∀ u : Rat, mv = .finite u → vcv.contains (cCos (CReal.ofRat u))) ∧
      ((∀ u : Rat, mv ≠ .finite u) → vcv = .indet))
    (hmQ0 : ((if ok4 = 1#64 then
        ArfAt st4 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st4 (w + 320#64) vsv ⋆ ArbAt st4 (w + 360#64) vcv ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st4 sOut cOut x (.ball bx) ⋆ R) mQ0)
    {Jq : Cont [i64]} {eQuad : Expr Val Cont rs}
    (heQuad : ∀ m', wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
      (Arg.var ok4) (Arg.imm 0#64)) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 320#64)) (Arg.imm 24#64)) fun ps1 =>
         Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 320#64)) (Arg.imm 24#64)) fun ps2 =>
         Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 160#64)) (Arg.imm 24#64)) fun pr1 =>
         Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
           (Arg.var ps1.1, Arg.var ps2.1, Arg.var pr1.1, ()) fun _ =>
         Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 360#64)) (Arg.imm 24#64)) fun pc1 =>
         Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 360#64)) (Arg.imm 24#64)) fun pc2 =>
         Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 160#64)) (Arg.imm 24#64)) fun pr2 =>
         Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
           (Arg.var pc1.1, Arg.var pc2.1, Arg.var pr2.1, ()) fun _ =>
         Expr.let_ (op2 (OpCode.and i64) (Arg.var k) (Arg.imm 3#64)) fun q4 =>
         .group (sig := [[i64]])
           (fun _ => .cons (fun r => .jump Jq (Arg.var r.1, ())) .nil) fun Js0 =>
         Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var q4.1) (Arg.imm 0#64))
           fun c0 => Expr.jnz (Arg.var c0.1)
           (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
              (Arg.var (w + 400#64), Arg.var (w + 320#64), ()) fun _ =>
            Expr.call (as := [i64, i64]) (bs := []) "arb_set"
              (Arg.var (w + 440#64), Arg.var (w + 360#64), ()) fun _ =>
              .jump Js0.1 (Arg.var ok4, ()))
           (.group (sig := [[i64]]) (fun _ => .cons (fun r => .jump Js0.1 (Arg.var r.1, ())) .nil)
             fun Js1 =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var q4.1) (Arg.imm 1#64))
               fun c1 => Expr.jnz (Arg.var c1.1)
               (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
                  (Arg.var (w + 400#64), Arg.var (w + 360#64), ()) fun _ =>
                Expr.load (t := i64) (Arg.var ctx) fun vp =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
                  (Arg.var vp, Arg.var (w + 440#64), Arg.var (w + 320#64), ()) fun r =>
                  .jump Js1.1 (Arg.var r.1, ()))
               (.group (sig := [[i64]])
                  (fun _ => .cons (fun r => .jump Js1.1 (Arg.var r.1, ())) .nil) fun Js2 =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var q4.1) (Arg.imm 2#64))
                   fun c2 => Expr.jnz (Arg.var c2.1)
                   (.group (sig := [[i64]])
                     (fun _ => .cons (fun r => .jump Js2.1 (Arg.var r.1, ())) .nil) fun Js2a =>
                     Expr.load (t := i64) (Arg.var ctx) fun vp =>
                     Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
                       (Arg.var vp, Arg.var (w + 400#64), Arg.var (w + 320#64), ()) fun r1 =>
                     Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1)
                       (Arg.imm 0#64)) fun c1' => Expr.jnz (Arg.var c1'.1)
                         (.jump Js2a.1 (Arg.imm 0#64, ()))
                         (Expr.load (t := i64) (Arg.var ctx) fun vp =>
                          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
                            (Arg.var vp, Arg.var (w + 440#64), Arg.var (w + 360#64), ()) fun r2 =>
                          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var r2.1) (Arg.imm 0#64)) fun c2' =>
                            Expr.jnz (Arg.var c2'.1) (.jump Js2a.1 (Arg.imm 0#64, ()))
                              (.jump Js2a.1 (Arg.var ok4, ()))))
                   (Expr.load (t := i64) (Arg.var ctx) fun vp =>
                    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
                      (Arg.var vp, Arg.var (w + 400#64), Arg.var (w + 360#64), ()) fun r =>
                    Expr.call (as := [i64, i64]) (bs := []) "arb_set"
                      (Arg.var (w + 440#64), Arg.var (w + 320#64), ()) fun _ =>
                      .jump Js2.1 (Arg.var r.1, ())))))
        (.jump Jq (Arg.var ok4, ()))) m' → wp Γ Q X eQuad m')
    (hJq : ∀ ok5 mQ1, ScQuadPost ctx poolPtr scrPtr w sOut cOut x st4 scrCap bx R ok5 mQ1 →
      Jq (ok5, ()) mQ1) :
    wp Γ Q X eQuad mQ0 := by
  refine heQuad mQ0 ?_; fbranch hok4Nz hok40; rotate_left
  · change ok4 = 0#64 at hok40; subst hok40
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmQ0
    wp_unfold; exact hJq 0#64 mQ0 ⟨st4, .indet, .indet, hwf4, PoolState.Extends.refl st4,
      Or.inl rfl, fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmQ0⟩
  have hok4Eq : ok4 = 1#64 := hok401.resolve_left hok4Nz; subst hok4Eq
  simp only [↓reduceIte] at hmQ0
  step_add; step_add; step_add
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmQ0))
    (by framecalc using hmQ0) fun vsvW mQ0a haddS hnoneS hindS hmQ0a => ?_
  step_add; step_add; step_add
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmQ0a))
    (by framecalc using hmQ0a) fun vcvW mQ0b haddC hnoneC hindC hmQ0b => ?_
  have hscR : vsvW.contains (cSin rTarget) ∧ vcvW.contains (cCos rTarget) := by
    cases vr with
    | indet =>
      rcases hrel with hnf | hrn
      · rw [hindS ((hsvSpec rfl).2 hnf), hindC ((hcvSpec rfl).2 hnf)]; exact ⟨trivial, trivial⟩
      · rw [hnoneS hrn, hnoneC hrn]; exact ⟨trivial, trivial⟩
    | ball br =>
      obtain ⟨rfl, rfl⟩ := hrel
      refine sc_widen_lipschitz ((hsvSpec rfl).1 br.mid rfl) ((hcvSpec rfl).1 br.mid rfl)
        (fun qr hqr => by
          cases hqr; refine ⟨br.rad_nonneg, ?_⟩
          obtain ⟨h1, h2⟩ := hvrIn rfl; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
          exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩)
        haddS hnoneS hindS haddC hnoneC hindC
  have hmQ0s := hmQ0b; unpack_arb hmQ0s mQ0b (w + 160#64)
  ne_slot h10_8 hmQ0s mQ0b (w + 400#64) (w + 320#64)
  ne_slot h10_9 hmQ0s mQ0b (w + 400#64) (w + 360#64)
  ne_slot h11_8 hmQ0s mQ0b (w + 440#64) (w + 320#64)
  ne_slot h11_9 hmQ0s mQ0b (w + 440#64) (w + 360#64)
  have hFailPost : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st4.Extends stF →
      (region scrPtr 48 ⋆ region w 480 ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
        OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest stF sOut cOut x (.ball bx) ⋆ R) mF →
      ScQuadPost ctx poolPtr scrPtr w sOut cOut x st4 scrCap bx R 0#64 mF :=
    fun {stF _} hwfF hExtF hmF => ⟨stF, .indet, .indet, hwfF, hExtF, Or.inl rfl,
      fun h => absurd h (by decide), by simp only [ne01_tr, ↓reduceIte]; framecalc using hmF⟩
  try dsimp only [op2]
  rw [wp_let_and_eq]; dsimp only [Ty.hasFloat, Arg.val, lift2]; try rw [if_false_eq_true_tr]
  refine wp_join_vars1 _ (fun _ ok5 mQ1 hP => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJq ok5 mQ1 hP) ?_
  intro _ hJq; fbranch hq0 hqNe0
  · change (k &&& 3#64) = 0#64 at hq0
    pre_disj hmS0 h10_8 hmQ0s mQ0b (w + 400#64) (w + 320#64)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vsvW, _, hwf4, by framecalc using hmS0, fun m1 hm1 => ?_⟩; dsimp only
    have hm1u := hm1; rest_disj hm1u h10_8 m1
    pre_disj hmS1 h11_9 hm1u m1 (w + 440#64) (w + 360#64)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vcvW, _, hwf4, by framecalc using hmS1, fun m2 hm2 => ?_⟩; dsimp only
    have h := hm2; rest_disj h h11_9 m2; drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64)
    wp_unfold; exact hJq 1#64 m2 ⟨st4, vsvW, vcvW, hwf4, PoolState.Extends.refl st4, Or.inr rfl,
      fun _ => by rw [← hθEq]; exact sc_quadrant_sound hscR.1 hscR.2 (Or.inl ⟨hq0, rfl, rfl⟩),
      by simp only [↓reduceIte]; framecalc using h⟩
  refine wp_join_vars1 _ (fun _ ok5 mQ1 hP => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJq ok5 mQ1 hP) ?_
  intro _ hJq; fbranch hq1 hqNe1
  · change (k &&& 3#64) = 1#64 at hq1
    pre_disj hmS0 h10_9 hmQ0s mQ0b (w + 400#64) (w + 360#64)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vcvW, _, hwf4, by framecalc using hmS0, fun m1 hm1 => ?_⟩; dsimp only
    have hm1u := hm1; rest_disj hm1u h10_9 m1
    obtain ⟨_, _, _, hm1U⟩ := arbCtxPtrs_unpack (by
      framecalc using hm1u : (ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆ _) m1)
    pre_disj hmN h11_8 hm1U m1 (w + 440#64) (w + 320#64)
    wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vsvW, _, hwf4, by framecalc using hmN, fun okN st5 m2 _ hwf5 hExt5 => ?_⟩
    constructor
    · intro h1 hm2; subst h1; dsimp only
      have h := hm2; rest_disj h h11_8 m2
      have h := scCtx_pack m2 hcap2 hpos2 hfit2 (by framecalc using h)
      mono_arb h hExt5 m2 (w + 400#64); mono_sc h hExt5 m2
      drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64)
      wp_unfold; exact hJq 1#64 m2 ⟨st5, vcvW, vsvW.neg, hwf5, hExt5, Or.inr rfl, fun _ => by
          rw [← hθEq]; exact sc_quadrant_sound hscR.1 hscR.2 (Or.inr (Or.inl ⟨hq1, rfl, rfl⟩)),
        by simp only [↓reduceIte]; framecalc using h⟩
    · intro h0 hm2; subst h0; dsimp only
      have h := hm2; rest_disj h h11_8 m2
      have h := scCtx_pack m2 hcap2 hpos2 hfit2 (by framecalc using h)
      mono_sc h hExt5 m2; drop_mag h m2 (scrPtr + 16#64)
      drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64); drop_arb h m2 (w + 400#64)
      wp_unfold; exact hJq 0#64 m2 (hFailPost hwf5 hExt5 (by to_reg_base scrPtr w m2 h))
  refine wp_join_vars1 _ (fun _ ok5 mQ1 hP => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJq ok5 mQ1 hP) ?_
  intro Js2 hJq; fbranch hq2 hqNe2
  · change (k &&& 3#64) = 2#64 at hq2
    refine wp_join_vars1 _ (fun _ ok5 mQ1 hP => by
      dsimp only [Blocks.get_here]; wp_unfold; exact hJq ok5 mQ1 hP) ?_
    intro _ hJq
    obtain ⟨_, _, _, hmQ0U⟩ := arbCtxPtrs_unpack (by
      framecalc using hmQ0s :
        (ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆ _) mQ0b)
    pre_disj hmN1 h10_8 hmQ0U mQ0b (w + 400#64) (w + 320#64)
    step_load; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmQ0U), ?_⟩
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vsvW, _, hwf4, by framecalc using hmN1, fun okN1 st4a m1 _ hwf4a hExt4a => ?_⟩
    constructor
    · intro h1 hm1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := hm1; rest_disj h h10_8 m1; mono_arb h hExt4a m1 (w + 360#64); mono_sc h hExt4a m1
      pre_disj hmN2 h11_9 h m1 (w + 440#64) (w + 360#64)
      wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using h), ?_⟩
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st4a, vcvW, _, hwf4a, by framecalc using hmN2, fun okN2 st5 m2 _ hwf5 hExt5 => ?_⟩
      have hExt45 := PoolState.Extends.trans hExt4a hExt5
      constructor
      · intro h1 hm2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := hm2; rest_disj h h11_9 m2
        have h := scCtx_pack m2 hcap2 hpos2 hfit2 (by framecalc using h)
        mono_arb h hExt5 m2 (w + 400#64); mono_sc h hExt5 m2
        drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64)
        wp_unfold; exact hJq 1#64 m2 ⟨st5, vsvW.neg, vcvW.neg, hwf5, hExt45, Or.inr rfl, fun _ => by
            rw [← hθEq]
            exact sc_quadrant_sound hscR.1 hscR.2 (Or.inr (Or.inr (Or.inl ⟨hq2, rfl, rfl⟩))),
          by simp only [↓reduceIte]; framecalc using h⟩
      · intro h0 hm2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := hm2; rest_disj h h11_9 m2
        have h := scCtx_pack m2 hcap2 hpos2 hfit2 (by framecalc using h)
        mono_sc h hExt5 m2; drop_mag h m2 (scrPtr + 16#64)
        drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64); drop_arb h m2 (w + 400#64)
        wp_unfold; exact hJq 0#64 m2 (hFailPost hwf5 hExt45 (by to_reg_base scrPtr w m2 h))
    · intro h0 hm1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := hm1; rest_disj h h10_8 m1
      have h := scCtx_pack m1 hcap2 hpos2 hfit2 (by framecalc using h); mono_sc h hExt4a m1
      drop_mag h m1 (scrPtr + 16#64); drop_arb h m1 (w + 320#64); drop_arb h m1 (w + 360#64)
      wp_unfold; exact hJq 0#64 m1 (hFailPost hwf4a hExt4a (by to_reg_base scrPtr w m1 h))
  · have hq3 : (k &&& 3#64) = 3#64 := by
      have hlt : (k &&& 3#64).toNat < 4 := by
        rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h0 : (k &&& 3#64).toNat ≠ 0 := fun h => hqNe0 (BitVec.eq_of_toNat_eq h)
      have h1 : (k &&& 3#64).toNat ≠ 1 := fun h => hqNe1 (BitVec.eq_of_toNat_eq h)
      have h2 : (k &&& 3#64).toNat ≠ 2 := fun h => hqNe2 (BitVec.eq_of_toNat_eq h)
      exact BitVec.eq_of_toNat_eq (by rw [show (3#64 : BitVec 64).toNat = 3 from rfl]; omega)
    obtain ⟨_, _, _, hmQ0U⟩ := arbCtxPtrs_unpack (by
      framecalc using hmQ0s :
        (ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆ _) mQ0b)
    pre_disj hmN h10_9 hmQ0U mQ0b (w + 400#64) (w + 360#64)
    step_load; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmQ0U), ?_⟩
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, vcvW, _, hwf4, by framecalc using hmN, fun okN st5 m1 _ hwf5 hExt5 => ?_⟩
    have hSet3 : ∀ {P : Mem 64 → Prop} {okV : BitVec 64}
        (hm1 : (P ⋆ ArbUnaryRest st5 (w + 400#64) (w + 360#64) vcvW ⋆
          cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 528#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 528)) ⋆ BiPool.At poolPtr st5 ⋆
          region (scrPtr + 528#64) (scrCap - 528) ⋆ ArbAt st4 (w + 320#64) vsvW ⋆
          MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
          ScBase w ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
          ArbSlot (w + 280#64) ⋆ ArbSlot (w + 440#64) ⋆ OptArbSlot sOut ⋆ OptArbSlot cOut ⋆
          ArbSinCosRest st4 sOut cOut x (.ball bx) ⋆ R) m1)
        (hDone : ∀ m2, (P ⋆ ArbAt st5 (w + 440#64) vsvW ⋆ ArbCtxPtrs ctx poolPtr st5
            (scrPtr + 528#64) (scrCap - 528) ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
            MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ ScBase w ⋆ ArbSlot (w + 160#64) ⋆
            ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
            ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ OptArbSlot sOut ⋆ OptArbSlot cOut ⋆
            ArbSinCosRest st5 sOut cOut x (.ball bx) ⋆ R) m2 →
          ScQuadPost ctx poolPtr scrPtr w sOut cOut x st4 scrCap bx R okV m2),
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
          (Arg.var (w + 440#64), Arg.var (w + 320#64), ()) fun _ =>
          .jump Js2 (Arg.var okV, ())) m1 := fun {_ okV} hm1 hDone => by
      have h := hm1; rest_disj h h10_9 m1
      have h := scCtx_pack m1 hcap2 hpos2 hfit2 (by framecalc using h)
      mono_arb h hExt5 m1 (w + 320#64); mono_sc h hExt5 m1
      pre_disj hmS h11_8 h m1 (w + 440#64) (w + 320#64)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, vsvW, _, hwf5, by framecalc using hmS, fun m2 hm2 => ?_⟩; dsimp only
      have h := hm2; rest_disj h h11_8 m2; drop_arb h m2 (w + 320#64); drop_arb h m2 (w + 360#64)
      wp_unfold; exact hJq okV m2 (hDone m2 (by framecalc using h))
    constructor
    · intro h1 hm1; subst h1; dsimp only
      exact hSet3 (by framecalc using hm1) fun m2 hm2 => ⟨st5, vcvW.neg, vsvW, hwf5, hExt5,
        Or.inr rfl, fun _ => by
          rw [← hθEq]
          exact sc_quadrant_sound hscR.1 hscR.2 (Or.inr (Or.inr (Or.inr ⟨hq3, rfl, rfl⟩))),
        by simp only [↓reduceIte]; framecalc using hm2⟩
    · intro h0 hm1; subst h0; dsimp only
      exact hSet3 (by framecalc using hm1) fun m2 hm2 => by
        have h := hm2; drop_mag h m2 (scrPtr + 16#64); drop_arb h m2 (w + 440#64)
        exact hFailPost hwf5 hExt5 (by to_reg_base scrPtr w m2 h)

private theorem sc_output_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st5 : PoolState} {ctx poolPtr scrPtr w sOut cOut x prec ok5 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vrs vrc : ArbVal} {R : Mem 64 → Prop} {mQ1 : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hw : w = scrPtr + 48#64) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h528Le : 48 + 480 ≤ scrCap)
    (hwf5 : st5.Wf) (hExt5 : st.Extends st5) (hok501 : ok5 = 0#64 ∨ ok5 = 1#64)
    (hvsc : ok5 = 1#64 →
      vrs.contains (cSin (CReal.ofRat bx.mid)) ∧ vrc.contains (cCos (CReal.ofRat bx.mid)))
    (hmQ1 : ((if ok5 = 1#64 then
        ArbAt st5 (w + 400#64) vrs ⋆ ArbAt st5 (w + 440#64) vrc ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 160#64) ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆
        ArbSlot (w + 280#64) ⋆ ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st5 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st5 sOut cOut x (.ball bx) ⋆ R) mQ1)
    {eOut : Expr Val Cont [i64]}
    (heOut : ∀ m', wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Jf =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok5) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 400#64)) (Arg.imm 24#64)) fun ps1 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 400#64)) (Arg.imm 24#64)) fun ps2 =>
           Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
             (Arg.var ps1.1, Arg.var ps2.1, Arg.var (scrPtr + 16#64), ()) fun _ =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 440#64)) (Arg.imm 24#64)) fun pc1 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var (w + 440#64)) (Arg.imm 24#64)) fun pc2 =>
           Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
             (Arg.var pc1.1, Arg.var pc2.1, Arg.var (scrPtr + 16#64), ()) fun _ =>
           .group (sig := [[i64]])
             (fun _ => .cons (fun ok6 =>
               .group (sig := [[i64]])
                 (fun _ => .cons (fun r => .jump Jf.1 (Arg.var r.1, ())) .nil)
                 (fun Jf2 =>
                   Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ok6.1)
                     (Arg.imm 0#64)) fun c1 => Expr.jnz (Arg.var c1.1)
                       (Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                          (Arg.var cOut) (Arg.imm 0#64)) fun c2 =>
                        Expr.jnz (Arg.var c2.1)
                          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
                            (Arg.var ctx, Arg.var cOut, Arg.var (w + 440#64), Arg.var prec, ())
                            fun r => .jump Jf2.1 (Arg.var r.1, ()))
                          (.jump Jf2.1 (Arg.var ok6.1, ())))
                       (.jump Jf2.1 (Arg.var ok6.1, ())))) .nil)
             (fun Js =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                 (Arg.var sOut) (Arg.imm 0#64)) fun cs =>
               Expr.jnz (Arg.var cs.1)
                 (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
                   (Arg.var ctx, Arg.var sOut, Arg.var (w + 400#64), Arg.var prec, ())
                   fun r => .jump Js.1 (Arg.var r.1, ()))
                 (.jump Js.1 (Arg.var ok5, ()))))
          (.jump Jf.1 (Arg.var ok5, ())))) m' → wp Γ Q X eOut m')
    (hQ : ScPost Q ctx poolPtr scrPtr sOut cOut x st scrCap bx R) :
    wp Γ Q X eOut mQ1 := by
  refine heOut mQ1 ?_
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vs vc : ArbVal),
      stF.Wf ∧ st5.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ rx, CReal.inBall rx bx → vs.contains (cSin rx) ∧ vc.contains (cCos rx)) ∧
      ((if okF = 1#64 then OptArbAt stF sOut vs ⋆ OptArbAt stF cOut vc
        else OptArbSlot sOut ⋆ OptArbSlot cOut) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
        region scrPtr 48 ⋆ region w 480 ⋆ ArbSinCosRest stF sOut cOut x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vs, vc, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]; rw [hw] at hmF
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 48) (sz2 := 480)
        hcap58 hscrPos hscrFit h528Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 528#64) (scrCap - 528) ⋆
            region scrPtr 48 ⋆ region (scrPtr + 48#64) 480 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt5 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl
          (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vs vc _ (Or.inr rfl) hwfF hExtAll).1 rfl (hinc rfl)
          (by framecalc using hctxF)) ?_
  intro _ hJf; fbranch hok5Nz hok50; rotate_left
  · change ok5 = 0#64 at hok50; subst hok50
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmQ1
    wp_unfold; exact hJf 0#64 mQ1 ⟨st5, .indet, .indet, hwf5, PoolState.Extends.refl st5,
      Or.inl rfl, fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmQ1⟩
  have hok5Eq : ok5 = 1#64 := hok501.resolve_left hok5Nz; subst hok5Eq
  simp only [↓reduceIte] at hmQ1
  step_add; step_add
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmQ1))
    (by framecalc using hmQ1) fun vrsW mW1 haddS hnoneS hindS hmW1 => ?_
  step_add; step_add
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmW1))
    (by framecalc using hmW1) fun vrcW mW2 haddC hnoneC hindC hmW2 => ?_
  have hscX : ∀ rx, CReal.inBall rx bx → vrsW.contains (cSin rx) ∧ vrcW.contains (cCos rx) := by
    intro rx hrx
    refine sc_widen_lipschitz (hvsc rfl).1 (hvsc rfl).2 (fun qr hqr => by
      cases hqr; refine ⟨bx.rad_nonneg, ?_⟩
      obtain ⟨h1, h2⟩ := hrx; rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
      exact ⟨by rw [CReal.ofRat_neg]; grind, by grind⟩) haddS hnoneS hindS haddC hnoneC hindC
  have hmW2s := toMagSlotTr (by framecalc using hmW2 : (MagAt (scrPtr + 16#64) _ ⋆ _) mW2)
  refine wp_join_vars1 (fun ok6 mS => ∃ (st6 : PoolState) (vs : ArbVal),
      st6.Wf ∧ st5.Extends st6 ∧ (ok6 = 0#64 ∨ ok6 = 1#64) ∧
      (ok6 = 1#64 → ∀ rx, CReal.inBall rx bx → vs.contains (cSin rx)) ∧
      ((if ok6 = 1#64 then
          OptArbAt st6 sOut vs ⋆ ArbAt st6 (w + 440#64) vrcW ⋆ MagSlot scrPtr ⋆
          MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆ ScBase w ⋆ ArbSlot (w + 160#64) ⋆
          ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
          ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64) ⋆ ArbSlot (w + 400#64)
        else OptArbSlot sOut ⋆ region scrPtr 48 ⋆ region w 480) ⋆
        ArbCtxPtrs ctx poolPtr st6 (scrPtr + 528#64) (scrCap - 528) ⋆
        OptArbSlot cOut ⋆ ArbSinCosRest st6 sOut cOut x (.ball bx) ⋆ R) mS) ?_ ?_; rotate_left
  · intro _ hJs; fbranch hsNz hs0
    · change sOut ≠ 0#64 at hsNz
      have hmS0 := optArbSlot_ne_zero hsNz (by framecalc using hmW2s : (OptArbSlot sOut ⋆ _) mW2)
      ne_slot hsNe10 hmS0 mW2 sOut (w + 400#64); pre_disj hmU hsNe10 hmS0 mW2 sOut (w + 400#64)
      refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 528#64, st5, scrCap - 528, vrsW, _, hwf5,
        by framecalc using hmU, fun ok6 st6 vs mS _ hwf6 hExt6 => ?_⟩
      constructor
      · intro h1 hrnd _ hmS; subst h1; dsimp only
        have h := hmS; rest_disj h hsNe10 mS
        mono_arb h hExt6 mS (w + 440#64); mono_sc h hExt6 mS; drop_arb h mS (w + 400#64)
        have ho := arbAt_to_optArbAt hsNz (by framecalc using h : (ArbAt st6 sOut vs ⋆ _) mS)
        wp_unfold; exact hJs 1#64 mS ⟨st6, vs, hwf6, hExt6, Or.inr rfl,
          fun _ rx hrx => hrnd _ (hscX rx hrx).1, by simp only [↓reduceIte]; framecalc using ho⟩
      · intro h0 hmS; subst h0; dsimp only
        have h := hmS; rest_disj h hsNe10 mS
        mono_sc h hExt6 mS; drop_arb h mS (w + 400#64); drop_arb h mS (w + 440#64)
        have ho := arbSlot_to_optArbSlot hsNz (by framecalc using h : (ArbSlot sOut ⋆ _) mS)
        wp_unfold; exact hJs 0#64 mS ⟨st6, .indet, hwf6, hExt6, Or.inl rfl,
          fun h => absurd h (by decide), by
            simp only [ne01_tr, ↓reduceIte]; to_reg_base scrPtr w mS ho⟩
    · change sOut = 0#64 at hs0
      have h := hmW2s; drop_arb h mW2 (w + 400#64)
      have ho := optArbSlot_eq_zero_to_at (st := st5) (v := vrsW) hs0
        (by framecalc using h : (OptArbSlot sOut ⋆ _) mW2)
      wp_unfold; exact hJs 1#64 mW2 ⟨st5, vrsW, hwf5, PoolState.Extends.refl st5, Or.inr rfl,
        fun _ rx hrx => (hscX rx hrx).1, by simp only [↓reduceIte]; framecalc using ho⟩
  intro _ ok6 mS ⟨st6, vs, hwf6, hExt6, hok601, hvs, hmS⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars1 _ (fun _ okF mF hP => by
    dsimp only [Blocks.get_here]; wp_unfold; exact hJf okF mF hP) ?_
  intro _ hJf; fbranch hok6Nz hok60; rotate_left
  · change ok6 = 0#64 at hok60; subst hok60; simp only [ne01_tr, ↓reduceIte] at hmS
    wp_unfold; exact hJf 0#64 mS ⟨st6, .indet, .indet, hwf6, hExt6, Or.inl rfl,
      fun h => absurd h (by decide), by simp only [ne01_tr, ↓reduceIte]; framecalc using hmS⟩
  have hok6Eq : ok6 = 1#64 := hok601.resolve_left hok6Nz; subst hok6Eq
  simp only [↓reduceIte] at hmS; fbranch hcNz hc0
  · change cOut ≠ 0#64 at hcNz
    have hmC0 := optArbSlot_ne_zero hcNz (by framecalc using hmS : (OptArbSlot cOut ⋆ _) mS)
    ne_slot hcNe11 hmC0 mS cOut (w + 440#64); pre_disj hmU hcNe11 hmC0 mS cOut (w + 440#64)
    refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 528#64, st6, scrCap - 528, vrcW, _, hwf6,
      by framecalc using hmU, fun okF stF vc mF _ hwfF hExtF => ?_⟩
    have hExt5F := PoolState.Extends.trans hExt6 hExtF
    constructor
    · intro h1 hrnd _ hmF; subst h1; dsimp only
      have h := hmF; rest_disj h hcNe11 mF
      have h := monoOptArbTr hExtF (by framecalc using h : (OptArbAt st6 sOut vs ⋆ _) mF)
      mono_sc h hExtF mF; drop_arb h mF (w + 440#64)
      have ho := arbAt_to_optArbAt hcNz (by framecalc using h : (ArbAt stF cOut vc ⋆ _) mF)
      wp_unfold; exact hJf 1#64 mF ⟨stF, vs, vc, hwfF, hExt5F, Or.inr rfl,
        fun _ rx hrx => ⟨hvs rfl rx hrx, hrnd _ (hscX rx hrx).2⟩, by
          simp only [↓reduceIte]; to_reg_base scrPtr w mF ho⟩
    · intro h0 hmF; subst h0; dsimp only
      have h := hmF; rest_disj h hcNe11 mF; mono_sc h hExtF mF; drop_arb h mF (w + 440#64)
      have hsSl := optArbAt_to_optArbSlot (by framecalc using h : (OptArbAt st6 sOut vs ⋆ _) mF)
      have ho := arbSlot_to_optArbSlot hcNz (by framecalc using hsSl : (ArbSlot cOut ⋆ _) mF)
      wp_unfold; exact hJf 0#64 mF ⟨stF, .indet, .indet, hwfF, hExt5F, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [ne01_tr, ↓reduceIte]; to_reg_base scrPtr w mF ho⟩
  · change cOut = 0#64 at hc0
    have h := hmS; drop_arb h mS (w + 440#64)
    have ho := optArbSlot_eq_zero_to_at (st := st6) (v := vrcW) hc0
      (by framecalc using h : (OptArbSlot cOut ⋆ _) mS)
    wp_unfold; exact hJf 1#64 mS ⟨st6, vs, vrcW, hwf6, hExt6, Or.inr rfl,
      fun _ rx hrx => ⟨hvs rfl rx hrx, (hscX rx hrx).2⟩, by
        simp only [↓reduceIte]; to_reg_base scrPtr w mS ho⟩
private theorem sc_init_cos_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st3 : PoolState} {ctx poolPtr scrPtr w sOut cOut x ok3 : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {mv : ArfVal} {rv : Option Rat} {vu2 vsv : ArbVal}
    {R : Mem 64 → Prop} {mD : Mem 64}
    (hOne : Γ.Has "arb_one" arbOneSpec) (hwf3 : st3.Wf) (hok301 : ok3 = 0#64 ∨ ok3 = 1#64)
    (hmD : ((if ok3 = 1#64 then
        ArfAt st3 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st3 (w + 240#64) vu2 ⋆ ArbAt st3 (w + 320#64) vsv ⋆ ArbSlot (w + 360#64) ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st3 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st3 sOut cOut x (.ball bx) ⋆ R) mD)
    {k : Expr Val Cont rs}
    (hK : ∀ mE, ScTaylorMem ctx poolPtr scrPtr w (w + 360#64) sOut cOut x st3 scrCap bx mv rv vu2
      (.ball (RatBall.point 1)) (.ball (RatBall.point 1)) (fun s => ArbAt s (w + 320#64) vsv)
      R ok3 mE → wp Γ Q X k mE) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arb_one" (Arg.var (w + 360#64), ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "arb_one" (Arg.var (w + 280#64), ()) fun _ => k) mD := by
  rcases hok301 with rfl | rfl
  · unfold ScTaylorMem at hK
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmD hK
    have hA := arbTrans_region_to_arbSlots_sep 12 (by decide)
      (by framecalc using hmD : (region w 480 ⋆ _) mD)
    simp only [arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hA
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, by framecalc using hA, fun m1 hm1 => ?_⟩; dsimp only
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, by framecalc using hm1, fun mE hmE => ?_⟩; dsimp only
    have h := toArbSlotTr (by framecalc using hmE : (ArbAt st3 (w + 360#64) _ ⋆ _) mE)
    have h := toArbSlotTr (by framecalc using h : (ArbAt st3 (w + 280#64) _ ⋆ _) mE)
    have hR := arbTrans_arbSlots_to_region_sep 12 (by decide)
      (by simp only [arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd]; framecalc using h :
        (arbTrans_arbSlots w 12 ⋆ _) mE)
    exact hK mE (by framecalc using hR)
  · unfold ScTaylorMem at hK; simp only [↓reduceIte] at hmD hK
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, by framecalc using hmD, fun m1 hm1 => ?_⟩; dsimp only
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, by framecalc using hm1, fun mE hmE => hK mE (by framecalc using hmE)⟩
private theorem sc_drop_u2 {st4 : PoolState} {ctx poolPtr scrPtr w sOut cOut x ok4 : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {mv : ArfVal} {rv : Option Rat} {vu2 vsv vcv : ArbVal}
    {R : Mem 64 → Prop} {mQ0 : Mem 64} (hok401 : ok4 = 0#64 ∨ ok4 = 1#64)
    (hmQ0 : ((if ok4 = 1#64 then
        ArfAt st4 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st4 (w + 240#64) vu2 ⋆ ArbAt st4 (w + 360#64) vcv ⋆ ArbAt st4 (w + 320#64) vsv ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st4 sOut cOut x (.ball bx) ⋆ R) mQ0) :
    ((if ok4 = 1#64 then
        ArfAt st4 (w + 160#64) mv ⋆ MagAt (w + 160#64 + 24#64) rv ⋆
        ArbAt st4 (w + 320#64) vsv ⋆ ArbAt st4 (w + 360#64) vcv ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆
        ScBase w ⋆ ArbSlot (w + 200#64) ⋆ ArbSlot (w + 240#64) ⋆ ArbSlot (w + 280#64) ⋆
        ArbSlot (w + 400#64) ⋆ ArbSlot (w + 440#64)
      else region scrPtr 48 ⋆ region w 480) ⋆
      ArbCtxPtrs ctx poolPtr st4 (scrPtr + 528#64) (scrCap - 528) ⋆
      OptArbSlot sOut ⋆ OptArbSlot cOut ⋆ ArbSinCosRest st4 sOut cOut x (.ball bx) ⋆ R) mQ0 := by
  rcases hok401 with rfl | rfl
  · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmQ0 ⊢; exact hmQ0
  · simp only [↓reduceIte] at hmQ0 ⊢
    have h := toArbSlotTr (by framecalc using hmQ0 : (ArbAt st4 (w + 240#64) _ ⋆ _) mQ0)
    framecalc using h

public section

theorem arb_sin_cos_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagOne : Γ.Has "mag_one" magOneSpec)
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hOne : Γ.Has "arb_one" arbOneSpec) (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hGetFloor : Γ.Has "arf_get_si_floor" arfGetSiFloorOomSpec)
    (hMulSi : Γ.Has "arb_mul_si" arbMulSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hSet : Γ.Has "arb_set" arbSetFullSpec) (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hNeg : Γ.Has "arb_neg" arbNegFullSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbSinCosFullSpec xs m Q X → Func.wp Γ arb_sin_cos.body xs m Q X := by
  rintro ⟨ctx, sOut, cOut, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  dsimp only [Func.wp, arb_sin_cos, arb_sin_cos_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbSinCosPre_extract (by framecalc using hm : (ArbSinCosPre st sOut cOut x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_opt_indet_sc hIndet hwf (by framecalc using hmSlot0) fun m1 hm1 => ?_
    refine wp_opt_indet_sc hIndet hwf (by framecalc using hm1) fun m2 hm2 => ?_
    wp_unfold; exact (hQ 1#64 st .indet .indet m2 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ => ⟨trivial, trivial⟩) (by framecalc using hm2)
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  step_add; step_load; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  step_add; step_load; refine ⟨BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  step_mul
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 48) (sz2 := 480) (n2 := 12#64) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · intro mF hmF
    have hmS := (arbSinCosPre_extract (by framecalc using hmF :
      (ArbSinCosPre st sOut cOut x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h528Le _ _ hm2; let mw := scrPtr; let w := scrPtr + 48#64
  have hm2M := arbTrans_region_to_magSlots_sep 3 (by decide)
    (by framecalc using hm2 : (region mw 48 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 12 (by decide)
    (by framecalc using hm2M : (region w 480 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc, BitVec.reduceAdd] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 528#64) (scrCap - 528) ⋆ _) m2)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩, _⟩ :=
    arbSinCosPre_extract (by framecalc using hm2U : (ArbSinCosPre st sOut cOut x _ ⋆ _) m2)
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx2
  have hm1_16 : BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 := by decide
  have hm2_16 : BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
  have hw1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
  have hw2_40 : BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide
  have hw3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
  have hw4_40 : BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 := by decide
  have hw5_40 : BitVec.signExtend 64 (5 : BitVec 32) * (40 : BitVec 64) = 200#64 := by decide
  have hw6_40 : BitVec.signExtend 64 (6 : BitVec 32) * (40 : BitVec 64) = 240#64 := by decide
  have hw7_40 : BitVec.signExtend 64 (7 : BitVec 32) * (40 : BitVec 64) = 280#64 := by decide
  have hw8_40 : BitVec.signExtend 64 (8 : BitVec 32) * (40 : BitVec 64) = 320#64 := by decide
  have hw9_40 : BitVec.signExtend 64 (9 : BitVec 32) * (40 : BitVec 64) = 360#64 := by decide
  have hw10_40 : BitVec.signExtend 64 (10 : BitVec 32) * (40 : BitVec 64) = 400#64 := by decide
  have hw11_40 : BitVec.signExtend 64 (11 : BitVec 32) * (40 : BitVec 64) = 440#64 := by decide
  repeat step_ptr_off
  step_add; rw [hm1_16, hm2_16, hw4_40, hw7_40, hw8_40, hw9_40, hw10_40, hw11_40]
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, by framecalc using hm2U, fun m3 hm3 => ?_⟩
  dsimp only; rw [hvalR] at hm3
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx3, _⟩, _⟩ :=
    arbSinCosPre_extract (by framecalc using hm3 : (ArbSinCosPre st sOut cOut x _ ⋆ _) m3)
  step_load; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm3), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx3, by framecalc using hm3, fun vam m4 _ _ hm4 => ?_⟩
  dsimp only
  have hm4C := scCtx_pack m4 hcap2 hpos2 hfit2 (by framecalc using hm4)
  obtain ⟨amM, amE, _, _, hldAm0, hldAm1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm4C : (MagAt mw vam ⋆ _) m4))
  obtain ⟨xrM, xrE, _, _, hldXr0, hldXr1⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm4C : (MagAt (mw + 16#64) (some bx.rad) ⋆ _) m4))
  -- Early exit: huge |x| or huge xrad -> unit ball [-1, 1]
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    have h := (arbSinCosPre_extract (by
      framecalc using hm4C : (ArbSinCosPre st sOut cOut x _ ⋆ _) m4)).2
    have h := toMagSlotTr (by framecalc using h : (MagAt mw _ ⋆ _) m4)
    have h := toMagSlotTr (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) m4)
    have hm4R := scSlots_to_region mw w m4 (by framecalc using h)
    exact sc_unit_ball_exit_wp hArfZero hMagOne hcap58 hscrPos hscrFit h528Le
      hwf (PoolState.Extends.refl st) (by framecalc using hm4R) hQ
  intro _ hJunit
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJchkB
    step_load; refine ⟨amM, hldAm0, ?_⟩; fbranch hmNz hm0
    rotate_left; · wp_unfold; exact hJchkB trivial
    step_add; step_load; refine ⟨amE, hldAm1, ?_⟩; step_sext
    fbranch heGt heLe; · wp_unfold; exact hJunit trivial
    · wp_unfold; exact hJchkB trivial
  intro _ _; dsimp only [Blocks.get_here]
  refine wp_join0_same True ?_ ?_; rotate_left
  · intro _ hJgo
    step_load; refine ⟨xrM, hldXr0, ?_⟩; fbranch hmNz hm0
    rotate_left; · wp_unfold; exact hJgo trivial
    step_add; step_load; refine ⟨xrE, hldXr1, ?_⟩; step_sext
    fbranch heGt heLe; · wp_unfold; exact hJunit trivial
    · wp_unfold; exact hJgo trivial
  intro _ _; dsimp only [Blocks.get_here]
  step_add
  obtain ⟨Ex, hm4Ex, hBackEx⟩ := arbSinCosPre_to_fresh_arf_mid
    (by framecalc using hm4C : (ArbSlot w ⋆ ArbSinCosPre st sOut cOut x (.ball bx) ⋆ _) m4)
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, by framecalc using hm4Ex, fun m4a hm4a => ?_⟩
  dsimp only; step_add
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm4a, fun m5 hm5 => ?_⟩; dsimp only
  have hm5p := arb_at_pack (v := .ball (RatBall.point bx.mid)) ⟨rfl, rfl⟩
    (by framecalc using hm5 : (ArfAt st w (.finite bx.mid) ⋆ MagAt (w + 24#64) (some 0) ⋆ _) m5)
  have hm5r := hBackEx m5 _ (by
    framecalc using hm5p : (ArfUnaryRest st w x (.finite bx.mid) ⋆ Ex ⋆ _) m5)
  -- Step 1: `k`-reduction mod pi/2
  step_sext
  refine wp_join_vars2 (ScKRedPost ctx poolPtr scrPtr w sOut cOut x st scrCap bx R) ?_ ?_
  rotate_left
  · intro Jk hJk
    have hElseRun : wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
        (Arg.var (w + 160#64), Arg.var w, ()) fun _ =>
        .jump Jk (Arg.var (BitVec.signExtend 64 (0 : BitVec 32)), Arg.imm 1#64, ())) m5 := by
      ne_slot hw40 hm5r m5 (w + 160#64) w; pre_disj hmU hw40 hm5r m5 (w + 160#64) w
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, .ball (RatBall.point bx.mid), _, hwf, by framecalc using hmU, fun m6 hm6 => ?_⟩
      dsimp only; have h := hm6; rest_disj h hw40 m6; drop_mag h m6 mw; drop_arb h m6 w
      wp_unfold; refine hJk _ 1#64 m6 ⟨st, .ball (RatBall.point bx.mid), hwf,
        PoolState.Extends.refl st, Or.inr rfl, fun _ => ?_,
        by simp only [↓reduceIte]; unfold ScBase; framecalc using h⟩
      rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide, Rat.intCast_zero,
        CReal.ofRat_zero, CReal.zero_mul, CReal.sub_zero]; exact CReal.inBall_point bx.mid
    obtain ⟨amM5, amE5, _, _, hld50, hld51⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hm5r : (MagAt mw vam ⋆ _) m5))
    refine wp_join0_same True (fun _ _ => by dsimp only [Blocks.get_here]; exact hElseRun) ?_
    intro _ hJelse
    step_load; refine ⟨amM5, hld50, ?_⟩; fbranch hmNz hm0
    rotate_left; · wp_unfold; exact hJelse trivial
    step_add; step_load; refine ⟨amE5, hld51, ?_⟩; step_sext
    fbranch heGe0 heLt0; rotate_left; · wp_unfold; exact hJelse trivial
    step_add; step_load; refine ⟨amE5, hld51, ?_⟩
    exact sc_k_reduce_wp (w := w) (wp_ := prec + 28#64) (ib := amE5)
      hOne hMul2 hPi hDiv hAdd hGetFloor hMulSi hSub hcap2 hpos2 hfit2 hwf
      (by framecalc using hm5r) hJk (fun _ h => h)
      (fun _ _ h => by step_ptr_off; rw [hw3_40]; exact h)
      (fun _ _ h => by step_ptr_off; step_ptr_off; step_neg_sext; rw [hw3_40]; exact h)
      (fun _ _ h => by step_ptr_off; rw [hw1_40]; exact h)
      (fun _ _ _ _ h => by step_ptr_off; step_ptr_off; step_neg_sext; rw [hw1_40]; exact h)
      (fun _ _ _ _ h => by step_ptr_off; step_ptr_off; step_add; rw [hw2_40, hw1_40]; exact h)
      (fun _ _ _ h => by
        step_ptr_off; step_ptr_off; step_ptr_off; step_add; rw [hw2_40, hw3_40]; exact h)
      (fun _ _ _ _ hEx => by
        rcases hEx with ⟨v, hv, h⟩
        step_load; refine ⟨v, hv, ?_⟩; step_ptr_off; rw [hw2_40]; exact h)
      (fun _ _ _ _ _ h => by step_ptr_off; step_ptr_off; rw [hw2_40, hw1_40]; exact h)
      (fun _ _ _ h => by step_ptr_off; rw [hw2_40]; exact h)
  -- Step 2: Setup `u` and `u^2`
  intro _ k ok1 mA ⟨st1, vr, hwf1, hExt1, hok101, hvrIn, hmA⟩; dsimp only [Blocks.get_here]
  let rTarget : CReal :=
    CReal.ofRat bx.mid - CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi)
  have hθEq : rTarget + CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi) =
      CReal.ofRat bx.mid := by
    dsimp only [rTarget]; rw [CReal.add_comm]; exact arbTrans_creal_add_sub _ _
  refine sc_setup_u_wp (w := w) (wp_ := prec + 28#64)
    hGetMag hArfZero hMagOne hArfSet hMagZero hMul rfl hcap58 hscrPos hscrFit h528Le
    hcap2 hpos2 hfit2 hwf1 hExt1 hok101 hmA (fun _ h => h)
    (fun _ _ h => by step_load; exact h) (fun _ h => h)
    (fun _ _ h => by step_ptr_off; rw [hw5_40]; exact h)
    (fun _ _ h => by step_ptr_off; step_add; rw [hw5_40]; exact h)
    (fun _ _ h => by
      step_ptr_off; step_ptr_off; step_ptr_off; rw [hw6_40, hw5_40]; exact h) hQ
    fun ok2 mB ⟨st2, mv, rv, vu, vu2, hwf2, hExt2, hok201, hok21, hrel, huSpec, hmB⟩ => ?_
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  let maxJ : BitVec 64 := prec + 28#64 + 64#64
  have hmaxJN : maxJ.toNat = prec.toNat + 92 := by
    dsimp only [maxJ]; rw [BitVec.toNat_add, BitVec.toNat_add,
      show (28#64 : BitVec 64).toNat = 28 from rfl, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  step_add; step_sext; step_sub; step_add
  -- Step 3a: Init `sv = u; term = u`
  refine wp_join0 (fun mC => ScTaylorMem ctx poolPtr scrPtr w (w + 320#64) sOut cOut x st2 scrCap
      bx mv rv vu2 vu vu (fun _ => ArbSlot (w + 360#64)) R ok2 mC) ?_ ?_; rotate_left
  · intro _ hJi; fbranch hok2Nz hok20; rotate_left
    · change ok2 = 0#64 at hok20; subst hok20
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
      wp_unfold; exact hJi mB (by
        unfold ScTaylorMem; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        exact hmB)
    have hok2Eq : ok2 = 1#64 := hok201.resolve_left hok2Nz; subst hok2Eq
    simp only [↓reduceIte] at hmB
    ne_slot h85 hmB mB (w + 320#64) (w + 200#64); pre_disj hmU1 h85 hmB mB (w + 320#64) (w + 200#64)
    step_ptr_off; rw [hw5_40]; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, vu, _, hwf2, by framecalc using hmU1, fun mB1 hmB1 => ?_⟩; dsimp only
    have hmB1u := hmB1; rest_disj hmB1u h85 mB1
    ne_slot h75 hmB1u mB1 (w + 280#64) (w + 200#64)
    pre_disj hmU2 h75 hmB1u mB1 (w + 280#64) (w + 200#64)
    step_ptr_off; rw [hw5_40]; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, vu, _, hwf2, by framecalc using hmU2, fun mC hmC => ?_⟩; dsimp only
    have h := hmC; rest_disj h h75 mC; drop_arb h mC (w + 200#64)
    wp_unfold; exact hJi mC (by unfold ScTaylorMem; simp only [↓reduceIte]; framecalc using h)
  -- Step 3b: Sin Taylor loop
  intro _ mC hmC; dsimp only [Blocks.get_here]
  refine sc_taylor_loop_wp (w := w) (sumPtr := w + 320#64) (wp_ := prec + 28#64)
    (maxJ := maxJ) (stopExp := BitVec.signExtend 64 0#32 - (prec + 28#64 + 8#64))
    (Extra := fun _ => ArbSlot (w + 360#64)) (targetFn := cSin) (psumFn := sinPartialSum)
    (termFn := fun u j => u ^ (2 * j - 1) / (natFact (2 * j - 1) : Rat))
    (degFn := fun j => 2 * j + 1) (denomFn := fun j => (2#64 * j) * (2#64 * j + 1#64))
    hMul hDivSi hGetMag hMagAdd hSub hAdd hcap2 hpos2 hfit2 (by omega) hwf2 hok201
    (fun _ h => h) (fun h => by framecalc using h)
    (fun h1 => ⟨fun u hmu => ⟨((huSpec h1).1 u hmu).1, ((huSpec h1).1 u hmu).2.2⟩,
      fun hnf => ((huSpec h1).2 hnf).2⟩)
    (fun h1 => ⟨fun u hmu => ⟨by
        rw [show 2 * 1 - 1 = 1 by decide, Rat.pow_one]
        simp only [natFact, Nat.zero_add, Nat.mul_one, Rat.div_def]
        rw [show ((1 : Nat) : Rat) = 1 from rfl, rat_inv_one_tr, Rat.mul_one]
        exact ((huSpec h1).1 u hmu).2.1,
      by rw [sinPartialSum_one]; exact ((huSpec h1).1 u hmu).2.1⟩,
      fun hnf => by rw [((huSpec h1).2 hnf).1]; trivial⟩)
    (fun j hj1 hjLe => ⟨by omega, by omega⟩)
    (fun j hj1 hjLe => by
      rw [sin_denom_toInt (by omega)]
      have := Nat.mul_pos (show 0 < 2 * j.toNat by omega) (show 0 < 2 * j.toNat + 1 by omega)
      omega)
    (fun j u hj1 hjLe => by
      rw [sin_denom_toInt (by omega), Rat.intCast_natCast]; exact sin_term_step u j.toNat hj1)
    (fun j u _ => by rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega])
    (fun j u => sinPartialSum_succ u j)
    (fun j u hj1 hu => sc_tail_sub (cSin_ofRat_tail_staged hu hj1))
    hmC (fun _ h => h)
    (fun _ _ _ _ h => by
      step_mul; step_mul; step_add; step_mul; step_ptr_off; rw [hw6_40]; exact h)
    fun ok3 _ mD hok32 ⟨st3, vsv, hwf3, hExt3, hok301, hsvSpec, hmD⟩ => ?_
  -- Step 3c: `arb_one(cv); arb_one(term);` + Cos Taylor loop
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  refine sc_init_cos_wp hOne hwf3 hok301 hmD fun mE hmE => ?_
  refine sc_taylor_loop_wp (w := w) (sumPtr := w + 360#64) (wp_ := prec + 28#64)
    (maxJ := maxJ) (stopExp := BitVec.signExtend 64 0#32 - (prec + 28#64 + 8#64))
    (Extra := fun s => ArbAt s (w + 320#64) vsv) (targetFn := cCos) (psumFn := cosPartialSum)
    (termFn := fun u j => u ^ (2 * j - 2) / (natFact (2 * j - 2) : Rat))
    (degFn := fun j => 2 * j) (denomFn := fun j => (2#64 * j - 1#64) * (2#64 * j))
    hMul hDivSi hGetMag hMagAdd hSub hAdd hcap2 hpos2 hfit2 (by omega) hwf3 hok301
    (fun he h => ArbAt.mono he h)
    (fun h => sep_mono (P' := ArbSlot (w + 320#64) ⋆ ArbSlot (w + 360#64)) (fun _ => toArbSlotTr) h)
    (fun h3 => ⟨fun u hmu => ⟨((huSpec (hok32 h3)).1 u hmu).1, ((huSpec (hok32 h3)).1 u hmu).2.2⟩,
      fun hnf => ((huSpec (hok32 h3)).2 hnf).2⟩)
    (fun _ => ⟨fun u _ => ⟨by
        rw [show 2 * 1 - 2 = 0 by decide, Rat.pow_zero]
        simp only [natFact, Rat.div_def]
        rw [show ((1 : Nat) : Rat) = 1 from rfl, rat_inv_one_tr, Rat.mul_one]
        exact CReal.inBall_point 1,
      by rw [cosPartialSum_one]; exact CReal.inBall_point 1⟩,
      fun _ => by rw [← CReal.ofRat_one]; exact CReal.inBall_point 1⟩)
    (fun j hj1 hjLe => ⟨by omega, by omega⟩)
    (fun j hj1 hjLe => by
      rw [cos_denom_toInt hj1 (by omega)]
      have := Nat.mul_pos (show 0 < 2 * j.toNat - 1 by omega) (show 0 < 2 * j.toNat by omega)
      omega)
    (fun j u hj1 hjLe => by
      rw [cos_denom_toInt hj1 (by omega), Rat.intCast_natCast]; exact cos_term_step u j.toNat hj1)
    (fun j u _ => by rw [show 2 * (j + 1) - 2 = 2 * j by omega])
    (fun j u => cosPartialSum_succ u j)
    (fun j u hj1 hu => sc_tail_sub (cCos_ofRat_tail_staged hu hj1))
    hmE (fun _ h => h)
    (fun _ _ _ _ h => by
      step_mul; step_sub; step_mul; step_mul; step_ptr_off; rw [hw6_40]; exact h)
    fun ok4 _ mQ0 hok43 ⟨st4, vcv, hwf4, hExt4, hok401, hcvSpec, hmQ0⟩ => ?_
  -- Step 4 & 5: Quadrant rotation + `x->rad` widen + nullable `set_round` + restore
  have hExt14 := PoolState.Extends.trans hExt13 hExt4
  have hmQ0' := sc_drop_u2 hok401 hmQ0
  refine wp_join_vars1 (ScQuadPost ctx poolPtr scrPtr w sOut cOut x st4 scrCap bx R) ?_ ?_
  rotate_left
  · intro Jq hJq
    exact sc_quadrant_wp (w := w) hMagAdd hSet hNeg hcap2 hpos2 hfit2 hwf4 hok401 hθEq hrel
      (fun h4 => hvrIn (hok21 (hok32 (hok43 h4))))
      (fun h4 => hsvSpec (hok43 h4))
      hcvSpec hmQ0' (fun _ h => h) hJq
  intro _ ok5 mQ1 ⟨st5, vrs, vrc, hwf5, hExt5, hok501, hvsc, hmQ1⟩; dsimp only [Blocks.get_here]
  have hExt15 := PoolState.Extends.trans hExt14 hExt5
  exact sc_output_wp (w := w) hMagAdd hSetRnd rfl hcap58 hscrPos hscrFit h528Le
    hwf5 hExt15 hok501 hvsc hmQ1 (fun _ h => h) hQ

end

end LeanQbe.T.Examples.Flint.Proofs
