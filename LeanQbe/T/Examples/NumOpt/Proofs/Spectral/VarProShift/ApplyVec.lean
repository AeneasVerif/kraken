/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.VarProShift.ApplyVec`: WP Proof of `bwen_shf_apply_vec` (`<= std3`)

Verifies `bwen_shf_apply_vec(y_in, y_out, n, delta, mode, err_pair)` with zero `maxHeartbeats`
overrides and zero `sorry`:
1. Full `y_in[0..n-1]` finiteness scan.
2. Exact bit-for-bit identity on `delta == 0.0` (`err2_hi = 0`, `max_err_hi = 0`).
3. Zero-rounding sign-mirrored `(m, f)` decomposition on `0 < |delta| ≤ 4.0` via
   `f64Sub_int_exact_123` + `shiftOpVec_eq_mirrored`.
4. Outward-rounded 4-tap stencil inner loop + outer row loop tracking
   `‖y_out - T_{-delta} y_in‖₂² ≤ err_pair[0]` and `‖y_out - T_{-delta} y_in‖_∞ ≤ err_pair[1]`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Arithmetic & Stencil Helpers -/

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
private theorem f64ValRat_half' : f64ValRat (4602678819172646912 : BitVec 64) = (1 : Rat) / 2 :=
  f64ValRat_half
private theorem f64ValRat_one' : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
private theorem f64ValRat_two' : f64ValRat (4611686018427387904 : BitVec 64) = 2 := f64ValRat_two
private theorem f64ValRat_three' :
    f64ValRat (4613937818241073152 : BitVec 64) = 3 := f64ValRat_three
private theorem f64ValRat_four' : f64ValRat (4616189618054758400 : BitVec 64) = 4 := f64ValRat_four

private theorem array64_err10_split {p : BitVec 64} {ws : List (BitVec 64)} (hl : ws.length = 10) :
    array64 p ws =
      (cell64 p (ws.getD 0 0#64) ⋆ cell64 (p + 8#64) (ws.getD 1 0#64) ⋆
       array64 (p + 16#64) ((ws.drop 2).take 4) ⋆
       array64 (p + 48#64) (ws.drop 6)) := by
  match ws, hl with
  | [e0, e1, l0, l1, l2, l3, h0, h1, h2, h3], _ =>
    simp only [array64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, sep_emp, sep_assoc]
    have ha : ∀ a b : BitVec 64, p + a + b = p + (a + b) := fun a b => BitVec.add_assoc p a b
    simp only [ha]
    rfl

private theorem array64_err10_join (p e0 e1 : BitVec 64) {wLo wHi : List (BitVec 64)}
    (hl : wLo.length = 4) (hh : wHi.length = 4) :
    (cell64 p e0 ⋆ cell64 (p + 8#64) e1 ⋆ array64 (p + 16#64) wLo ⋆ array64 (p + 48#64) wHi) =
      array64 p ([e0, e1] ++ wLo ++ wHi) := by
  have hlen : ([e0, e1] ++ wLo ++ wHi).length = 10 := by simp [hl, hh]
  have hs := array64_err10_split (p := p) (ws := [e0, e1] ++ wLo ++ wHi) hlen
  have h1 : ([e0, e1] ++ wLo ++ wHi).getD 0 0#64 = e0 := rfl
  have h2 : ([e0, e1] ++ wLo ++ wHi).getD 1 0#64 = e1 := rfl
  have h3 : (([e0, e1] ++ wLo ++ wHi).drop 2).take 4 = wLo := by
    simp [hl]
  have h4 : ([e0, e1] ++ wLo ++ wHi).drop 6 = wHi := by
    have : ([e0, e1] ++ wLo ++ wHi) = ([e0, e1] ++ wLo) ++ wHi := rfl
    rw [this, List.drop_append_of_le_length (by simp [hl])]
    simp [hl]
  rw [h1, h2, h3, h4] at hs
  exact hs.symm

private theorem getElem_eq_getD {α : Type} [Inhabited α] (xs : List α)
    (k : Nat) (hk : k < xs.length) (d : α) :
    xs[k]'hk = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem idx_b_eq {i m t : Nat} (neg : Bool) (hm : m ≤ 4) (ht : t < 4) :
    ((if neg then i + 9 - m - t else i + m + t + 7 : Nat) : Int) - 8 =
      if neg then (i : Int) - (m : Int) + 1 - (t : Int)
      else (i : Int) + (m : Int) + (t : Int) - 1 := by
  cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem tap_term_eq {n : Nat} (mode : ShiftMode) (y : RVec n)
    (i : Fin n) (neg : Bool) (m : Nat) (f : Rat) (t : Fin 4) (hm : m ≤ 4) :
    shfWeights mode f t *
      evalTapR mode y i
        (((if neg then i.val + 9 - m - t.val else i.val + m + t.val + 7 : Nat) : Int) - 8) =
      match t with
      | ⟨0, _⟩ => shfWeights mode f ⟨0, by omega⟩ *
          evalTapR mode y i
            (if neg then (i.val : Int) - (m : Int) + 1 else (i.val : Int) + (m : Int) - 1)
      | ⟨1, _⟩ => shfWeights mode f ⟨1, by omega⟩ *
          evalTapR mode y i (if neg then (i.val : Int) - (m : Int) else (i.val : Int) + (m : Int))
      | ⟨2, _⟩ => shfWeights mode f ⟨2, by omega⟩ *
          evalTapR mode y i
            (if neg then (i.val : Int) - (m : Int) - 1 else (i.val : Int) + (m : Int) + 1)
      | ⟨3, _⟩ => shfWeights mode f ⟨3, by omega⟩ *
          evalTapR mode y i
            (if neg then (i.val : Int) - (m : Int) - 2 else (i.val : Int) + (m : Int) + 2) := by
  rw [idx_b_eq neg hm t.isLt]
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    cases neg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> congr 2 <;> omega

private theorem tap_sum4_eq_mirrored {n : Nat} (mode : ShiftMode) (y : RVec n)
    (i : Fin n) (s : Rat) (neg : Bool) (m : Nat) (f : Rat)
    (hm : m ≤ 4) (hneg : neg = decide (s < 0))
    (ha : (if neg then -s else s) = (m : Rat) + f) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    (List.range 4).foldl (fun acc t =>
      acc + if ht : t < 4 then
        let idxB : Nat := if neg then i.val + 9 - m - t else i.val + m + t + 7
        shfWeights mode f ⟨t, ht⟩ * evalTapR mode y i ((idxB : Int) - 8)
      else 0) 0 =
      shiftOpVec mode n s y i := by
  have h1 : (List.range 4).foldl (fun acc t =>
      acc + if ht : t < 4 then
        let idxB : Nat := if neg then i.val + 9 - m - t else i.val + m + t + 7
        shfWeights mode f ⟨t, ht⟩ * evalTapR mode y i ((idxB : Int) - 8)
      else 0) 0 =
      shfWeights mode f ⟨0, by omega⟩ * evalTapR mode y i
          (((if neg then i.val + 9 - m - 0 else i.val + m + 0 + 7 : Nat) : Int) - 8) +
      shfWeights mode f ⟨1, by omega⟩ * evalTapR mode y i
          (((if neg then i.val + 9 - m - 1 else i.val + m + 1 + 7 : Nat) : Int) - 8) +
      shfWeights mode f ⟨2, by omega⟩ * evalTapR mode y i
          (((if neg then i.val + 9 - m - 2 else i.val + m + 2 + 7 : Nat) : Int) - 8) +
      shfWeights mode f ⟨3, by omega⟩ * evalTapR mode y i
          (((if neg then i.val + 9 - m - 3 else i.val + m + 3 + 7 : Nat) : Int) - 8) := by
    simp [List.range_succ, Rat.zero_add]
  have ht0 := tap_term_eq mode y i neg m f ⟨0, by omega⟩ hm
  have ht1 := tap_term_eq mode y i neg m f ⟨1, by omega⟩ hm
  have ht2 := tap_term_eq mode y i neg m f ⟨2, by omega⟩ hm
  have ht3 := tap_term_eq mode y i neg m f ⟨3, by omega⟩ hm
  dsimp only at ht0 ht1 ht2 ht3
  rw [h1, ht0, ht1, ht2, ht3]
  exact (shiftOpVec_eq_mirrored mode n s y i neg m f hneg ha hf0 hf1).symm

private theorem evalTapR_idxB_in {n : Nat} (hn : 2 ≤ n) (mode : ShiftMode) (y : RVec n) (i : Fin n)
    {idxB : Nat} (hge : 8 ≤ idxB) (hlt : idxB < n + 8) :
    evalTapR mode y i ((idxB : Int) - 8) = y ⟨idxB - 8, by omega⟩ := by
  have hgeI : (0 : Int) ≤ (idxB : Int) - 8 := by omega
  have htoNat : ((idxB : Int) - 8).toNat = idxB - 8 := by omega
  cases mode with
  | linearClamp =>
    unfold evalTapR evalClampR
    have hnot : ¬((idxB : Int) - 8 < 0) := by omega
    simp only [hnot, ↓reduceIte, htoNat, show idxB - 8 < n by omega, ↓reduceDIte]
  | catmullLinExtrap =>
    unfold evalTapR
    rw [dite_eq_left hn]
    unfold evalLinExtrapR
    simp only [hgeI, ↓reduceDIte, htoNat, show idxB - 8 < n by omega]

private theorem evalTapR_idxB_clamp_lo {n : Nat} (y : RVec n) (i : Fin n)
    {idxB : Nat} (hlt : idxB < 8) :
    evalTapR .linearClamp y i ((idxB : Int) - 8) = y ⟨0, by have := i.isLt; omega⟩ := by
  unfold evalTapR evalClampR
  have hneg : (idxB : Int) - 8 < 0 := by omega
  simp only [hneg, ↓reduceIte]

private theorem evalTapR_idxB_clamp_hi {n : Nat} (y : RVec n) (i : Fin n)
    {idxB : Nat} (hge : n + 8 ≤ idxB) :
    evalTapR .linearClamp y i ((idxB : Int) - 8) = y ⟨n - 1, by have := i.isLt; omega⟩ := by
  unfold evalTapR evalClampR
  have hnot : ¬((idxB : Int) - 8 < 0) := by omega
  have htoNat : ¬(((idxB : Int) - 8).toNat < n) := by omega
  simp only [hnot, ↓reduceIte, htoNat, ↓reduceDIte]

private theorem evalTapR_idxB_extrap_lo {n : Nat} (hn : 2 ≤ n) (y : RVec n) (i : Fin n)
    {idxB : Nat} (hlt : idxB < 8) :
    evalTapR .catmullLinExtrap y i ((idxB : Int) - 8) =
      y ⟨0, by omega⟩ - ((8 - idxB : Nat) : Rat) * (y ⟨1, by omega⟩ - y ⟨0, by omega⟩) := by
  unfold evalTapR
  rw [dite_eq_left hn]
  unfold evalLinExtrapR
  have hnot : ¬((0 : Int) ≤ (idxB : Int) - 8) := by omega
  rw [dite_eq_right hnot]
  have hcast : (((idxB : Int) - 8 : Int) : Rat) = -((8 - idxB : Nat) : Rat) := by
    have : ((idxB : Int) - 8 : Int) = -((8 - idxB : Nat) : Int) := by omega
    rw [this, Rat.intCast_neg, Rat.intCast_natCast]
  change y ⟨0, by omega⟩ +
    (((idxB : Int) - 8 : Int) : Rat) * (y ⟨1, by omega⟩ - y ⟨0, by omega⟩) = _
  rw [hcast]; grind

private theorem evalTapR_idxB_extrap_hi {n : Nat} (hn : 2 ≤ n) (y : RVec n) (i : Fin n)
    {idxB : Nat} (hge : n + 8 ≤ idxB) :
    evalTapR .catmullLinExtrap y i ((idxB : Int) - 8) =
      y ⟨n - 1, by omega⟩ + ((idxB - n - 7 : Nat) : Rat) *
        (y ⟨n - 1, by omega⟩ - y ⟨n - 2, by omega⟩) := by
  unfold evalTapR
  rw [dite_eq_left hn]
  unfold evalLinExtrapR
  have hgeI : (0 : Int) ≤ (idxB : Int) - 8 := by omega
  have hnotLt : ¬(((idxB : Int) - 8).toNat < n) := by omega
  rw [dite_eq_left hgeI, dite_eq_right hnotLt]
  dsimp only
  have hcast : (((idxB : Int) - 8 : Int) : Rat) - (((n - 1 : Nat) : Int) : Rat) =
      ((idxB - n - 7 : Nat) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
    have h1 : (idxB : Rat) = ((idxB - n - 7 : Nat) : Rat) + ((n - 1 : Nat) : Rat) + 8 := by
      have : idxB = (idxB - n - 7) + (n - 1) + 8 := by omega
      have hc := congrArg (fun x : Nat => (x : Rat)) this
      simp only [Rat.natCast_add] at hc; exact hc
    grind
  change y ⟨n - 1, by omega⟩ +
    ((((idxB : Int) - 8 : Int) : Rat) - (((n - 1 : Nat) : Int) : Rat)) *
      (y ⟨n - 1, by omega⟩ - y ⟨n - 2, by omega⟩) = _
  rw [hcast]

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) -/

private c0_subexpr! applyPostChkSub from bwen_shf_apply_vec_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! applyNonZeroSub from applyPostChkSub at
  [to_jnz 1, jnzF]

private c0_subexpr! applyOuterSub from applyPostChkSub at
  [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT,
   after_call "bwen_shf_weights", to_jnz 1, jnzT]

private c0_subexpr! applyInnerSub from applyOuterSub at
  [to_group 1, body 0, to_jnz 1, jnzT]

private c0_subexpr! applyPostInnerSub from applyInnerSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_call 1]

private c0_subexpr! applyTapBodySub from applyInnerSub at
  [to_group 1, body 0, to_jnz 1, jnzT]

private c0_subexpr! applyTapMulSub from applyTapBodySub at
  [to_group 1, body 0, to_group 1, body 0]

/-! ## 3. Inner-Loop & Outer-Loop Sub-Proofs -/

private theorem apply_tap_mul_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {wLoPtr wHiPtr : BitVec 64} {tJs : Tup Cont [[f64, f64, i64]]}
    {accLo accHi t vl vh : BitVec 64}
    {wLoWs wHiWs : List (BitVec 64)} {Rrest : Mem 64 → Prop} {ml : Mem 64}
    {accEx wEx vEx : Rat}
    (htLt : t.toNat < 4) (hwLoL : wLoWs.length = 4) (hwHiL : wHiWs.length = 4)
    (hm : (array64 wLoPtr wLoWs ⋆ array64 wHiPtr wHiWs ⋆ Rrest) ml)
    (haccLoF : f64IsFinite accLo = true) (haccHiF : f64IsFinite accHi = true)
    (haccLo : f64ValRat accLo ≤ accEx) (haccHi : accEx ≤ f64ValRat accHi)
    (_hwLoF : f64IsFinite (wLoWs.getD t.toNat 0#64) = true)
    (_hwHiF : f64IsFinite (wHiWs.getD t.toNat 0#64) = true)
    (hwLo : f64ValRat (wLoWs.getD t.toNat 0#64) ≤ wEx)
    (hwHi : wEx ≤ f64ValRat (wHiWs.getD t.toNat 0#64))
    (hvLo : f64IsFinite vl = true → f64ValRat vl ≤ vEx)
    (hvHi : f64IsFinite vh = true → vEx ≤ f64ValRat vh)
    (hFalse : Q (false, ()) ml)
    (hNext : ∀ (accLo' accHi' : BitVec 64),
      f64IsFinite accLo' = true → f64IsFinite accHi' = true →
      f64ValRat accLo' ≤ accEx + wEx * vEx →
      accEx + wEx * vEx ≤ f64ValRat accHi' →
      tJs.1 (accLo', accHi', t + 1#64, ()) ml) :
    wp Γ Q X (applyTapMulSub wLoPtr wHiPtr tJs accLo accHi t vl vh) ml := by
  unfold applyTapMulSub
  sym =>
    fsteps_nogrp
    fcall hMulLo; rename_i p00Lo hp00Lo
    fcall hMulHi; rename_i p00Hi hp00Hi
    fcall hMulLo; rename_i p01Lo hp01Lo
    fcall hMulHi; rename_i p01Hi hp01Hi
    fcall hMulLo; rename_i p10Lo hp10Lo
    fcall hMulHi; rename_i p10Hi hp10Hi
    fcall hMulLo; rename_i p11Lo hp11Lo
    fcall hMulHi; rename_i p11Hi hp11Hi
    fsteps_nogrp
    · ftactic =>
        have hp00LoF : f64IsFinite p00Lo = true :=
          (f64IsFinite_iff_expMask p00Lo).mpr (by assumption)
        have hp00HiF : f64IsFinite p00Hi = true :=
          (f64IsFinite_iff_expMask p00Hi).mpr (by assumption)
        have hp01LoF : f64IsFinite p01Lo = true :=
          (f64IsFinite_iff_expMask p01Lo).mpr (by assumption)
        have hp01HiF : f64IsFinite p01Hi = true :=
          (f64IsFinite_iff_expMask p01Hi).mpr (by assumption)
        have hp10LoF : f64IsFinite p10Lo = true :=
          (f64IsFinite_iff_expMask p10Lo).mpr (by assumption)
        have hp10HiF : f64IsFinite p10Hi = true :=
          (f64IsFinite_iff_expMask p10Hi).mpr (by assumption)
        have hp11LoF : f64IsFinite p11Lo = true :=
          (f64IsFinite_iff_expMask p11Lo).mpr (by assumption)
        have hp11HiF : f64IsFinite p11Hi = true :=
          (f64IsFinite_iff_expMask p11Hi).mpr (by assumption)
        have hwlEq : wLoWs[t.toNat]'(by omega) = wLoWs.getD t.toNat 0#64 :=
          getElem_eq_getD wLoWs t.toNat (by omega) 0#64
        have hwhEq : wHiWs[t.toNat]'(by omega) = wHiWs.getD t.toNat 0#64 :=
          getElem_eq_getD wHiWs t.toNat (by omega) 0#64
        obtain ⟨_, hvlF, hb00Lo⟩ := hp00Lo hp00LoF
        obtain ⟨_, _, hb00Hi⟩ := hp00Hi hp00HiF
        obtain ⟨_, hvhF, hb01Lo⟩ := hp01Lo hp01LoF
        obtain ⟨_, _, hb01Hi⟩ := hp01Hi hp01HiF
        obtain ⟨_, _, hb10Lo⟩ := hp10Lo hp10LoF
        obtain ⟨_, _, hb10Hi⟩ := hp10Hi hp10HiF
        obtain ⟨_, _, hb11Lo⟩ := hp11Lo hp11LoF
        obtain ⟨_, _, hb11Hi⟩ := hp11Hi hp11HiF
        rw [hwlEq] at hb00Lo hb00Hi hb01Lo hb01Hi
        rw [hwhEq] at hb10Lo hb10Hi hb11Lo hb11Hi
        refine wp_join_same (ts := [f64])
          (fun (m1, ()) => f64IsFinite m1 = true ∧
            f64ValRat m1 ≤ f64ValRat p00Lo ∧ f64ValRat m1 ≤ f64ValRat p01Lo)
          (fun _ (m1, ()) ⟨hm1F, hm10, hm11⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt := (fcmpLeaf_eq_rat_lt hp01LoF hp00LoF).mp (by assumption)
                  exact ⟨hp01LoF, by grind, Rat.le_refl⟩
              · tactic =>
                  have hge : f64ValRat p00Lo ≤ f64ValRat p01Lo := by
                    by_cases hle : f64ValRat p00Lo ≤ f64ValRat p01Lo
                    · exact hle
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_lt hp01LoF hp00LoF).mpr (by grind)
                      have hf : fcmpLeaf .lt .d p01Lo p00Lo = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hp00LoF, Rat.le_refl, hge⟩)
        refine wp_join_same (ts := [f64])
          (fun (m2, ()) => f64IsFinite m2 = true ∧
            f64ValRat m2 ≤ f64ValRat p00Lo ∧ f64ValRat m2 ≤ f64ValRat p01Lo ∧
            f64ValRat m2 ≤ f64ValRat p10Lo)
          (fun _ (m2, ()) ⟨hm2F, hm20, hm21, hm22⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt := (fcmpLeaf_eq_rat_lt hp10LoF hm1F).mp (by assumption)
                  exact ⟨hp10LoF, by grind, by grind, Rat.le_refl⟩
              · tactic =>
                  have hge : f64ValRat m1 ≤ f64ValRat p10Lo := by
                    by_cases hle : f64ValRat m1 ≤ f64ValRat p10Lo
                    · exact hle
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_lt hp10LoF hm1F).mpr (by grind)
                      have hf : fcmpLeaf .lt .d p10Lo m1 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hm1F, hm10, hm11, hge⟩)
        refine wp_join_same (ts := [f64])
          (fun (pLo, ()) => f64IsFinite pLo = true ∧
            f64ValRat pLo ≤ f64ValRat p00Lo ∧ f64ValRat pLo ≤ f64ValRat p01Lo ∧
            f64ValRat pLo ≤ f64ValRat p10Lo ∧ f64ValRat pLo ≤ f64ValRat p11Lo)
          (fun _ (pLo, ()) ⟨hpLoF, hpl0, hpl1, hpl2, hpl3⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt := (fcmpLeaf_eq_rat_lt hp11LoF hm2F).mp (by assumption)
                  exact ⟨hp11LoF, by grind, by grind, by grind, Rat.le_refl⟩
              · tactic =>
                  have hge : f64ValRat m2 ≤ f64ValRat p11Lo := by
                    by_cases hle : f64ValRat m2 ≤ f64ValRat p11Lo
                    · exact hle
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_lt hp11LoF hm2F).mpr (by grind)
                      have hf : fcmpLeaf .lt .d p11Lo m2 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hm2F, hm20, hm21, hm22, hge⟩)
        refine wp_join_same (ts := [f64])
          (fun (M1, ()) => f64IsFinite M1 = true ∧
            f64ValRat p00Hi ≤ f64ValRat M1 ∧ f64ValRat p01Hi ≤ f64ValRat M1)
          (fun _ (M1, ()) ⟨hM1F, hM10, hM11⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hgt := (fcmpLeaf_eq_rat_gt hp01HiF hp00HiF).mp (by assumption)
                  exact ⟨hp01HiF, by grind, Rat.le_refl⟩
              · tactic =>
                  have hle : f64ValRat p01Hi ≤ f64ValRat p00Hi := by
                    by_cases h : f64ValRat p01Hi ≤ f64ValRat p00Hi
                    · exact h
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_gt hp01HiF hp00HiF).mpr (by grind)
                      have hf : fcmpLeaf .gt .d p01Hi p00Hi = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hp00HiF, Rat.le_refl, hle⟩)
        refine wp_join_same (ts := [f64])
          (fun (M2, ()) => f64IsFinite M2 = true ∧
            f64ValRat p00Hi ≤ f64ValRat M2 ∧ f64ValRat p01Hi ≤ f64ValRat M2 ∧
            f64ValRat p10Hi ≤ f64ValRat M2)
          (fun _ (M2, ()) ⟨hM2F, hM20, hM21, hM22⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hgt := (fcmpLeaf_eq_rat_gt hp10HiF hM1F).mp (by assumption)
                  exact ⟨hp10HiF, by grind, by grind, Rat.le_refl⟩
              · tactic =>
                  have hle : f64ValRat p10Hi ≤ f64ValRat M1 := by
                    by_cases h : f64ValRat p10Hi ≤ f64ValRat M1
                    · exact h
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_gt hp10HiF hM1F).mpr (by grind)
                      have hf : fcmpLeaf .gt .d p10Hi M1 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hM1F, hM10, hM11, hle⟩)
        refine wp_join_same (ts := [f64])
          (fun (pHi, ()) => f64IsFinite pHi = true ∧
            f64ValRat p00Hi ≤ f64ValRat pHi ∧ f64ValRat p01Hi ≤ f64ValRat pHi ∧
            f64ValRat p10Hi ≤ f64ValRat pHi ∧ f64ValRat p11Hi ≤ f64ValRat pHi)
          (fun _ (pHi, ()) ⟨hpHiF, hph0, hph1, hph2, hph3⟩ => by
            obtain ⟨hprodLo, hprodHi⟩ := iv_mul_rect_enclose hwLo hwHi (hvLo hvlF) (hvHi hvhF)
              (Rat.le_trans hpl0 hb00Lo) (Rat.le_trans hpl1 hb01Lo)
              (Rat.le_trans hpl2 hb10Lo) (Rat.le_trans hpl3 hb11Lo)
              (Rat.le_trans hb00Hi hph0) (Rat.le_trans hb01Hi hph1)
              (Rat.le_trans hb10Hi hph2) (Rat.le_trans hb11Hi hph3)
            sym =>
              fsteps_nogrp
              fcall hAddLo; rename_i accLo' haccLo'
              fcall hAddHi; rename_i accHi' haccHi'
              fsteps_nogrp
              · tactic =>
                  have haLoF : f64IsFinite accLo' = true :=
                    (f64IsFinite_iff_expMask accLo').mpr (by assumption)
                  have haHiF : f64IsFinite accHi' = true :=
                    (f64IsFinite_iff_expMask accHi').mpr (by assumption)
                  have h1 := (haccLo' haLoF).2.2
                  have h2 := (haccHi' haHiF).2.2
                  exact hNext accLo' accHi' haLoF haHiF (by grind) (by grind)
              all_goals tactic => exact hFalse)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hgt := (fcmpLeaf_eq_rat_gt hp11HiF hM2F).mp (by assumption)
                  exact ⟨hp11HiF, by grind, by grind, by grind, Rat.le_refl⟩
              · tactic =>
                  have hle : f64ValRat p11Hi ≤ f64ValRat M2 := by
                    by_cases h : f64ValRat p11Hi ≤ f64ValRat M2
                    · exact h
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_gt hp11HiF hM2F).mpr (by grind)
                      have hf : fcmpLeaf .gt .d p11Hi M2 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hM2F, hM20, hM21, hM22, hle⟩)
    all_goals tactic => exact hFalse

private theorem apply_post_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {yOutPtr : BitVec 64} {oJs : Tup Cont [[f64, f64, i64]]}
    {err2Hi maxErrHi i accLo accHi mid : BitVec 64}
    {n : Nat} {yOutCur : List (BitVec 64)} {Rrest : Mem 64 → Prop} {ml : Mem 64} {exI : Rat}
    (hiLt : i.toNat < n) (hyOutL : yOutCur.length = n)
    (hm : (array64 yOutPtr yOutCur ⋆ Rrest) ml)
    (hLo : f64ValRat accLo ≤ exI) (hHi : exI ≤ f64ValRat accHi)
    (herr2F : f64IsFinite err2Hi = true) (herr2NN : 0 ≤ f64ValRat err2Hi)
    (hmaxF : f64IsFinite maxErrHi = true) (hmaxNN : 0 ≤ f64ValRat maxErrHi)
    (hFalse : ∀ (yOut' : List (BitVec 64)) (m' : Mem 64),
      yOut'.length = n → (array64 yOutPtr yOut' ⋆ Rrest) m' → Q (false, ()) m')
    (hNext : ∀ (err2' maxErr' : BitVec 64) (m' : Mem 64),
      f64IsFinite mid = true →
      f64IsFinite err2' = true → 0 ≤ f64ValRat err2' →
      f64IsFinite maxErr' = true → 0 ≤ f64ValRat maxErr' →
      f64ValRat maxErrHi ≤ f64ValRat maxErr' →
      (f64ValRat mid - exI).abs ≤ f64ValRat maxErr' →
      f64ValRat err2Hi + ratSq (f64ValRat mid - exI) ≤ f64ValRat err2' →
      (array64 yOutPtr (yOutCur.set i.toNat mid) ⋆ Rrest) m' →
      oJs.1 (err2', maxErr', i + 1#64, ()) m') :
    wp Γ Q X (applyPostInnerSub yOutPtr oJs err2Hi maxErrHi i accLo accHi mid) ml := by
  unfold applyPostInnerSub
  sym =>
    fcall hSubHi; rename_i e1 he1
    fcall hSubHi; rename_i e2 he2
    fsteps_nogrp
    · ftactic =>
        have hmidF : f64IsFinite mid = true := (f64IsFinite_iff_expMask mid).mpr (by assumption)
        have he1F : f64IsFinite e1 = true := (f64IsFinite_iff_expMask e1).mpr (by assumption)
        have he2F : f64IsFinite e2 = true := (f64IsFinite_iff_expMask e2).mpr (by assumption)
        have he1Bd := (he1 he1F).2.2
        have he2Bd := (he2 he2F).2.2
        refine wp_join_same (ts := [f64])
          (fun (ei0, ()) => f64IsFinite ei0 = true ∧
            f64ValRat e1 ≤ f64ValRat ei0 ∧ f64ValRat e2 ≤ f64ValRat ei0)
          (fun _ (ei0, ()) ⟨hei0F, hei01, hei02⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hgt := (fcmpLeaf_eq_rat_gt he1F he2F).mp (by assumption)
                  exact ⟨he1F, Rat.le_refl, by grind⟩
              · tactic =>
                  have hle : f64ValRat e1 ≤ f64ValRat e2 := by
                    by_cases h : f64ValRat e1 ≤ f64ValRat e2
                    · exact h
                    · exfalso
                      have ht := (fcmpLeaf_eq_rat_gt he1F he2F).mpr (by grind)
                      have hf : fcmpLeaf .gt .d e1 e2 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨he2F, hle, Rat.le_refl⟩)
        refine wp_join_same (ts := [f64])
          (fun (ei, ()) => f64IsFinite ei = true ∧
            f64ValRat e1 ≤ f64ValRat ei ∧ f64ValRat e2 ≤ f64ValRat ei ∧ 0 ≤ f64ValRat ei)
          (fun _ (ei, ()) ⟨heiF, hei1, hei2, _⟩ => ?_)
          (fun _ hJ => by
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hlt := (fcmpLeaf_lt_zero_iff hei0F).mp (by assumption)
                  refine ⟨f64IsFinite_zero, ?_, ?_, ?_⟩ <;> rw [f64ValRat_zero'] <;> grind
              · tactic =>
                  have hge : 0 ≤ f64ValRat ei0 := by
                    by_cases h : 0 ≤ f64ValRat ei0
                    · exact h
                    · exfalso
                      have ht := (fcmpLeaf_lt_zero_iff hei0F).mpr (by grind)
                      have hf : fcmpLeaf .lt .d ei0 0#64 = false := by assumption
                      rw [hf] at ht; cases ht
                  exact ⟨hei0F, hei01, hei02, hge⟩)
        obtain ⟨habs, _⟩ := apply_entry_err_bound hLo hHi he1Bd he2Bd hei1 hei2
        sym =>
          fsteps_nogrp
          fcall hMulHi; rename_i ei2 hei2
          fcall hAddHi; rename_i err2' herr2'
          ftactic =>
            refine wp_join_same (ts := [f64])
              (fun (maxE', ()) => f64IsFinite maxE' = true ∧ 0 ≤ f64ValRat maxE' ∧
                f64ValRat maxErrHi ≤ f64ValRat maxE' ∧ f64ValRat ei ≤ f64ValRat maxE')
              (fun _ (maxE', ()) ⟨hmaxE'F, hmaxE'NN, hmeLe, heiLe⟩ => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have herr2'F : f64IsFinite err2' = true :=
                        (f64IsFinite_iff_expMask err2').mpr (by assumption)
                      obtain ⟨_, hei2F, haddBd⟩ := herr2' herr2'F
                      have hmulBd := (hei2 hei2F).2.2
                      have hsqBd : ratSq (f64ValRat mid - exI) ≤ f64ValRat ei2 :=
                        Rat.le_trans (ratSq_le_of_abs_le habs) hmulBd
                      have hsqNN : 0 ≤ ratSq (f64ValRat mid - exI) := ratSq_nonneg _
                      exact hNext err2' maxE' _ hmidF herr2'F (by grind) hmaxE'F hmaxE'NN hmeLe
                        (Rat.le_trans habs heiLe) (by grind) (by framecalc)
                  all_goals tactic => exact hFalse yOutCur ml hyOutL hm)
              (fun _ hJ => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgt := (fcmpLeaf_eq_rat_gt heiF hmaxF).mp (by assumption)
                      exact ⟨heiF, by grind, by grind, Rat.le_refl⟩
                  · tactic =>
                      have hle : f64ValRat ei ≤ f64ValRat maxErrHi := by
                        by_cases h : f64ValRat ei ≤ f64ValRat maxErrHi
                        · exact h
                        · exfalso
                          have ht := (fcmpLeaf_eq_rat_gt heiF hmaxF).mpr (by grind)
                          have hf : fcmpLeaf .gt .d ei maxErrHi = false := by assumption
                          rw [hf] at ht; cases ht
                      exact ⟨hmaxF, hmaxNN, Rat.le_refl, hle⟩)
    all_goals tactic => exact hFalse yOutCur ml hyOutL hm

private theorem apply_tap_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {yInPtr nBit modeBit wLoPtr wHiPtr : BitVec 64} {neg : Bool} {mBit : BitVec 64}
    {tJs : Tup Cont [[f64, f64, i64]]} {i accLo accHi t : BitVec 64}
    {mode : ShiftMode} {yInWs wLoWs wHiWs : List (BitVec 64)} {Rrest : Mem 64 → Prop} {ml : Mem 64}
    {fRat accEx : Rat}
    (hn2 : 2 ≤ nBit.toNat) (hnM : nBit.toNat ≤ bwenMaxDim) (hmLe : mBit.toNat ≤ 4)
    (hiLt : i.toNat < nBit.toNat) (htLt : t.toNat < 4)
    (hmode : decodeShiftMode modeBit.toNat = some mode)
    (hyInL : yInWs.length = nBit.toNat) (hwLoL : wLoWs.length = 4) (hwHiL : wHiWs.length = 4)
    (_hyInFin : ∀ k : Fin nBit.toNat, f64IsFinite (yInWs.getD k.val 0#64) = true)
    (hm : (array64 wLoPtr wLoWs ⋆ array64 wHiPtr wHiWs ⋆ array64 yInPtr yInWs ⋆ Rrest) ml)
    (haccLoF : f64IsFinite accLo = true) (haccHiF : f64IsFinite accHi = true)
    (haccLo : f64ValRat accLo ≤ accEx) (haccHi : accEx ≤ f64ValRat accHi)
    (hwEncl : ∀ k : Fin 4,
      f64IsFinite (wLoWs.getD k.val 0#64) = true ∧
      f64IsFinite (wHiWs.getD k.val 0#64) = true ∧
      f64ValRat (wLoWs.getD k.val 0#64) ≤ shfWeights mode fRat k ∧
      shfWeights mode fRat k ≤ f64ValRat (wHiWs.getD k.val 0#64))
    (hFalse : Q (false, ()) ml)
    (hNext : ∀ (accLo' accHi' : BitVec 64),
      let yVec : RVec nBit.toNat := fun k => f64ValRat (yInWs.getD k.val 0#64)
      let idxB : Nat :=
        if neg then i.toNat + 9 - mBit.toNat - t.toNat else i.toNat + mBit.toNat + t.toNat + 7
      let term : Rat := shfWeights mode fRat ⟨t.toNat, htLt⟩ *
        evalTapR mode yVec ⟨i.toNat, hiLt⟩ ((idxB : Int) - 8)
      f64IsFinite accLo' = true → f64IsFinite accHi' = true →
      f64ValRat accLo' ≤ accEx + term → accEx + term ≤ f64ValRat accHi' →
      tJs.1 (accLo', accHi', t + 1#64, ()) ml) :
    wp Γ Q X
      (applyTapBodySub yInPtr nBit modeBit neg mBit wLoPtr wHiPtr i tJs accLo accHi t) ml := by
  let yVec : RVec nBit.toNat := fun k => f64ValRat (yInWs.getD k.val 0#64)
  let idxBNat : Nat :=
    if neg then i.toNat + 9 - mBit.toNat - t.toNat else i.toNat + mBit.toNat + t.toNat + 7
  have hidxBLt : idxBNat < 2 ^ 60 := by
    unfold bwenMaxDim at hnM
    cases neg <;> simp only [idxBNat, ↓reduceIte, Bool.false_eq_true] <;> omega
  unfold applyTapBodySub
  refine wp_join_same (ts := [i64])
    (fun (idxB, ()) => idxB.toNat = idxBNat)
    (fun _ (idxB, ()) hidxBEq => ?_)
    (fun _ hJ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hnt : neg = true := by assumption
            subst hnt; dsimp only [idxBNat]; simp only [↓reduceIte]
            unfold bwenMaxDim at hnM
            have h9 : (i + (9 : BitVec 64)).toNat = i.toNat + 9 := by
              rw [BitVec.toNat_add, show (9 : BitVec 64).toNat = 9 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm9 : (i + (9 : BitVec 64) - mBit).toNat = i.toNat + 9 - mBit.toNat := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h9]; omega), h9]
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm9]; omega), hm9]
        · tactic =>
            have hnf : neg = false := by assumption
            subst hnf; dsimp only [idxBNat]; simp only [Bool.false_eq_true, ↓reduceIte]
            unfold bwenMaxDim at hnM
            have h1 : (i + mBit).toNat = i.toNat + mBit.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i + mBit + t).toNat = i.toNat + mBit.toNat + t.toNat := by
              rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, h2, show (7 : BitVec 64).toNat = 7 from rfl,
              Nat.mod_eq_of_lt (by omega)])
  let vEx : Rat := evalTapR mode yVec ⟨i.toNat, hiLt⟩ ((idxBNat : Int) - 8)
  refine wp_join_same (ts := [f64, f64])
    (fun (vl, vh, ()) =>
      (f64IsFinite vl = true → f64ValRat vl ≤ vEx) ∧
      (f64IsFinite vh = true → vEx ≤ f64ValRat vh))
    (fun _ (vl, vh, ()) ⟨hvLo, hvHi⟩ => by
      obtain ⟨hwLoF, hwHiF, hwLoB, hwHiB⟩ := hwEncl ⟨t.toNat, htLt⟩
      exact apply_tap_mul_wp hAddLo hAddHi hMulLo hMulHi htLt hwLoL hwHiL
        (sep_cast hm (by fperm)) haccLoF haccHiF haccLo haccHi hwLoF hwHiF hwLoB hwHiB
        hvLo hvHi hFalse hNext)
    (fun vJs hvJ => by
      refine wp_join_same (ts := [])
        (fun () => idxBNat < 8 ∨ nBit.toNat + 8 ≤ idxBNat)
        (fun _ () hOob => by
          refine wp_join_same (ts := [f64, f64])
            (fun (vl, vh, ()) =>
              (f64IsFinite vl = true → f64ValRat vl ≤ vEx) ∧
              (f64IsFinite vh = true → vEx ≤ f64ValRat vh))
            (fun _ (vl, vh, ()) hp => hvJ (vl, vh, ()) hp)
            (fun _ hJ2 => by
              sym =>
                fsteps_nogrp
                · -- mode == 0 (LINEAR_CLAMP): ternary on idxB < 8
                  ftactic =>
                    have hm0 : mode = .linearClamp := by
                      have h0 : modeBit = 0#64 := by assumption
                      rw [h0] at hmode; cases hmode; rfl
                    subst hm0
                    refine wp_join_same (ts := [f64])
                      (fun (v, ()) =>
                        (f64IsFinite v = true → f64ValRat v ≤ vEx) ∧
                        (f64IsFinite v = true → vEx ≤ f64ValRat v))
                      (fun _ (v, ()) hv => hJ2 (v, v, ()) hv)
                      (fun _ hJ3 => by
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hlt8 : idxBNat < 8 := by
                                have : idxB.toNat < (8 : BitVec 64).toNat := by assumption
                                rwa [hidxBEq] at this
                              have hget := getElem_eq_getD yInWs 0 (by omega) 0#64
                              have hev := evalTapR_idxB_clamp_lo yVec ⟨i.toNat, hiLt⟩ hlt8
                              dsimp only [vEx]; rw [hev, hget]
                              exact ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl⟩
                          · tactic =>
                              have hgeN8 : nBit.toNat + 8 ≤ idxBNat := by
                                have hnot : ¬(idxB.toNat < (8 : BitVec 64).toNat) := by assumption
                                rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hnot
                                rcases hOob with h | h <;> omega
                              have hget := getElem_eq_getD yInWs (nBit.toNat - 1) (by omega) 0#64
                              have hev := evalTapR_idxB_clamp_hi yVec ⟨i.toNat, hiLt⟩ hgeN8
                              dsimp only [vEx]; rw [hev, hget]
                              exact ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl⟩)
                · -- mode == 1 (CATMULL_LIN_EXTRAP): join of left/right linear extrap
                  ftactic =>
                    have hm1 : mode = .catmullLinExtrap := by
                      have hne : modeBit ≠ 0#64 := by assumption
                      cases mode with
                      | linearClamp =>
                        have : modeBit.toNat = 0 := by
                          unfold decodeShiftMode at hmode
                          match h : modeBit.toNat with
                          | 0 => rfl
                          | 1 => rw [h] at hmode; cases hmode
                          | _ + 2 => rw [h] at hmode; cases hmode
                        exact absurd (BitVec.eq_of_toNat_eq this) hne
                      | catmullLinExtrap => rfl
                    subst hm1
                    refine wp_join_same (ts := [f64, f64])
                      (fun (vl, vh, ()) =>
                        (f64IsFinite vl = true → f64ValRat vl ≤ vEx) ∧
                        (f64IsFinite vh = true → vEx ≤ f64ValRat vh))
                      (fun _ (vl, vh, ()) hv => hJ2 (vl, vh, ()) hv)
                      (fun _ hJ3 => by
                        sym =>
                          fsteps_nogrp
                          · -- idxB < 8: left linear extrapolation
                            fsteps_nogrp; fcall hSubLo; rename_i slLo hslLo
                            fsteps_nogrp; fcall hSubHi; rename_i slHi hslHi
                            fsteps_nogrp; fcall hMulHi; rename_i dmHi hdmHi
                            fsteps_nogrp; fcall hSubLo; rename_i vl hvl
                            fsteps_nogrp; fcall hMulLo; rename_i dmLo hdmLo
                            fsteps_nogrp; fcall hSubHi; rename_i vh hvh
                            fsteps_nogrp
                            tactic =>
                              have hlt8 : idxBNat < 8 := by
                                have : idxB.toNat < (8 : BitVec 64).toNat := by assumption
                                rwa [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at this
                              have hdVal : f64ValRat (packFloat .d
                                  (Float.Model.UnpackedFloat.ofInt .binary64
                                    ((8 - idxB.toNat : Nat) : Int))) =
                                  ((8 - idxBNat : Nat) : Rat) := by
                                rw [hidxBEq]
                                exact (uitofp64_exact_lt_2_53 (8 - idxBNat) (by omega)).2
                              have hg0 := getElem_eq_getD yInWs 0 (by omega) 0#64
                              have hg1 := getElem_eq_getD yInWs 1 (by omega) 0#64
                              have hev := evalTapR_idxB_extrap_lo hn2 yVec ⟨i.toNat, hiLt⟩ hlt8
                              have hdNN : (0 : Rat) ≤ ((8 - idxBNat : Nat) : Rat) := by
                                exact_mod_cast Nat.zero_le _
                              dsimp only [vEx]; rw [hev]
                              constructor
                              · intro hvlF
                                obtain ⟨_, hdmHiF, hvlB⟩ := hvl hvlF
                                obtain ⟨_, hslHiF, hdmHiB⟩ := hdmHi hdmHiF
                                have hslHiB := (hslHi hslHiF).2.2
                                rw [hg0, hg1] at hslHiB; rw [hg0] at hvlB; rw [hdVal] at hdmHiB
                                have hm := Rat.mul_le_mul_of_nonneg_left hslHiB hdNN
                                grind
                              · intro hvhF
                                obtain ⟨_, hdmLoF, hvhB⟩ := hvh hvhF
                                obtain ⟨_, hslLoF, hdmLoB⟩ := hdmLo hdmLoF
                                have hslLoB := (hslLo hslLoF).2.2
                                rw [hg0, hg1] at hslLoB; rw [hg0] at hvhB; rw [hdVal] at hdmLoB
                                have hm := Rat.mul_le_mul_of_nonneg_left hslLoB hdNN
                                grind
                          · -- idxB >= n + 8: right linear extrapolation
                            fsteps_nogrp; fcall hSubLo; rename_i srLo hsrLo
                            fsteps_nogrp; fcall hSubHi; rename_i srHi hsrHi
                            fsteps_nogrp; fcall hMulLo; rename_i dmLo hdmLo
                            fsteps_nogrp; fcall hAddLo; rename_i vl hvl
                            fsteps_nogrp; fcall hMulHi; rename_i dmHi hdmHi
                            fsteps_nogrp; fcall hAddHi; rename_i vh hvh
                            fsteps_nogrp
                            tactic =>
                              have hgeN8 : nBit.toNat + 8 ≤ idxBNat := by
                                have hnot : ¬(idxB.toNat < (8 : BitVec 64).toNat) := by assumption
                                rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hnot
                                rcases hOob with h | h <;> omega
                              have hdLt53 : idxBNat - nBit.toNat - 7 < 2 ^ 53 := by
                                unfold bwenMaxDim at hnM
                                cases neg <;>
                                  simp only [idxBNat, ↓reduceIte, Bool.false_eq_true] <;> omega
                              have hdVal : f64ValRat (packFloat .d
                                  (Float.Model.UnpackedFloat.ofInt .binary64
                                    ((idxB.toNat - nBit.toNat - 7 : Nat) : Int))) =
                                  ((idxBNat - nBit.toNat - 7 : Nat) : Rat) := by
                                rw [hidxBEq]
                                exact (uitofp64_exact_lt_2_53 (idxBNat - nBit.toNat - 7) hdLt53).2
                              have hg1 := getElem_eq_getD yInWs (nBit.toNat - 1) (by omega) 0#64
                              have hg2 := getElem_eq_getD yInWs (nBit.toNat - 2) (by omega) 0#64
                              have hev := evalTapR_idxB_extrap_hi hn2 yVec ⟨i.toNat, hiLt⟩ hgeN8
                              have hdNN : (0 : Rat) ≤ ((idxBNat - nBit.toNat - 7 : Nat) : Rat) := by
                                exact_mod_cast Nat.zero_le _
                              dsimp only [vEx]; rw [hev]
                              constructor
                              · intro hvlF
                                obtain ⟨_, hdmLoF, hvlB⟩ := hvl hvlF
                                obtain ⟨_, hsrLoF, hdmLoB⟩ := hdmLo hdmLoF
                                have hsrLoB := (hsrLo hsrLoF).2.2
                                rw [hg1, hg2] at hsrLoB; rw [hg1] at hvlB; rw [hdVal] at hdmLoB
                                have hm := Rat.mul_le_mul_of_nonneg_left hsrLoB hdNN
                                grind
                              · intro hvhF
                                obtain ⟨_, hdmHiF, hvhB⟩ := hvh hvhF
                                obtain ⟨_, hsrHiF, hdmHiB⟩ := hdmHi hdmHiF
                                have hsrHiB := (hsrHi hsrHiF).2.2
                                rw [hg1, hg2] at hsrHiB; rw [hg1] at hvhB; rw [hdVal] at hdmHiB
                                have hm := Rat.mul_le_mul_of_nonneg_left hsrHiB hdNN
                                grind)))
        (fun _ hOobJ => by
          sym =>
            fsteps_nogrp
            · -- in-bounds: 8 <= idxB < n + 8
              tactic =>
                have hge8 : 8 ≤ idxBNat := by
                  have hge : (8 : BitVec 64).toNat ≤ idxB.toNat := by assumption
                  rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hge; exact hge
                have hltN8 : idxBNat < nBit.toNat + 8 := by
                  have hlt : idxB.toNat < nBit.toNat + 8 := by assumption
                  rwa [← hidxBEq]
                have hget : yInWs[idxB.toNat - 8]'(by omega) =
                    yInWs.getD (idxBNat - 8) 0#64 := by
                  rw [getElem_eq_getD yInWs _ (by omega) 0#64, hidxBEq]
                have hev := evalTapR_idxB_in hn2 mode yVec ⟨i.toNat, hiLt⟩ hge8 hltN8
                dsimp only [vEx]; rw [hev, hget]
                exact ⟨fun _ => Rat.le_refl, fun _ => Rat.le_refl⟩
            · -- oob branch 1
              tactic =>
                first
                | (have hge : (nBit.toNat + 8) % 2 ^ 64 ≤ idxB.toNat := by assumption
                   unfold bwenMaxDim at hnM
                   rw [Nat.mod_eq_of_lt (by omega), hidxBEq] at hge; exact Or.inr hge)
                | (have hnotLt : ¬(idxB.toNat < nBit.toNat + 8) := by assumption
                   rw [hidxBEq] at hnotLt; exact Or.inr (by omega))
                | (have hnotGe : ¬((8 : BitVec 64).toNat ≤ idxB.toNat) := by assumption
                   rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hnotGe
                   exact Or.inl (by omega))
                | (have hlt : idxB.toNat < (8 : BitVec 64).toNat := by assumption
                   rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hlt; exact Or.inl hlt)
            · -- oob branch 2
              tactic =>
                first
                | (have hge : (nBit.toNat + 8) % 2 ^ 64 ≤ idxB.toNat := by assumption
                   unfold bwenMaxDim at hnM
                   rw [Nat.mod_eq_of_lt (by omega), hidxBEq] at hge; exact Or.inr hge)
                | (have hnotLt : ¬(idxB.toNat < nBit.toNat + 8) := by assumption
                   rw [hidxBEq] at hnotLt; exact Or.inr (by omega))
                | (have hnotGe : ¬((8 : BitVec 64).toNat ≤ idxB.toNat) := by assumption
                   rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hnotGe
                   exact Or.inl (by omega))
                | (have hlt : idxB.toNat < (8 : BitVec 64).toNat := by assumption
                   rw [hidxBEq, show (8 : BitVec 64).toNat = 8 from rfl] at hlt; exact Or.inl hlt)))

private theorem apply_outer_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {yInPtr yOutPtr nBit modeBit errPtr : BitVec 64} {neg : Bool} {mBit : BitVec 64}
    {mode : ShiftMode} {yInWs yOutWs wLoWs wHiWs : List (BitVec 64)} {e0 e1 : BitVec 64}
    {R : Mem 64 → Prop} {ml : Mem 64} {sRat fRat : Rat}
    (hn2 : 2 ≤ nBit.toNat) (hnM : nBit.toNat ≤ bwenMaxDim) (hmLe : mBit.toNat ≤ 4)
    (hmode : decodeShiftMode modeBit.toNat = some mode)
    (hneg : neg = decide (sRat < 0))
    (haEq : (if neg then -sRat else sRat) = (mBit.toNat : Rat) + fRat)
    (hf0 : 0 ≤ fRat) (hf1 : fRat < 1)
    (hyInL : yInWs.length = nBit.toNat) (hyOutL : yOutWs.length = nBit.toNat)
    (hwLoL : wLoWs.length = 4) (hwHiL : wHiWs.length = 4)
    (hyInFin : ∀ k : Fin nBit.toNat, f64IsFinite (yInWs.getD k.val 0#64) = true)
    (hwEncl : ∀ k : Fin 4,
      f64IsFinite (wLoWs.getD k.val 0#64) = true ∧
      f64IsFinite (wHiWs.getD k.val 0#64) = true ∧
      f64ValRat (wLoWs.getD k.val 0#64) ≤ shfWeights mode fRat k ∧
      shfWeights mode fRat k ≤ f64ValRat (wHiWs.getD k.val 0#64))
    (hm : (array64 yOutPtr yOutWs ⋆ cell64 errPtr e0 ⋆ cell64 (errPtr + 8#64) e1 ⋆
      array64 (errPtr + 16#64) wLoWs ⋆ array64 (errPtr + 48#64) wHiWs ⋆
      array64 yInPtr yInWs ⋆ R) ml)
    (hPost : ∀ (ok : Bool) (yOut' : List (BitVec 64)) (e0' e1' : BitVec 64) (m' : Mem 64),
      yOut'.length = nBit.toNat →
      (array64 yOutPtr yOut' ⋆ cell64 errPtr e0' ⋆ cell64 (errPtr + 8#64) e1' ⋆
        array64 (errPtr + 16#64) wLoWs ⋆ array64 (errPtr + 48#64) wHiWs ⋆
        array64 yInPtr yInWs ⋆ R) m' →
      (ok = true →
        let yInVec : RVec nBit.toNat := fun i => f64ValRat (yInWs.getD i.val 0#64)
        let yOutVec : RVec nBit.toNat := fun i => f64ValRat (yOut'.getD i.val 0#64)
        let yExact : RVec nBit.toNat := shiftOpVec mode nBit.toNat sRat yInVec
        (∀ i : Fin nBit.toNat, f64IsFinite (yOut'.getD i.val 0#64) = true) ∧
        f64IsFinite e0' = true ∧ 0 ≤ f64ValRat e0' ∧
        f64IsFinite e1' = true ∧ 0 ≤ f64ValRat e1' ∧
        normSq (vecSub yOutVec yExact) ≤ f64ValRat e0' ∧
        (∀ i : Fin nBit.toNat, (yOutVec i - yExact i).abs ≤ f64ValRat e1')) →
      Q (ok, ()) m') :
    wp Γ Q X (applyOuterSub yInPtr yOutPtr nBit modeBit errPtr neg mBit
      (errPtr + 16#64) (errPtr + 48#64)) ml := by
  let yInVec : RVec nBit.toNat := fun k => f64ValRat (yInWs.getD k.val 0#64)
  let yExact : RVec nBit.toNat := shiftOpVec mode nBit.toNat sRat yInVec
  unfold applyOuterSub
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (err2, maxE, i, ()) mL =>
      ∃ yOutCur : List (BitVec 64),
        yOutCur.length = nBit.toNat ∧
        (array64 yOutPtr yOutCur ⋆ cell64 errPtr e0 ⋆ cell64 (errPtr + 8#64) e1 ⋆
          array64 (errPtr + 16#64) wLoWs ⋆ array64 (errPtr + 48#64) wHiWs ⋆
          array64 yInPtr yInWs ⋆ R) mL ∧
        i.toNat ≤ nBit.toNat ∧
        f64IsFinite err2 = true ∧ 0 ≤ f64ValRat err2 ∧
        f64IsFinite maxE = true ∧ 0 ≤ f64ValRat maxE ∧
        (∀ k : Nat, k < i.toNat → (hkn : k < nBit.toNat) →
          f64IsFinite (yOutCur.getD k 0#64) = true ∧
          (f64ValRat (yOutCur.getD k 0#64) - yExact ⟨k, hkn⟩).abs ≤ f64ValRat maxE) ∧
        (List.range i.toNat).foldl (fun acc k =>
          acc + if hk : k < nBit.toNat then
            ratSq (f64ValRat (yOutCur.getD k 0#64) - yExact ⟨k, hk⟩) else 0) 0 ≤
          f64ValRat err2)
    (fun (_, _, i, ()) _ => nBit.toNat - i.toNat)
    (fun oJs hInit => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨yOutWs, hyOutL, hm, Nat.zero_le _,
            f64IsFinite_zero, by rw [f64ValRat_zero']; exact Rat.le_refl,
            f64IsFinite_zero, by rw [f64ValRat_zero']; exact Rat.le_refl,
            fun k hk _ => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega,
            by rw [show (0 : BitVec 64).toNat = 0 from rfl, f64ValRat_zero']; exact Rat.le_refl⟩)
    (fun oJs (err2, maxE, i, ()) mL hinv ih => by
      obtain ⟨yOutCur, hyOutCurL, hmL, hiLe, herr2F, herr2NN, hmaxF, hmaxNN, hprev, hsumLe⟩ := hinv
      sym =>
        fsteps_nogrp
        · -- i < n: run inner 4-tap loop
          ftactic =>
            have hiLt : i.toNat < nBit.toNat := by assumption
            have hOuterNext : ∀ (mid err2' maxE' : BitVec 64) (m' : Mem 64),
                f64IsFinite mid = true →
                f64IsFinite err2' = true → 0 ≤ f64ValRat err2' →
                f64IsFinite maxE' = true → 0 ≤ f64ValRat maxE' →
                f64ValRat maxE ≤ f64ValRat maxE' →
                (f64ValRat mid - yExact ⟨i.toNat, hiLt⟩).abs ≤ f64ValRat maxE' →
                f64ValRat err2 + ratSq (f64ValRat mid - yExact ⟨i.toNat, hiLt⟩) ≤ f64ValRat err2' →
                (array64 yOutPtr (yOutCur.set i.toNat mid) ⋆ cell64 errPtr e0 ⋆
                  cell64 (errPtr + 8#64) e1 ⋆ array64 (errPtr + 16#64) wLoWs ⋆
                  array64 (errPtr + 48#64) wHiWs ⋆ array64 yInPtr yInWs ⋆ R) m' →
                oJs (err2', maxE', i + 1#64, ()) m' := by
              intro mid err2' maxE' m' hmidF herr2'F herr2'NN hmaxE'F hmaxE'NN hmeLe hrowE
                hsumStep hm'
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                unfold bwenMaxDim at hnM
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ih (err2', maxE', i + 1#64, ()) m' (by dsimp only; rw [hi1]; omega)
                ⟨yOutCur.set i.toNat mid, by simp [hyOutCurL], hm', by rw [hi1]; omega,
                  herr2'F, herr2'NN, hmaxE'F, hmaxE'NN, ?_, ?_⟩
              · intro k hk hkn
                rw [hi1] at hk
                by_cases hki : k = i.toNat
                · subst hki
                  rw [← getElem_eq_getD _ _ (by simp [hyOutCurL]; omega),
                    List.getElem_set_self (by simp [hyOutCurL]; omega)]
                  exact ⟨hmidF, hrowE⟩
                · have hkLt : k < i.toNat := by omega
                  rw [← getElem_eq_getD _ _ (by simp [hyOutCurL]; omega),
                    List.getElem_set_ne (by omega) (by simp [hyOutCurL]; omega),
                    getElem_eq_getD _ _ (by omega)]
                  obtain ⟨hf, habs⟩ := hprev k hkLt hkn
                  exact ⟨hf, Rat.le_trans habs hmeLe⟩
              · rw [hi1, foldl_range_add_step, dite_eq_left hiLt,
                  ← getElem_eq_getD _ _ (by simp [hyOutCurL]; omega),
                  List.getElem_set_self (by simp [hyOutCurL]; omega)]
                have hcong : ∀ m : Nat, m ≤ i.toNat →
                    (List.range m).foldl (fun acc k =>
                      acc + if hk : k < nBit.toNat then
                        ratSq (f64ValRat ((yOutCur.set i.toNat mid).getD k 0#64) -
                          yExact ⟨k, hk⟩) else 0) 0 =
                    (List.range m).foldl (fun acc k =>
                      acc + if hk : k < nBit.toNat then
                        ratSq (f64ValRat (yOutCur.getD k 0#64) - yExact ⟨k, hk⟩) else 0) 0 := by
                  intro m hm
                  induction m with
                  | zero => rfl
                  | succ m' ihm =>
                    rw [foldl_range_add_step, foldl_range_add_step, ihm (by omega)]
                    congr 1
                    have hlt' : m' < nBit.toNat := by omega
                    rw [dite_eq_left hlt', dite_eq_left hlt',
                      ← getElem_eq_getD _ _ (by simp [hyOutCurL]; omega),
                      List.getElem_set_ne (by omega) (by simp [hyOutCurL]; omega),
                      getElem_eq_getD _ _ (by omega)]
                rw [hcong i.toNat (Nat.le_refl _)]
                grind
            refine wp_loop_inv_same (ts := [f64, f64, i64])
              (fun (accLo, accHi, t, ()) =>
                t.toNat ≤ 4 ∧ f64IsFinite accLo = true ∧ f64IsFinite accHi = true ∧
                let part : Rat := (List.range t.toNat).foldl (fun acc k =>
                  acc + if hk : k < 4 then
                    let idxB : Nat :=
                      if neg then i.toNat + 9 - mBit.toNat - k else i.toNat + mBit.toNat + k + 7
                    shfWeights mode fRat ⟨k, hk⟩ *
                      evalTapR mode yInVec ⟨i.toNat, hiLt⟩ ((idxB : Int) - 8)
                  else 0) 0
                f64ValRat accLo ≤ part ∧ part ≤ f64ValRat accHi)
              (fun (_, _, t, ()) => 4 - t.toNat)
              (fun tJs hTInit => by
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨by decide, f64IsFinite_zero,
                      by rw [show (0 : BitVec 64).toNat = 0 from rfl, f64ValRat_zero']
                         exact Rat.le_refl,
                      by rw [show (0 : BitVec 64).toNat = 0 from rfl, f64ValRat_zero']
                         exact Rat.le_refl⟩)
              (fun tJs (accLo, accHi, t, ()) htinv ihT => by
                obtain ⟨htLe, haccLoF, haccHiF, haccLoB, haccHiB⟩ := htinv
                sym =>
                  fsteps_nogrp
                  · -- t < 4
                    ftactic =>
                      have htLt : t.toNat < 4 := by assumption
                      exact apply_tap_body_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
                        hn2 hnM hmLe hiLt htLt hmode hyInL hwLoL hwHiL hyInFin
                        (sep_cast hmL (by fperm)) haccLoF haccHiF haccLoB haccHiB hwEncl
                        (hPost false yOutCur e0 e1 mL hyOutCurL hmL (fun h => absurd h (by decide)))
                        (fun accLo' accHi' haLoF haHiF haLoB haHiB => by
                          have ht1 : (t + 1#64).toNat = t.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          refine ihT (accLo', accHi', t + 1#64, ()) (by dsimp only; rw [ht1]; omega)
                            ⟨by rw [ht1]; omega, haLoF, haHiF, ?_, ?_⟩
                          · rw [ht1, foldl_range_add_step, dite_eq_left htLt]; exact haLoB
                          · rw [ht1, foldl_range_add_step, dite_eq_left htLt]; exact haHiB)
                  · -- t == 4: post-inner
                    ftactic =>
                      have ht4 : t.toNat = 4 := by
                        have hnot : ¬(t.toNat < (4 : BitVec 64).toNat) := by assumption
                        rw [show (4 : BitVec 64).toNat = 4 from rfl] at hnot
                        omega
                      rw [ht4, tap_sum4_eq_mirrored mode yInVec ⟨i.toNat, hiLt⟩ sRat neg
                        mBit.toNat fRat hmLe hneg haEq hf0 hf1] at haccLoB haccHiB
                      exact apply_post_inner_wp (oJs := (oJs, ())) (mid := r)
                        hAddHi hSubHi hMulHi hiLt hyOutCurL
                        (sep_cast hmL (by fperm))
                        haccLoB haccHiB herr2F herr2NN hmaxF hmaxNN
                        (fun yOut' m' hl' hm' => hPost false yOut' e0 e1 m' hl'
                          (sep_cast hm' (by fperm)) (fun h => absurd h (by decide)))
                        (fun err2' maxE' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
                          hOuterNext r err2' maxE' m' h1 h2 h3 h4 h5 h6 h7 h8
                            (sep_cast hm' (by fperm))))
        · -- i == n: write err_pair[0..1] and return true
          fsteps
          tactic =>
            have hiN : i.toNat = nBit.toNat := by
              have hnot : ¬(i.toNat < nBit.toNat) := by assumption
              omega
            refine hPost true yOutCur err2 maxE _ hyOutCurL (sep_cast (by assumption) (by fperm)) ?_
            intro _
            refine ⟨fun k => (hprev k.val (by omega) k.isLt).1, herr2F, herr2NN, hmaxF, hmaxNN, ?_,
              fun k => (hprev k.val (by omega) k.isLt).2⟩
            rw [normSq_vecSub_eq_foldl]
            rw [hiN] at hsumLe
            exact hsumLe)

/-! ## 4. Main Theorem: `bwen_shf_apply_vec_wp` (`<= std3`) -/

private theorem f64_le_four_of_abs {delta : BitVec 64} (hfin : f64IsFinite delta = true)
    (hle : fcmpLeaf .le .d (delta &&& 0x7FFFFFFFFFFFFFFF#64) 4616189618054758400#64 = true) :
    (f64ValRat delta).abs ≤ shf1MaxDelta := by
  have habsF : f64IsFinite (delta &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
    rw [f64IsFinite_fabs]; exact hfin
  have h1 := (fcmpLeaf_eq_rat_le habsF f64IsFinite_four).mp hle
  rw [f64ValRat_fabs, f64ValRat_four] at h1
  exact h1

private theorem f64_lt_of_ge_false {a c : BitVec 64}
    (ha : f64IsFinite a = true) (hc : f64IsFinite c = true)
    (hf : fcmpLeaf .ge .d a c = false) : f64ValRat a < f64ValRat c := by
  by_cases h : f64ValRat a < f64ValRat c
  · exact h
  · exfalso
    have ht := (fcmpLeaf_eq_rat_ge ha hc).mpr (by grind)
    rw [hf] at ht; cases ht

private theorem apply_nonzero_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hWts : Γ.Has "bwen_shf_weights" bwenShfWeightsSpec)
    {yInPtr yOutPtr nBit deltaBit modeBit errPtr : BitVec 64}
    {mode : ShiftMode} {yInWs yOutWs errWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hn2 : 2 ≤ nBit.toNat) (hnM : nBit.toNat ≤ bwenMaxDim)
    (hmode : decodeShiftMode modeBit.toNat = some mode)
    (hdelF : f64IsFinite deltaBit = true) (hdelBd : (f64ValRat deltaBit).abs ≤ shf1MaxDelta)
    (hyInL : yInWs.length = nBit.toNat) (hyOutL : yOutWs.length = nBit.toNat)
    (herrL : errWs.length = 10)
    (hyInFin : ∀ k : Fin nBit.toNat, f64IsFinite (yInWs.getD k.val 0#64) = true)
    (hm : (array64 yOutPtr yOutWs ⋆ array64 errPtr errWs ⋆ array64 yInPtr yInWs ⋆ R) m)
    (hPost : ∀ (ok : Bool) (yOutWs' errWs' : List (BitVec 64)) (m' : Mem 64),
      yOutWs'.length = nBit.toNat → errWs'.length = 10 →
      (array64 yOutPtr yOutWs' ⋆ array64 errPtr errWs' ⋆ array64 yInPtr yInWs ⋆ R) m' →
      (ok = true →
        f64IsFinite deltaBit = true ∧ (f64ValRat deltaBit).abs ≤ shf1MaxDelta ∧
        ∃ mode, decodeShiftMode modeBit.toNat = some mode ∧
          (∀ i : Fin nBit.toNat,
            f64IsFinite (yInWs.getD i.val 0#64) = true ∧
            f64IsFinite (yOutWs'.getD i.val 0#64) = true) ∧
          let err2Bit := errWs'.getD 0 0#64
          let maxErrBit := errWs'.getD 1 0#64
          let yInVec : RVec nBit.toNat := fun i => f64ValRat (yInWs.getD i.val 0#64)
          let yOutVec : RVec nBit.toNat := fun i => f64ValRat (yOutWs'.getD i.val 0#64)
          let yExact : RVec nBit.toNat := shiftOpVec mode nBit.toNat (-f64ValRat deltaBit) yInVec
          f64IsFinite err2Bit = true ∧ 0 ≤ f64ValRat err2Bit ∧
          f64IsFinite maxErrBit = true ∧ 0 ≤ f64ValRat maxErrBit ∧
          normSq (vecSub yOutVec yExact) ≤ f64ValRat err2Bit ∧
          (∀ i : Fin nBit.toNat, (yOutVec i - yExact i).abs ≤ f64ValRat maxErrBit)) →
      Q (ok, ()) m') :
    wp Γ Q X (applyNonZeroSub yInPtr yOutPtr nBit deltaBit modeBit errPtr) m := by
  have hFalse0 : Q (false, ()) m := hPost false yOutWs errWs m hyOutL herrL hm
    (fun h => absurd h (by decide))
  let sBit : BitVec 64 := deltaBit ^^^ 0x8000000000000000#64
  have hsF : f64IsFinite sBit = true := by
    dsimp only [sBit]; rw [f64IsFinite_fneg]; exact hdelF
  have hsVal : f64ValRat sBit = -f64ValRat deltaBit := f64ValRat_neg deltaBit
  let negB : Bool := fcmpLeaf .lt .d sBit 0#64
  have hnegEq : negB = decide (f64ValRat sBit < 0) := by
    dsimp only [negB]
    by_cases hlt : f64ValRat sBit < 0
    · rw [(fcmpLeaf_lt_zero_iff hsF).mpr hlt, decide_eq_true hlt]
    · rw [decide_eq_false hlt]
      cases h : fcmpLeaf .lt .d sBit 0#64
      · rfl
      · exact absurd ((fcmpLeaf_lt_zero_iff hsF).mp h) hlt
  unfold applyNonZeroSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [f64])
        (fun (aBit, ()) =>
          f64IsFinite aBit = true ∧
          f64ValRat aBit = (if negB then -f64ValRat sBit else f64ValRat sBit) ∧
          0 ≤ f64ValRat aBit ∧ f64ValRat aBit ≤ 4)
        (fun _ (aBit, ()) ⟨haF, haVal, ha0, ha4⟩ => ?_)
        (fun _ hJ => by
          sym =>
            fsteps_nogrp
            · tactic =>
                have hnt : negB = true := by assumption
                have hlt : f64ValRat sBit < 0 := by
                  rw [hnegEq] at hnt; exact of_decide_eq_true hnt
                refine ⟨by rw [f64IsFinite_fneg]; exact hsF,
                  by rw [hnt, f64ValRat_neg]; rfl,
                  by rw [f64ValRat_neg]; grind,
                  by rw [f64ValRat_neg, hsVal]; unfold shf1MaxDelta at hdelBd
                     unfold Rat.abs at hdelBd; split at hdelBd <;> grind⟩
            · tactic =>
                have hnf : negB = false := by assumption
                have hge : 0 ≤ f64ValRat sBit := by
                  have : ¬(f64ValRat sBit < 0) := by
                    rw [hnegEq] at hnf; exact of_decide_eq_false hnf
                  grind
                refine ⟨hsF, by rw [hnf]; rfl, hge,
                  by rw [hsVal] at hge ⊢; unfold shf1MaxDelta at hdelBd
                     unfold Rat.abs at hdelBd; split at hdelBd <;> grind⟩)
      refine wp_join_same (ts := [i64, f64])
        (fun (mBit, fBit, ()) =>
          mBit.toNat ≤ 4 ∧
          (f64IsFinite fBit = true → f64ValRat aBit = (mBit.toNat : Rat) + f64ValRat fBit))
        (fun _ (mBit, fBit, ()) ⟨hmLe, hmfEq⟩ => by
          sym =>
            fsteps_nogrp
            · -- f finite, 0 <= f < 1: call bwen_shf_weights then apply_outer_wp
              ftactic =>
                have hfF : f64IsFinite fBit = true :=
                  (f64IsFinite_iff_expMask fBit).mpr (by assumption)
                have hf0 : 0 ≤ f64ValRat fBit := by
                  have h1 := (fcmpLeaf_eq_rat_ge hfF f64IsFinite_zero).mp (by assumption)
                  rwa [f64ValRat_zero] at h1
                have hf1 : f64ValRat fBit < 1 := by
                  have h1 := (fcmpLeaf_eq_rat_lt hfF f64IsFinite_one).mp (by assumption)
                  rwa [f64ValRat_one] at h1
                have haDecomp : (if negB then -f64ValRat sBit else f64ValRat sBit) =
                    (mBit.toNat : Rat) + f64ValRat fBit :=
                  haVal.symm.trans (hmfEq hfF)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (fBit, modeBit, errPtr + (2 : BitVec 64) * 8,
                      errPtr + (6 : BitVec 64) * 8, ())) rfl (hWts _ _ _ _ ⟨fun _ => by
                        sym =>
                          fsteps_nogrp
                          tactic => exact hFalse0,
                      fun _ _ _ => ?_⟩)
                    have h16 : (2 : BitVec 64) * 8 = 16#64 := rfl
                    have h48 : (6 : BitVec 64) * 8 = 48#64 := rfl
                    rw [h16, h48]
                    rw [array64_err10_split herrL] at hm
                    refine ⟨(errWs.drop 2).take 4, errWs.drop 6,
                      array64 yOutPtr yOutWs ⋆ cell64 errPtr (errWs.getD 0 0#64) ⋆
                        cell64 (errPtr + 8#64) (errWs.getD 1 0#64) ⋆
                        array64 yInPtr yInWs ⋆ R,
                      sep_cast hm (by fperm), by simp [herrL], by simp [herrL],
                      fun ok wLo' wHi' m' hwLo'L hwHi'L hm' hWOk => by
                        cases ok with
                        | false =>
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine hPost false yOutWs
                                ([errWs.getD 0 0#64, errWs.getD 1 0#64] ++ wLo' ++ wHi') m'
                                hyOutL (by simp [hwLo'L, hwHi'L]) ?_
                                (fun h => absurd h (by decide))
                              rw [← array64_err10_join errPtr _ _ hwLo'L hwHi'L]
                              exact sep_cast hm' (by fperm)
                        | true =>
                          obtain ⟨_, _, _, mode', hmode', hwEncl⟩ := hWOk rfl
                          have hmeq : mode' = mode := by
                            rw [hmode] at hmode'; cases hmode'; rfl
                          rw [hmeq] at hwEncl
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact apply_outer_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
                                hn2 hnM hmLe hmode hnegEq haDecomp hf0 hf1
                                hyInL hyOutL hwLo'L hwHi'L hyInFin hwEncl
                                (sep_cast hm' (by fperm))
                                (fun ok' yOut' e0' e1' m'' hyO'L hm'' hOOk => by
                                  refine hPost ok' yOut' ([e0', e1'] ++ wLo' ++ wHi') m''
                                    hyO'L (by simp [hwLo'L, hwHi'L]) ?_ ?_
                                  · rw [← array64_err10_join errPtr e0' e1' hwLo'L hwHi'L]
                                    exact sep_cast hm'' (by fperm)
                                  · intro hok'T
                                    obtain ⟨hyOF, he0F, he0NN, he1F, he1NN, hnsq, hlinf⟩ :=
                                      hOOk hok'T
                                    rw [hsVal] at hnsq hlinf
                                    exact ⟨hdelF, hdelBd, mode, hmode,
                                      fun k => ⟨hyInFin k, hyOF k⟩,
                                      he0F, he0NN, he1F, he1NN, hnsq, hlinf⟩)⟩
            all_goals tactic => exact hFalse0)
        (fun _ hJ => by
          sym =>
            fsteps_nogrp
            · -- a >= 4.0 -> m = 4, f = 0.0
              tactic =>
                have hge4 : 4 ≤ f64ValRat aBit := by
                  have h1 := (fcmpLeaf_eq_rat_ge haF f64IsFinite_four).mp (by assumption)
                  rwa [f64ValRat_four] at h1
                intro _
                rw [show (4 : BitVec 64).toNat = 4 from rfl, f64ValRat_zero']
                grind
            · -- a < 4.0: nested group for a >= 3.0 / 2.0 / 1.0 / 0.0
              ftactic =>
                have hlt4 : f64ValRat aBit < 4 := by
                  have h1 := f64_lt_of_ge_false haF f64IsFinite_four (by assumption)
                  rwa [f64ValRat_four] at h1
                refine wp_join_same (ts := [i64, f64])
                  (fun (mB, fB, ()) => mB.toNat ≤ 4 ∧
                    (f64IsFinite fB = true → f64ValRat aBit = (mB.toNat : Rat) + f64ValRat fB))
                  (fun _ xs hxs => hJ xs hxs)
                  (fun _ hJ3 => by
                    sym =>
                      fsteps_nogrp
                      · -- 3.0 <= a < 4.0
                        tactic =>
                          have hge3 : 3 ≤ f64ValRat aBit := by
                            have h1 := (fcmpLeaf_eq_rat_ge haF f64IsFinite_three).mp (by assumption)
                            rwa [f64ValRat_three] at h1
                          intro hfF
                          have hrEq : r = f64Sub aBit 0x4008000000000000#64 :=
                            (floatResultRel_eq_pack_of_finite (by assumption) hfF).2
                          rw [hrEq] at hfF ⊢
                          have hsub := f64Sub_int_exact_123 (m := 3) haF f64IsFinite_three
                            hfF f64ValRat_three (Or.inr (Or.inr rfl)) (by grind) (by grind)
                          rw [show (3 : BitVec 64).toNat = 3 from rfl, hsub]; grind
                      · -- a < 3.0
                        ftactic =>
                          have hlt3 : f64ValRat aBit < 3 := by
                            have h1 := f64_lt_of_ge_false haF f64IsFinite_three (by assumption)
                            rwa [f64ValRat_three] at h1
                          refine wp_join_same (ts := [i64, f64])
                            (fun (mB, fB, ()) => mB.toNat ≤ 4 ∧
                              (f64IsFinite fB = true →
                                f64ValRat aBit = (mB.toNat : Rat) + f64ValRat fB))
                            (fun _ xs hxs => hJ3 xs hxs)
                            (fun _ hJ2 => by
                              sym =>
                                fsteps_nogrp
                                · -- 2.0 <= a < 3.0
                                  tactic =>
                                    have hge2 : 2 ≤ f64ValRat aBit := by
                                      have h1 :=
                                        (fcmpLeaf_eq_rat_ge haF f64IsFinite_two).mp (by assumption)
                                      rwa [f64ValRat_two] at h1
                                    intro hfF
                                    have hrEq : r = f64Sub aBit 0x4000000000000000#64 :=
                                      (floatResultRel_eq_pack_of_finite (by assumption) hfF).2
                                    rw [hrEq] at hfF ⊢
                                    have hsub := f64Sub_int_exact_123 (m := 2) haF f64IsFinite_two
                                      hfF f64ValRat_two (Or.inr (Or.inl rfl)) (by grind) (by grind)
                                    rw [show (2 : BitVec 64).toNat = 2 from rfl, hsub]; grind
                                · -- a < 2.0
                                  ftactic =>
                                    have hlt2 : f64ValRat aBit < 2 := by
                                      have h1 :=
                                        f64_lt_of_ge_false haF f64IsFinite_two (by assumption)
                                      rwa [f64ValRat_two] at h1
                                    refine wp_join_same (ts := [i64, f64])
                                      (fun (mB, fB, ()) => mB.toNat ≤ 4 ∧
                                        (f64IsFinite fB = true →
                                          f64ValRat aBit = (mB.toNat : Rat) + f64ValRat fB))
                                      (fun _ xs hxs => hJ2 xs hxs)
                                      (fun _ hJ1 => by
                                        sym =>
                                          fsteps_nogrp
                                          · -- 1.0 <= a < 2.0
                                            tactic =>
                                              have hge1 : 1 ≤ f64ValRat aBit := by
                                                have h1 := (fcmpLeaf_eq_rat_ge haF
                                                  f64IsFinite_one).mp (by assumption)
                                                rwa [f64ValRat_one] at h1
                                              intro hfF
                                              have hrEq : r = f64Sub aBit 0x3FF0000000000000#64 :=
                                                (floatResultRel_eq_pack_of_finite
                                                  (by assumption) hfF).2
                                              rw [hrEq] at hfF ⊢
                                              have hsub := f64Sub_int_exact_123 (m := 1) haF
                                                f64IsFinite_one hfF f64ValRat_one (Or.inl rfl)
                                                (by grind) (by grind)
                                              rw [show (1 : BitVec 64).toNat = 1 from rfl, hsub]
                                              grind
                                          · -- 0.0 <= a < 1.0
                                            tactic =>
                                              intro _
                                              rw [show (0 : BitVec 64).toNat = 0 from rfl]
                                              grind))))

public theorem bwen_shf_apply_vec_wp {Γ : Env}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hWts : Γ.Has "bwen_shf_weights" bwenShfWeightsSpec) :
    ∀ xs m Q X, bwenShfApplyVecSpec xs m Q X →
      Func.wp Γ bwen_shf_apply_vec_body xs m Q X := by
  intro (yInPtr, yOutPtr, nBit, deltaBit, modeBit, errPtr, ()) m Q X ⟨hEarly, hMain⟩
  by_cases hbad : yInPtr = 0#64 ∨ yOutPtr = 0#64 ∨ errPtr = 0#64 ∨
      nBit.toNat < 2 ∨ bwenMaxDim < nBit.toNat ∨ 1 < modeBit.toNat
  · have hQ := hEarly hbad
    unfold Func.wp bwen_shf_apply_vec_body
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first
        | exact hQ
        | (have h1 : yInPtr ≠ 0 := by assumption
           have h2 : yOutPtr ≠ 0 := by assumption
           have h3 : errPtr ≠ 0 := by assumption
           have h4 : ¬(nBit.toNat < (2 : BitVec 64).toNat) := by assumption
           have h5 : ¬((1048576 : BitVec 64).toNat < nBit.toNat) := by assumption
           have h6 : ¬((1 : BitVec 64).toNat < modeBit.toNat) := by assumption
           rw [show (2 : BitVec 64).toNat = 2 from rfl] at h4
           rw [show (1048576 : BitVec 64).toNat = 1048576 from rfl] at h5
           rw [show (1 : BitVec 64).toNat = 1 from rfl] at h6
           rcases hbad with rfl | rfl | rfl | h | h | h
           · exact absurd rfl h1
           · exact absurd rfl h2
           · exact absurd rfl h3
           · omega
           · unfold bwenMaxDim at h; omega
           · omega)
  · have hyInNe : yInPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hyOutNe : yOutPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have herrNe : errPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hn2 : 2 ≤ nBit.toNat := by
      by_cases h : 2 ≤ nBit.toNat; · exact h
      · exfalso; exact hbad (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    have hnM : nBit.toNat ≤ bwenMaxDim := by
      by_cases h : nBit.toNat ≤ bwenMaxDim; · exact h
      · exfalso; exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    have hmodeLe : modeBit.toNat ≤ 1 := by
      by_cases h : modeBit.toNat ≤ 1; · exact h
      · exfalso; exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    obtain ⟨mode, hmode⟩ : ∃ mode : ShiftMode, decodeShiftMode modeBit.toNat = some mode := by
      have h01 : modeBit.toNat = 0 ∨ modeBit.toNat = 1 := by omega
      rcases h01 with h0 | h1
      · exact ⟨.linearClamp, by rw [h0]; rfl⟩
      · exact ⟨.catmullLinExtrap, by rw [h1]; rfl⟩
    obtain ⟨yInWs, yOutWs, errWs, R, hm, hyInL, hyOutL, herrL, hPost⟩ :=
      hMain hyInNe hyOutNe herrNe hn2 hnM hmodeLe
    have hFalse0 : Q (false, ()) m := hPost false yOutWs errWs m hyOutL herrL hm
      (fun h => absurd h (by decide))
    have hnM' : nBit.toNat ≤ 1048576 := hnM
    unfold Func.wp bwen_shf_apply_vec_body
    sym =>
      fsteps_nogrp
      · -- all 8 entry guards passed: enter chk < n finiteness loop
        ftactic =>
          have hdelF : f64IsFinite deltaBit = true :=
            (f64IsFinite_iff_expMask deltaBit).mpr (by assumption)
          have hdelBd : (f64ValRat deltaBit).abs ≤ shf1MaxDelta :=
            f64_le_four_of_abs hdelF (by assumption)
          refine wp_loop_inv_same (ts := [i64])
            (fun (chk, ()) => chk.toNat ≤ nBit.toNat ∧
              ∀ k < chk.toNat, f64IsFinite (yInWs.getD k 0#64) = true)
            (fun (chk, ()) => nBit.toNat - chk.toNat)
            (fun cJs hCInit => by
              sym =>
                fsteps_nogrp
                tactic =>
                  exact ⟨Nat.zero_le _, fun k hk => by
                    rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩)
            (fun cJs (chk, ()) ⟨hchkLe, hchkPrev⟩ ihC => by
              sym =>
                fsteps_nogrp
                · -- chk < n: measure decrease
                  tactic =>
                    have hlt : chk.toNat < nBit.toNat := by assumption
                    have hc1 : (chk + (1 : BitVec 64)).toNat = chk.toNat + 1 := by
                      unfold bwenMaxDim at hnM
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hc1]; omega
                · -- chk < n: invariant preserved at chk + 1
                  tactic =>
                    have hlt : chk.toNat < nBit.toNat := by assumption
                    have hget := getElem_eq_getD yInWs chk.toNat (by omega) 0#64
                    have hfin : f64IsFinite (yInWs.getD chk.toNat 0#64) = true := by
                      rw [← hget]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hc1 : (chk + (1 : BitVec 64)).toNat = chk.toNat + 1 := by
                      unfold bwenMaxDim at hnM
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨by rw [hc1]; omega, ?_⟩
                    intro k hk; rw [hc1] at hk
                    by_cases hkeq : k = chk.toNat
                    · subst hkeq; exact hfin
                    · exact hchkPrev k (by omega)
                · -- chk < n and y_in[chk] non-finite -> false
                  tactic => exact hFalse0
                · -- chk == n, delta == 0.0 fast path
                  ftactic =>
                    have hchkN : chk.toNat = nBit.toNat := by
                      have hnot : ¬(chk.toNat < nBit.toNat) := by assumption
                      omega
                    have hyInFin : ∀ k : Fin nBit.toNat,
                        f64IsFinite (yInWs.getD k.val 0#64) = true :=
                      fun k => hchkPrev k.val (by omega)
                    have hdel0 : f64ValRat deltaBit = 0 := by
                      have h1 := (fcmpLeaf_eq_rat_eq hdelF f64IsFinite_zero).mp (by assumption)
                      rwa [f64ValRat_zero] at h1
                    refine wp_loop_inv (ts := [i64])
                      (fun (k, ()) mL =>
                        ∃ yOutCur : List (BitVec 64),
                          yOutCur.length = nBit.toNat ∧
                          (array64 yOutPtr yOutCur ⋆ array64 errPtr errWs ⋆
                            array64 yInPtr yInWs ⋆ R) mL ∧
                          k.toNat ≤ nBit.toNat ∧
                          ∀ j < k.toNat, yOutCur.getD j 0#64 = yInWs.getD j 0#64)
                      (fun (k, ()) _ => nBit.toNat - k.toNat)
                      (fun kJs hKInit => by
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            exact ⟨yOutWs, hyOutL, hm, Nat.zero_le _,
                              fun j hj => by
                                rw [show (0 : BitVec 64).toNat = 0 from rfl] at hj; omega⟩)
                      (fun kJs (k, ()) mL ⟨yOutCur, hyOCL, hmL, hkLe, hkPrev⟩ ihK => by
                        sym =>
                          fsteps_nogrp
                          · -- k < n: measure decrease
                            tactic =>
                              have hkLt : k.toNat < nBit.toNat := by assumption
                              have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
                                unfold bwenMaxDim at hnM
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              rw [hk1]; omega
                          · -- k < n: invariant preserved at k + 1
                            tactic =>
                              have hkLt : k.toNat < nBit.toNat := by assumption
                              have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
                                unfold bwenMaxDim at hnM
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨yOutCur.set k.toNat (yInWs[k.toNat]'(by omega)),
                                by simp [hyOCL], (by framecalc), by rw [hk1]; omega, ?_⟩
                              intro j hj; rw [hk1] at hj
                              by_cases hjk : j = k.toNat
                              · subst hjk
                                rw [← getElem_eq_getD _ _ (by simp [hyOCL]; omega),
                                  List.getElem_set_self (by simp [hyOCL]; omega),
                                  getElem_eq_getD _ _ (by omega)]
                              · rw [← getElem_eq_getD _ _ (by simp [hyOCL]; omega),
                                  List.getElem_set_ne (by omega) (by simp [hyOCL]; omega),
                                  getElem_eq_getD _ _ (by omega)]
                                exact hkPrev j (by omega)
                          · -- k == n: write err_pair[0] = 0, err_pair[1] = 0, return true
                            tactic =>
                              have hkN : k.toNat = nBit.toNat := by
                                have hnot : ¬(k.toNat < nBit.toNat) := by assumption
                                omega
                              let errOut := (errWs.set 0 0#64).set 1 0#64
                              have herrOutL : errOut.length = 10 := by
                                dsimp only [errOut]; simp [herrL]
                              have he0 : errOut.getD 0 0#64 = 0#64 := by
                                dsimp only [errOut]
                                rw [← getElem_eq_getD _ 0 (by simp [herrL]),
                                  List.getElem_set_ne (by omega) (by simp [herrL]),
                                  List.getElem_set_self (by simp [herrL])]
                              have he1 : errOut.getD 1 0#64 = 0#64 := by
                                dsimp only [errOut]
                                rw [← getElem_eq_getD _ 1 (by simp [herrL]),
                                  List.getElem_set_self (by simp [herrL])]
                              refine hPost true yOutCur errOut _ hyOCL herrOutL ?_ ?_
                              · dsimp only [errOut]; framecalc
                              · intro _
                                have hyEq : ∀ j : Fin nBit.toNat,
                                    yOutCur.getD j.val 0#64 = yInWs.getD j.val 0#64 :=
                                  fun j => hkPrev j.val (by omega)
                                refine ⟨hdelF, hdelBd, mode, hmode,
                                  fun j => ⟨hyInFin j, by rw [hyEq j]; exact hyInFin j⟩,
                                  by rw [he0]; exact f64IsFinite_zero,
                                  by rw [he0, f64ValRat_zero]; exact Rat.le_refl,
                                  by rw [he1]; exact f64IsFinite_zero,
                                  by rw [he1, f64ValRat_zero]; exact Rat.le_refl,
                                  ?_, ?_⟩
                                · rw [he0, hdel0, show (-0 : Rat) = 0 by grind, shiftOp_zero_id,
                                    f64ValRat_zero]
                                  have hz : normSq (vecSub
                                      (fun i : Fin nBit.toNat =>
                                        f64ValRat (yOutCur.getD i.val 0#64))
                                      (fun i : Fin nBit.toNat =>
                                        f64ValRat (yInWs.getD i.val 0#64))) = 0 := by
                                    unfold normSq vecSub ratSq
                                    have h0 : ∀ i : Fin nBit.toNat,
                                        (f64ValRat (yOutCur.getD i.val 0#64) -
                                          f64ValRat (yInWs.getD i.val 0#64)) *
                                        (f64ValRat (yOutCur.getD i.val 0#64) -
                                          f64ValRat (yInWs.getD i.val 0#64)) = 0 := fun i => by
                                      rw [hyEq i]; grind
                                    rw [finSum_congr h0, finSum_zero]
                                  rw [hz]; exact Rat.le_refl
                                · intro j
                                  dsimp only
                                  rw [he1, hdel0, show (-0 : Rat) = 0 by grind, shiftOp_zero_id,
                                    hyEq j, f64ValRat_zero]
                                  unfold Rat.abs; split <;> grind)
                · -- chk == n, delta != 0.0: delegate to apply_nonzero_wp
                  ftactic =>
                    have hchkN : chk.toNat = nBit.toNat := by
                      have hnot : ¬(chk.toNat < nBit.toNat) := by assumption
                      omega
                    have hyInFin : ∀ k : Fin nBit.toNat,
                        f64IsFinite (yInWs.getD k.val 0#64) = true :=
                      fun k => hchkPrev k.val (by omega)
                    exact apply_nonzero_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hWts
                      hn2 hnM hmode hdelF hdelBd hyInL hyOutL herrL hyInFin hm hPost)
      all_goals tactic => exact hFalse0

#assert_std3 bwen_shf_apply_vec_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec
