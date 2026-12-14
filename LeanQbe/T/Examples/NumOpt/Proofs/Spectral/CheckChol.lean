/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.CheckChol`: WP Proof for `bwen_sc_check_chol_banded` (`<= std3`)

Verifies `bwen_sc_check_chol_banded` (`bwen_spectral_cond.h:202-263`) against
`bwenScCheckCholBandedSpec`:
1. Validates pointers, `1 ≤ n ≤ bwenMaxDim`, `b ≤ spcMaxBw`, `b < n`, and `tol_chol ≥ 0` finite.
2. Loop 1 certifies finiteness of all `(b + 1) * n` entries of `L_band` and `M_band`.
3. Loop 2 checks non-negativity of the diagonal of `L_band`.
4. Nested Loops 3–5 (`j < n`, `d ≤ min(b, n - 1 - j)`, `k0 ≤ k ≤ j`) accumulate outward-rounded
   bounds on `‖L L^T - M‖_F^2`, matching `lowerBand_gram_eq_band_foldl` and
   `frobSq_sym_banded_eq_lower_sum`.
5. Post-loop takes `frob_hi = f64_sqrt_hi(frob_sq_hi)`, checks finiteness and optional
   `tol_chol > 0 → frob_hi ≤ tol_chol`, and stores `*err_out = frob_hi`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CheckChol

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Banded Frobenius & Interval Arithmetic Helpers -/

private def cholErr (n b : Nat) (lws mws : List (BitVec 64)) : Mat n n :=
  matSub (decodeLowerBand n b lws).gram (decodeSymBandMat n b mws)

private def cholRowSum (n b : Nat) (lws mws : List (BitVec 64)) (j cnt : Nat) : Rat :=
  (List.range cnt).foldl (fun dacc d =>
    dacc + if hj : j + d < n then
      (if d = 0 then 1 else 2) *
        ratSq (cholErr n b lws mws ⟨j + d, hj⟩ ⟨j, by omega⟩)
    else 0) 0

private def cholOuterSum (n b : Nat) (lws mws : List (BitVec 64)) (cnt : Nat) : Rat :=
  (List.range cnt).foldl (fun acc j =>
    acc + cholRowSum n b lws mws j (min b (n - 1 - j) + 1)) 0

private def cholGramSum (n b : Nat) (lws : List (BitVec 64))
    (rowI j k0 cnt : Nat) : Rat :=
  let L := decodeLowerBand n b lws
  (List.range cnt).foldl (fun acc t =>
    let k := k0 + t
    acc + L.band (rowI - k) k * L.band (j - k) k) 0

private theorem cholErr_symm (n b : Nat) (lws mws : List (BitVec 64)) (i j : Fin n) :
    cholErr n b lws mws i j = cholErr n b lws mws j i := by
  unfold cholErr matSub decodeSymBandMat
  rw [lowerBand_gram_symm, symBandMat_symm]

private theorem cholErr_zero_outside (n b : Nat) (lws mws : List (BitVec 64)) (i j : Fin n)
    (hgt : b < i.val - j.val ∨ b < j.val - i.val) :
    cholErr n b lws mws i j = 0 := by
  unfold cholErr matSub
  rw [lowerBand_gram_zero_outside _ i j hgt]
  have hM : decodeSymBandMat n b mws i j = 0 := by
    unfold decodeSymBandMat symBandMat
    by_cases hle : j.val ≤ i.val
    · rw [ite_eq_left hle, ite_eq_right (by omega : ¬(i.val - j.val ≤ b))]
    · rw [ite_eq_right hle, ite_eq_right (by omega : ¬(j.val - i.val ≤ b))]
  rw [hM]; grind

private theorem frobSq_cholErr_eq_outerSum (n b : Nat) (lws mws : List (BitVec 64)) :
    frobSq (cholErr n b lws mws) = cholOuterSum n b lws mws n :=
  frobSq_sym_banded_eq_lower_sum (cholErr n b lws mws)
    (cholErr_symm n b lws mws) (cholErr_zero_outside n b lws mws)

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem decodeSymBandMat_lower {n b : Nat} (mws : List (BitVec 64))
    {j d : Nat} (hd : d ≤ b) (hjd : j + d < n) :
    decodeSymBandMat n b mws ⟨j + d, hjd⟩ ⟨j, by omega⟩ =
      f64ValRat (mws.getD (d * n + j) 0#64) := by
  unfold decodeSymBandMat symBandMat
  rw [ite_eq_left (by omega : j ≤ j + d),
    ite_eq_left (by omega : j + d - j ≤ b),
    show j + d - j = d by omega]
  dsimp only
  rw [ite_eq_left ⟨hd, by omega⟩]

private theorem cholErr_lower_eq {n b : Nat} (lws mws : List (BitVec 64))
    {j d : Nat} (hd : d ≤ b) (hjd : j + d < n) :
    let rowI := j + d
    let k0 := if b < rowI then rowI - b else 0
    cholErr n b lws mws ⟨rowI, hjd⟩ ⟨j, by omega⟩ =
      cholGramSum n b lws rowI j k0 (j + 1 - k0) -
        f64ValRat (mws.getD (d * n + j) 0#64) := by
  intro rowI k0
  unfold cholErr matSub cholGramSum
  rw [lowerBand_gram_eq_band_foldl (decodeLowerBand n b lws) ⟨j, by omega⟩ d hd hjd,
    decodeSymBandMat_lower mws hd hjd]

private theorem cholGramSum_step {n b : Nat} (lws : List (BitVec 64))
    {rowI j k0 t : Nat} (hri : rowI - (k0 + t) ≤ b) (hjk : j - (k0 + t) ≤ b)
    (hkLt : k0 + t < n) :
    cholGramSum n b lws rowI j k0 (t + 1) =
      cholGramSum n b lws rowI j k0 t +
        f64ValRat (lws.getD ((rowI - (k0 + t)) * n + (k0 + t)) 0#64) *
        f64ValRat (lws.getD ((j - (k0 + t)) * n + (k0 + t)) 0#64) := by
  unfold cholGramSum
  rw [foldl_range_add_step]
  dsimp only [decodeLowerBand]
  rw [ite_eq_left ⟨hri, hkLt⟩, ite_eq_left ⟨hjk, hkLt⟩]

private theorem cholRowSum_step {n b : Nat} (lws mws : List (BitVec 64))
    {j d : Nat} (hjd : j + d < n) :
    cholRowSum n b lws mws j (d + 1) =
      cholRowSum n b lws mws j d +
        (if d = 0 then 1 else 2) *
          ratSq (cholErr n b lws mws ⟨j + d, hjd⟩ ⟨j, by omega⟩) := by
  unfold cholRowSum
  rw [foldl_range_add_step, dite_eq_left hjd]

private theorem cholOuterSum_step (n b : Nat) (lws mws : List (BitVec 64)) (j : Nat) :
    cholOuterSum n b lws mws (j + 1) =
      cholOuterSum n b lws mws j + cholRowSum n b lws mws j (min b (n - 1 - j) + 1) := by
  unfold cholOuterSum
  rw [foldl_range_add_step]

private theorem ratSq_le_of_abs_le {e a : Rat} (hle : e.abs ≤ a) :
    ratSq e ≤ a * a := by
  have hnn : 0 ≤ e.abs := rat_abs_nonneg e
  have hann : 0 ≤ a := Rat.le_trans hnn hle
  have hsq : ratSq e = e.abs * e.abs := by
    unfold ratSq; rw [rat_abs_eq]; split <;> grind
  rw [hsq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hnn)
    (Rat.mul_le_mul_of_nonneg_right hle hann)

private theorem abs_le_of_interval_gt {diffLo diffHi : BitVec 64} {e : Rat}
    (hloF : f64IsFinite diffLo = true) (hhiF : f64IsFinite diffHi = true)
    (hloLe : f64ValRat diffLo ≤ e) (hhiGe : e ≤ f64ValRat diffHi)
    (hgt : fcmpLeaf .gt .d (diffLo &&& 0x7FFFFFFFFFFFFFFF#64)
      (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) = true) :
    e.abs ≤ f64ValRat (diffLo &&& 0x7FFFFFFFFFFFFFFF#64) := by
  have ha1F : f64IsFinite (diffLo &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
    rw [f64IsFinite_fabs]; exact hloF
  have ha2F : f64IsFinite (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
    rw [f64IsFinite_fabs]; exact hhiF
  have hrat := (fcmpLeaf_eq_rat_gt ha1F ha2F).mp hgt
  rw [f64ValRat_fabs, f64ValRat_fabs] at hrat
  rw [f64ValRat_fabs, rat_abs_eq e, rat_abs_eq (f64ValRat diffLo),
    rat_abs_eq (f64ValRat diffHi)] at *
  split <;> split at hrat <;> split at hrat <;> grind

private theorem abs_le_of_interval_not_gt {diffLo diffHi : BitVec 64} {e : Rat}
    (hloF : f64IsFinite diffLo = true) (hhiF : f64IsFinite diffHi = true)
    (hloLe : f64ValRat diffLo ≤ e) (hhiGe : e ≤ f64ValRat diffHi)
    (hngt : fcmpLeaf .gt .d (diffLo &&& 0x7FFFFFFFFFFFFFFF#64)
      (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) = false) :
    e.abs ≤ f64ValRat (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) := by
  have ha1F : f64IsFinite (diffLo &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
    rw [f64IsFinite_fabs]; exact hloF
  have ha2F : f64IsFinite (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
    rw [f64IsFinite_fabs]; exact hhiF
  have hle : f64ValRat (diffLo &&& 0x7FFFFFFFFFFFFFFF#64) ≤
      f64ValRat (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) :=
    Classical.byContradiction fun hlt => by
      have hgt : fcmpLeaf .gt .d (diffLo &&& 0x7FFFFFFFFFFFFFFF#64)
          (diffHi &&& 0x7FFFFFFFFFFFFFFF#64) = true :=
        (fcmpLeaf_eq_rat_gt ha1F ha2F).mpr (by grind)
      rw [hngt] at hgt; cases hgt
  rw [f64ValRat_fabs, f64ValRat_fabs] at hle
  rw [f64ValRat_fabs, rat_abs_eq e, rat_abs_eq (f64ValRat diffLo),
    rat_abs_eq (f64ValRat diffHi)] at *
  split <;> split at hle <;> split at hle <;> grind

private theorem bv64_mul_add_toNat {a b c : BitVec 64}
    (hbound : a.toNat * b.toNat + c.toNat < 2 ^ 64) :
    (a * b + c).toNat = a.toNat * b.toNat + c.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul,
    Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hbound]

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]

private theorem bv64_add_toNat_lt {a b : BitVec 64} (hlt : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem bv64_idx_lt_total {r c b n : Nat} (hr : r ≤ b) (hc : c < n) :
    r * n + c < (b + 1) * n := by
  have hm : r * n ≤ b * n := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.one_mul]; omega

private theorem wp_load_f64_array64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i], heq ▸ loadVal_array64 hi hm, hk⟩

private theorem bv64_addr_of_idx {base idx : BitVec 64} {k : Nat} (hk : idx.toNat = k) :
    base + idx * 8 = base + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]

/-! ## 2. Structural Sub-AST Decomposition (`c0_subexpr!`) -/

private c0_subexpr! checkCholLoop1Sub from bwen_sc_check_chol_banded_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! checkCholLoop2Sub from checkCholLoop1Sub at
  [body 0, to_jnz 1, jnzF]

private c0_subexpr! checkCholLoopJSub from checkCholLoop2Sub at
  [body 0, to_jnz 1, jnzF]

private c0_subexpr! checkCholPostLoopSub from checkCholLoopJSub at
  [body 0, to_jnz 1, jnzF]

private c0_subexpr! checkCholLoopDSub from checkCholLoopJSub at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! checkCholLoopKSub from checkCholLoopDSub at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! checkCholPostKSub from checkCholLoopKSub at
  [body 0, to_jnz 1, jnzF]

/-! ## 3. Bottom-Up WP Helpers (`PostLoop`, `PostK`, `LoopK`, `LoopD`, `LoopJ`, `Loop2`) -/

private theorem check_chol_post_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {lPtr mPtr errPtr tol err0 frobSqHi : BitVec 64} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFinAll : ∀ k : Fin ((b + 1) * n),
      f64IsFinite (lws.getD k.val 0#64) = true ∧ f64IsFinite (mws.getD k.val 0#64) = true)
    (hfrobBd : frobSq (cholErr n b lws mws) ≤ f64ValRat frobSqHi)
    (hQ : ∀ (ok : Bool) (err' : BitVec 64) (m' : Mem 64),
      (cell64 errPtr err' ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) m' →
      (ok = true →
        f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
        f64IsFinite err' = true ∧ 0 ≤ f64ValRat err' ∧
        (∀ k : Fin ((b + 1) * n),
          f64IsFinite (lws.getD k.val 0#64) = true ∧
          f64IsFinite (mws.getD k.val 0#64) = true) ∧
        frobSq (cholErr n b lws mws) ≤ ratSq (f64ValRat err') ∧
        (0 < f64ValRat tol → f64ValRat err' ≤ f64ValRat tol)) →
      Q (ok, ()) m') :
    wp Γ Q X (checkCholPostLoopSub tol errPtr frobSqHi) mem := by
  unfold checkCholPostLoopSub
  have hFalse : Q (false, ()) mem := hQ false err0 mem hm (fun h => nomatch h)
  sym =>
    fcall hSqrtHi; rename_i frobHi hfrobHi
    fsteps_nogrp
    · ftactic =>
        f64_fin hfrobHiF : frobHi
        obtain ⟨_, _, hfrobHiNN, hsqLe⟩ := hfrobHi hfrobHiF
        refine wp_join_same (ts := [])
          (fun _ => 0 < f64ValRat tol → f64ValRat frobHi ≤ f64ValRat tol)
          (fun _ _ hTolCond => ?_) (fun Jt hJt => ?_)
        · sym =>
            fsteps_nogrp
            tactic =>
              refine hQ true frobHi _ ?_ fun _ =>
                ⟨htolF, htolNN, hfrobHiF, hfrobHiNN, hFinAll,
                  Rat.le_trans hfrobBd hsqLe, hTolCond⟩
              framecalc
        · sym =>
            fsteps_nogrp
            · tactic =>
                exact fun _ => (fcmpLeaf_eq_rat_le hfrobHiF htolF).mp (by assumption)
            · tactic => exact hFalse
            · tactic =>
                intro hpos
                have hgt := (fcmpLeaf_gt_zero_iff htolF).mpr hpos
                have hnot : fcmpLeaf .gt .d tol 0#64 = false := by assumption
                rw [hnot] at hgt; cases hgt
    · tactic => exact hFalse

private theorem check_chol_post_k_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lPtr mPtr errPtr err0 nBV jBV frobSqHi dBV sLo sHi : BitVec 64}
    {Jd : Tup Cont [[f64, i64]]} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {accPrev : Rat}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (hnEq : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hmL : mws.length = (b + 1) * n)
    (hdLeB : dBV.toNat ≤ b) (hjd : jBV.toNat + dBV.toNat < n)
    (hfrobF : f64IsFinite frobSqHi = true)
    (haccLe : accPrev ≤ f64ValRat frobSqHi)
    (hsLoBd : f64IsFinite sLo = true →
      f64ValRat sLo ≤ cholGramSum n b lws (jBV.toNat + dBV.toNat) jBV.toNat
        (if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0)
        (jBV.toNat + 1 - if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0))
    (hsHiBd : f64IsFinite sHi = true →
      cholGramSum n b lws (jBV.toNat + dBV.toNat) jBV.toNat
        (if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0)
        (jBV.toNat + 1 - if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0) ≤
      f64ValRat sHi)
    (hFalse : Q (false, ()) mem)
    (hJd : ∀ (frobSqHi' d' : BitVec 64),
      d'.toNat = dBV.toNat + 1 →
      f64IsFinite frobSqHi' = true →
      accPrev + (if dBV.toNat = 0 then 1 else 2) *
        ratSq (cholErr n b lws mws ⟨jBV.toNat + dBV.toNat, hjd⟩ ⟨jBV.toNat, by omega⟩) ≤
        f64ValRat frobSqHi' →
      Jd.fst (frobSqHi', d', ()) mem) :
    wp Γ Q X (checkCholPostKSub mPtr nBV jBV Jd frobSqHi dBV sLo sHi) mem := by
  unfold checkCholPostKSub
  have hmaxD : bwenMaxDim = 1048576 := rfl
  have hmaxB : spcMaxBw = 64 := rfl
  have hIdxLt : dBV.toNat * n + jBV.toNat < (b + 1) * n :=
    bv64_idx_lt_total hdLeB (by omega)
  have hMidx : (dBV * nBV + jBV).toNat = dBV.toNat * n + jBV.toNat := by
    have h1 := bv64_mul_add_toNat (a := dBV) (b := nBV) (c := jBV) (by
      have hm1 : dBV.toNat * nBV.toNat ≤ 64 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
      omega)
    rwa [hnEq] at h1
  let e : Rat := cholErr n b lws mws ⟨jBV.toNat + dBV.toNat, hjd⟩ ⟨jBV.toNat, by omega⟩
  have heEq : e =
      cholGramSum n b lws (jBV.toNat + dBV.toNat) jBV.toNat
        (if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0)
        (jBV.toNat + 1 - if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0) -
      f64ValRat (mws[dBV.toNat * n + jBV.toNat]'(by omega)) := by
    have h1 := cholErr_lower_eq lws mws hdLeB hjd
    dsimp only at h1
    rw [← getElem_eq_getD mws 0#64 (by omega) rfl] at h1
    exact h1
  sym =>
    fsteps_nogrp
    fcall hSubLo; rename_i diffLo hdiffLo
    fcall hSubHi; rename_i diffHi hdiffHi
    fsteps_nogrp
    · ftactic =>
        f64_fin hdiffLoF : diffLo
        f64_fin hdiffHiF : diffHi
        obtain ⟨hsLoF, _, hsubLoBd⟩ := hdiffLo hdiffLoF
        obtain ⟨hsHiF, _, hsubHiBd⟩ := hdiffHi hdiffHiF
        have hloLe : f64ValRat diffLo ≤ e := by
          have h1 := hsLoBd hsLoF; rw [heEq]; grind
        have hhiGe : e ≤ f64ValRat diffHi := by
          have h1 := hsHiBd hsHiF; rw [heEq]; grind
        refine wp_join_same (ts := [f64])
          (fun (ah, ()) => f64IsFinite ah = true ∧ e.abs ≤ f64ValRat ah)
          (fun _ (ah, ()) ⟨hahF, heAbsLe⟩ => ?_) (fun Jah hJah => ?_)
        · sym =>
            fcall hMulHi; rename_i sq0 hsq0
            ftactic =>
              refine wp_join_same (ts := [f64])
                (fun (sq, ()) => f64IsFinite sq = true →
                  (if dBV.toNat = 0 then 1 else 2) * ratSq e ≤ f64ValRat sq)
                (fun _ (sq, ()) hsqBd => ?_) (fun Jsq hJsq => ?_)
              · sym =>
                  fcall hAddHi; rename_i frobNew hfrobNew
                  fsteps_nogrp
                  tactic =>
                    f64_fin hfrobNewF : frobNew
                    obtain ⟨_, hsqF, haddBd⟩ := hfrobNew hfrobNewF
                    have hd1 : (dBV + 1#64).toNat = dBV.toNat + 1 :=
                      bv64_add_toNat_lt (by simp only [BitVec.toNat_ofNat]; omega)
                    refine hJd frobNew (dBV + 1#64) hd1 hfrobNewF ?_
                    have hsqLe := hsqBd hsqF
                    grind
              · sym =>
                  fsteps_nogrp
                  · fcall hMulHi; rename_i sq2 hsq2
                    fsteps_nogrp
                    tactic =>
                      intro hsq2F
                      have hdPos : dBV.toNat ≠ 0 := by
                        have hgt : 0 < dBV.toNat := by assumption
                        omega
                      rw [ite_eq_right hdPos]
                      obtain ⟨_, hsq0F, hmul2⟩ := hsq2 hsq2F
                      obtain ⟨_, _, hmulSq⟩ := hsq0 hsq0F
                      rw [show f64ValRat (4611686018427387904 : BitVec 64) = 2 from
                        f64ValRat_two] at hmul2
                      have hsqE : ratSq e ≤ f64ValRat ah * f64ValRat ah :=
                        ratSq_le_of_abs_le heAbsLe
                      grind
                  · tactic =>
                      intro hsq0F
                      have hd0 : dBV.toNat = 0 := by
                        have hnot : ¬(0 : BitVec 64).toNat < dBV.toNat := by assumption
                        have h0 : (0 : BitVec 64).toNat = 0 := rfl
                        omega
                      rw [ite_eq_left hd0]
                      obtain ⟨_, _, hmulSq⟩ := hsq0 hsq0F
                      have hsqE : ratSq e ≤ f64ValRat ah * f64ValRat ah :=
                        ratSq_le_of_abs_le heAbsLe
                      grind
        · sym =>
            fsteps_nogrp
            · tactic =>
                exact ⟨by rw [f64IsFinite_fabs]; exact hdiffLoF,
                  abs_le_of_interval_gt hdiffLoF hdiffHiF hloLe hhiGe (by assumption)⟩
            · tactic =>
                exact ⟨by rw [f64IsFinite_fabs]; exact hdiffHiF,
                  abs_le_of_interval_not_gt hdiffLoF hdiffHiF hloLe hhiGe (by assumption)⟩

private theorem check_chol_loop_k_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lPtr mPtr errPtr err0 nBV jBV frobSqHi dBV rowIBV k0BV : BitVec 64}
    {Jd : Tup Cont [[f64, i64]]} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {accPrev : Rat}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (hnEq : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hlL : lws.length = (b + 1) * n) (hmL : mws.length = (b + 1) * n)
    (hdLeB : dBV.toNat ≤ b) (hjd : jBV.toNat + dBV.toNat < n)
    (hrowI : rowIBV.toNat = jBV.toNat + dBV.toNat)
    (hk0Eq : k0BV.toNat = if b < jBV.toNat + dBV.toNat then jBV.toNat + dBV.toNat - b else 0)
    (hfrobF : f64IsFinite frobSqHi = true)
    (haccLe : accPrev ≤ f64ValRat frobSqHi)
    (hFalse : Q (false, ()) mem)
    (hJd : ∀ (frobSqHi' d' : BitVec 64),
      d'.toNat = dBV.toNat + 1 →
      f64IsFinite frobSqHi' = true →
      accPrev + (if dBV.toNat = 0 then 1 else 2) *
        ratSq (cholErr n b lws mws ⟨jBV.toNat + dBV.toNat, hjd⟩ ⟨jBV.toNat, by omega⟩) ≤
        f64ValRat frobSqHi' →
      Jd.fst (frobSqHi', d', ()) mem) :
    wp Γ Q X (checkCholLoopKSub lPtr mPtr nBV jBV Jd frobSqHi dBV rowIBV k0BV) mem := by
  unfold checkCholLoopKSub
  have hmaxD : bwenMaxDim = 1048576 := rfl
  have hmaxB : spcMaxBw = 64 := rfl
  have hk0LeJ : k0BV.toNat ≤ jBV.toNat := by rw [hk0Eq]; split <;> omega
  refine wp_loop_inv_same (ts := [f64, f64, i64])
    (fun (sLo, sHi, k, ()) =>
      k0BV.toNat ≤ k.toNat ∧ k.toNat ≤ jBV.toNat + 1 ∧
      (f64IsFinite sLo = true →
        f64ValRat sLo ≤ cholGramSum n b lws (jBV.toNat + dBV.toNat) jBV.toNat
          k0BV.toNat (k.toNat - k0BV.toNat)) ∧
      (f64IsFinite sHi = true →
        cholGramSum n b lws (jBV.toNat + dBV.toNat) jBV.toNat
          k0BV.toNat (k.toNat - k0BV.toNat) ≤ f64ValRat sHi))
    (fun (_, _, k, ()) => jBV.toNat + 1 - k.toNat)
    (fun Jk hJk => by
      sym =>
        fsteps
        tactic =>
          refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩
          · intro _; rw [Nat.sub_self]; unfold cholGramSum; rw [f64ValRat_zero']; exact Rat.le_refl
          · intro _; rw [Nat.sub_self]; unfold cholGramSum; rw [f64ValRat_zero']; exact Rat.le_refl)
    (fun Jk (sLo, sHi, k, ()) ⟨hkGe, hkLe, hsLoI, hsHiI⟩ ihk => ?_)
  sym =>
    fstep; fstep
    · ftactic =>
        have hkLeJ : k.toNat ≤ jBV.toNat := by assumption
        have hriSubLe : rowIBV.toNat - k.toNat ≤ b := by rw [hrowI]; split at hk0Eq <;> omega
        have hjkSubLe : jBV.toNat - k.toNat ≤ b := by omega
        have hriSub : (rowIBV - k).toNat = rowIBV.toNat - k.toNat :=
          bv64_sub_toNat_of_le (by omega)
        have hjkSub : (jBV - k).toNat = jBV.toNat - k.toNat :=
          bv64_sub_toNat_of_le (by omega)
        have hIdx1Lt : (rowIBV.toNat - k.toNat) * n + k.toNat < (b + 1) * n :=
          bv64_idx_lt_total hriSubLe (by omega)
        have hIdx2Lt : (jBV.toNat - k.toNat) * n + k.toNat < (b + 1) * n :=
          bv64_idx_lt_total hjkSubLe (by omega)
        have hIdx1 : ((rowIBV - k) * nBV + k).toNat =
            (rowIBV.toNat - k.toNat) * n + k.toNat := by
          have h := bv64_mul_add_toNat (a := rowIBV - k) (b := nBV) (c := k) (by
            have hm1 : (rowIBV - k).toNat * nBV.toNat ≤ 64 * 1048576 :=
              Nat.mul_le_mul (by omega) (by omega)
            omega)
          rwa [hriSub, hnEq] at h
        have hIdx2 : ((jBV - k) * nBV + k).toNat =
            (jBV.toNat - k.toNat) * n + k.toNat := by
          have h := bv64_mul_add_toNat (a := jBV - k) (b := nBV) (c := k) (by
            have hm1 : (jBV - k).toNat * nBV.toNat ≤ 64 * 1048576 :=
              Nat.mul_le_mul (by omega) (by omega)
            omega)
          rwa [hjkSub, hnEq] at h
        have hmLArr : (array64 lPtr lws ⋆ (cell64 errPtr err0 ⋆ array64 mPtr mws ⋆ R)) mem :=
          sep_cast hm (by sep_perm)
        have hAddr1 : lPtr + ((rowIBV - k) * nBV + k) * 8 =
            lPtr + BitVec.ofNat 64 (8 * ((rowIBV.toNat - k.toNat) * n + k.toNat)) :=
          bv64_addr_of_idx hIdx1
        have hAddr2 : lPtr + ((jBV - k) * nBV + k) * 8 =
            lPtr + BitVec.ofNat 64 (8 * ((jBV.toNat - k.toNat) * n + k.toNat)) :=
          bv64_addr_of_idx hIdx2
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_load_f64_array64 (i := (rowIBV.toNat - k.toNat) * n + k.toNat)
              hAddr1 (by omega) hmLArr ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_load_f64_array64 (i := (jBV.toNat - k.toNat) * n + k.toNat)
                  hAddr2 (by omega) hmLArr ?_
                sym =>
                  fcall hMulLo; rename_i pLo hpLo
                  fcall hAddLo; rename_i sLo' hsLo'
                  fcall hMulHi; rename_i pHi hpHi
                  fcall hAddHi; rename_i sHi' hsHi'
                  fsteps_nogrp
                  · tactic =>
                      have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                        bv64_add_toNat_lt (by change k.toNat + 1 < 2 ^ 64; omega)
                      rw [hk1]; omega
                  · tactic =>
                      have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                        bv64_add_toNat_lt (by change k.toNat + 1 < 2 ^ 64; omega)
                      have hSubStep :
                          (k + (1 : BitVec 64)).toNat - k0BV.toNat =
                            (k.toNat - k0BV.toNat) + 1 := by
                        rw [hk1]; omega
                      have hKeq : k0BV.toNat + (k.toNat - k0BV.toNat) = k.toNat := by omega
                      have hStep := cholGramSum_step (n := n) (b := b) lws
                        (rowI := jBV.toNat + dBV.toNat) (j := jBV.toNat)
                        (k0 := k0BV.toNat) (t := k.toNat - k0BV.toNat)
                        (by omega) (by omega) (by omega)
                      rw [hKeq] at hStep
                      have hl1 := getElem_eq_getD lws 0#64
                        (i := (rowIBV.toNat - k.toNat) * n + k.toNat)
                        (j := (jBV.toNat + dBV.toNat - k.toNat) * n + k.toNat)
                        (by omega) (by rw [hrowI])
                      have hl2 := getElem_eq_getD lws 0#64
                        (i := (jBV.toNat - k.toNat) * n + k.toNat)
                        (j := (jBV.toNat - k.toNat) * n + k.toNat)
                        (by omega) rfl
                      refine ⟨by rw [hk1]; omega, by rw [hk1]; omega,
                        fun hLoF => ?_, fun hHiF => ?_⟩
                      · rw [hSubStep, hStep]
                        obtain ⟨hsLoF, hpLoF, haddLo⟩ := hsLo' hLoF
                        obtain ⟨_, _, hmulLo⟩ := hpLo hpLoF
                        have hprev := hsLoI hsLoF
                        rw [hl1, hl2] at hmulLo
                        grind
                      · rw [hSubStep, hStep]
                        obtain ⟨hsHiF, hpHiF, haddHi⟩ := hsHi' hHiF
                        obtain ⟨_, _, hmulHi⟩ := hpHi hpHiF
                        have hprev := hsHiI hsHiF
                        rw [hl1, hl2] at hmulHi
                        grind
    · ftactic =>
        have hkEq : k.toNat = jBV.toNat + 1 := by
          have hnot : ¬(k.toNat ≤ jBV.toNat) := by assumption
          omega
        exact check_chol_post_k_wp hAddHi hSubLo hSubHi hMulHi hm hnEq hnM hbM hmL
          hdLeB hjd hfrobF haccLe
          (by simpa only [hkEq, hk0Eq] using hsLoI)
          (by simpa only [hkEq, hk0Eq] using hsHiI)
          hFalse hJd

private theorem check_chol_loop_d_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {lPtr mPtr errPtr err0 nBV bBV frobInit jBV dMaxBV : BitVec 64}
    {Jj : Tup Cont [[f64, i64]]} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (hnEq : nBV.toNat = n) (hbEq : bBV.toNat = b) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hlL : lws.length = (b + 1) * n) (hmL : mws.length = (b + 1) * n)
    (hjLt : jBV.toNat < n) (hdMaxEq : dMaxBV.toNat = min b (n - 1 - jBV.toNat))
    (hfrobInitF : f64IsFinite frobInit = true)
    (hfrobInitLe : cholOuterSum n b lws mws jBV.toNat ≤ f64ValRat frobInit)
    (hFalse : Q (false, ()) mem)
    (hJj : ∀ (frob' j' : BitVec 64),
      j'.toNat = jBV.toNat + 1 →
      f64IsFinite frob' = true →
      cholOuterSum n b lws mws (jBV.toNat + 1) ≤ f64ValRat frob' →
      Jj.fst (frob', j', ()) mem) :
    wp Γ Q X (checkCholLoopDSub lPtr mPtr nBV bBV Jj frobInit jBV dMaxBV) mem := by
  unfold checkCholLoopDSub
  have hmaxD : bwenMaxDim = 1048576 := rfl
  have hmaxB : spcMaxBw = 64 := rfl
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (frobSqHi, d, ()) =>
      d.toNat ≤ dMaxBV.toNat + 1 ∧
      f64IsFinite frobSqHi = true ∧
      cholOuterSum n b lws mws jBV.toNat + cholRowSum n b lws mws jBV.toNat d.toNat ≤
        f64ValRat frobSqHi)
    (fun (_, d, ()) => dMaxBV.toNat + 1 - d.toNat)
    (fun Jd hJd => by
      sym =>
        fsteps
        tactic =>
          refine ⟨Nat.zero_le _, hfrobInitF, ?_⟩
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [h0]; unfold cholRowSum; simp only [List.range_zero, List.foldl_nil]; grind)
    (fun Jd (frobSqHi, d, ()) ⟨hdLe, hfrobF, hfrobBd⟩ ihd => ?_)
  sym =>
    fstep; fstep
    · fstep
      ftactic =>
        have hdLeMax : d.toNat ≤ dMaxBV.toNat := by assumption
        have hdLeB : d.toNat ≤ b := by omega
        have hjd : jBV.toNat + d.toNat < n := by omega
        have hrowI : (jBV + d).toNat = jBV.toNat + d.toNat := bv64_add_toNat_lt (by omega)
        refine wp_join_same (ts := [i64])
          (fun (k0, ()) =>
            k0.toNat = if b < jBV.toNat + d.toNat then jBV.toNat + d.toNat - b else 0)
          (fun _ (k0, ()) hk0Eq => ?_) (fun Jk0 hJk0 => ?_)
        · exact check_chol_loop_k_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
            hm hnEq hnM hbM hlL hmL hdLeB hjd hrowI hk0Eq hfrobF hfrobBd hFalse
            (fun frob' d' hd' hf' hbd' => by
              change d'.toNat = d.toNat + 1 at hd'
              refine ihd (frob', d', ()) (by dsimp only; rw [hd']; omega)
                ⟨by rw [hd']; omega, hf', by rw [hd', cholRowSum_step lws mws hjd]; grind⟩)
        · sym =>
            fsteps_nogrp
            · tactic =>
                have hgt : b < jBV.toNat + d.toNat := by
                  have h1 : bBV.toNat < jBV.toNat + d.toNat := by assumption
                  omega
                rw [bv64_sub_toNat_of_le (by omega), hrowI, hbEq, ite_eq_left hgt]
            · tactic =>
                have hle : ¬(b < jBV.toNat + d.toNat) := by
                  have h1 : jBV.toNat + d.toNat ≤ bBV.toNat := by assumption
                  omega
                rw [ite_eq_right hle]; rfl
    · fsteps_nogrp
      tactic =>
        have hdEq : d.toNat = dMaxBV.toNat + 1 := by
          have hnot : ¬(d.toNat ≤ dMaxBV.toNat) := by assumption
          omega
        have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
          bv64_add_toNat_lt (by simp only [BitVec.toNat_ofNat]; omega)
        refine hJj frobSqHi (jBV + 1#64) hj1 hfrobF ?_
        rw [cholOuterSum_step, ← hdMaxEq, ← hdEq]
        exact hfrobBd

private theorem check_chol_loop_j_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {lPtr mPtr tol errPtr err0 nBV bBV : BitVec 64} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (hnEq : nBV.toNat = n) (hbEq : bBV.toNat = b)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hlL : lws.length = (b + 1) * n) (hmL : mws.length = (b + 1) * n)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFinAll : ∀ k : Fin ((b + 1) * n),
      f64IsFinite (lws.getD k.val 0#64) = true ∧ f64IsFinite (mws.getD k.val 0#64) = true)
    (hQ : ∀ (ok : Bool) (err' : BitVec 64) (m' : Mem 64),
      (cell64 errPtr err' ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) m' →
      (ok = true →
        f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
        f64IsFinite err' = true ∧ 0 ≤ f64ValRat err' ∧
        (∀ k : Fin ((b + 1) * n),
          f64IsFinite (lws.getD k.val 0#64) = true ∧
          f64IsFinite (mws.getD k.val 0#64) = true) ∧
        frobSq (cholErr n b lws mws) ≤ ratSq (f64ValRat err') ∧
        (0 < f64ValRat tol → f64ValRat err' ≤ f64ValRat tol)) →
      Q (ok, ()) m') :
    wp Γ Q X (checkCholLoopJSub lPtr mPtr tol errPtr nBV bBV) mem := by
  unfold checkCholLoopJSub
  have hFalse : Q (false, ()) mem := hQ false err0 mem hm (fun h => nomatch h)
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (frobSqHi, j, ()) =>
      j.toNat ≤ n ∧ f64IsFinite frobSqHi = true ∧
      cholOuterSum n b lws mws j.toNat ≤ f64ValRat frobSqHi)
    (fun (_, j, ()) => n - j.toNat)
    (fun Jj hJj => by
      sym =>
        fsteps
        tactic =>
          refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_⟩
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [h0]; unfold cholOuterSum; rw [f64ValRat_zero']; exact Rat.le_refl)
    (fun Jj (frobSqHi, j, ()) ⟨hjLe, hfrobF, hfrobBd⟩ ihj => ?_)
  sym =>
    fstep; fstep
    · fstep; fstep
      ftactic =>
        have hjLt : j.toNat < n := by
          have h : j.toNat < nBV.toNat := by assumption
          omega
        have hn1Sub : (nBV - (1 : BitVec 64)).toNat = n - 1 := by
          rw [bv64_sub_toNat_of_le (by change 1 ≤ nBV.toNat; omega), hnEq]; rfl
        have hremSub : (nBV - (1 : BitVec 64) - j).toNat = n - 1 - j.toNat := by
          rw [bv64_sub_toNat_of_le (by omega), hn1Sub]
        refine wp_join_same (ts := [i64])
          (fun (dMax, ()) => dMax.toNat = min b (n - 1 - j.toNat))
          (fun _ (dMax, ()) hdMaxEq => ?_) (fun Jdm hJdm => ?_)
        · exact check_chol_loop_d_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
            hm hnEq hbEq hnM hbM hlL hmL hjLt hdMaxEq hfrobF hfrobBd hFalse
            (fun frob' j' hj' hf' hbd' => by
              change j'.toNat = j.toNat + 1 at hj'
              refine ihj (frob', j', ()) (by dsimp only; rw [hj']; omega)
                ⟨by rw [hj']; omega, hf', by rw [hj']; exact hbd'⟩)
        · sym =>
            fsteps_nogrp
            · tactic =>
                have hlt : b < n - 1 - j.toNat := by
                  have h : bBV.toNat < nBV.toNat - (j.toNat + 1) := by assumption
                  omega
                rw [hbEq]; omega
            · tactic =>
                have hge : n - 1 - j.toNat ≤ b := by
                  have h : nBV.toNat - (j.toNat + 1) ≤ bBV.toNat := by assumption
                  omega
                rw [hremSub]; omega
    · ftactic =>
        have hjEq : j.toNat = n := by
          have hnot : ¬(j.toNat < nBV.toNat) := by assumption
          omega
        rw [hjEq, ← frobSq_cholErr_eq_outerSum] at hfrobBd
        exact check_chol_post_loop_wp hSqrtHi hm htolF htolNN hFinAll hfrobBd hQ

private theorem check_chol_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {lPtr mPtr tol errPtr err0 nBV bBV : BitVec 64} {n b : Nat}
    {lws mws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 errPtr err0 ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) mem)
    (hnEq : nBV.toNat = n) (hbEq : bBV.toNat = b)
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw)
    (hlL : lws.length = (b + 1) * n) (hmL : mws.length = (b + 1) * n)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFinAll : ∀ k : Fin ((b + 1) * n),
      f64IsFinite (lws.getD k.val 0#64) = true ∧ f64IsFinite (mws.getD k.val 0#64) = true)
    (hQ : ∀ (ok : Bool) (err' : BitVec 64) (m' : Mem 64),
      (cell64 errPtr err' ⋆ array64 lPtr lws ⋆ array64 mPtr mws ⋆ R) m' →
      (ok = true →
        f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
        f64IsFinite err' = true ∧ 0 ≤ f64ValRat err' ∧
        (∀ k : Fin ((b + 1) * n),
          f64IsFinite (lws.getD k.val 0#64) = true ∧
          f64IsFinite (mws.getD k.val 0#64) = true) ∧
        (∀ j : Fin n, 0 ≤ (decodeLowerBand n b lws).band 0 j.val) ∧
        frobSq (cholErr n b lws mws) ≤ ratSq (f64ValRat err') ∧
        (0 < f64ValRat tol → f64ValRat err' ≤ f64ValRat tol)) →
      Q (ok, ()) m') :
    wp Γ Q X (checkCholLoop2Sub lPtr mPtr tol errPtr nBV bBV) mem := by
  unfold checkCholLoop2Sub
  have hFalse : Q (false, ()) mem := hQ false err0 mem hm (fun h => nomatch h)
  have hmaxD : bwenMaxDim = 1048576 := rfl
  refine wp_loop_inv_same (ts := [i64])
    (fun (j0, ()) => j0.toNat ≤ n ∧
      ∀ j : Fin n, j.val < j0.toNat → 0 ≤ (decodeLowerBand n b lws).band 0 j.val)
    (fun (j0, ()) => n - j0.toNat)
    (fun J2 hJ2 => by
      sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
    (fun J2 (j0, ()) ⟨hj0Le, hDiagInv⟩ ih2 => ?_)
  sym =>
    fstep; fstep
    · ftactic =>
        have hj0Lt : j0.toNat < n := by
          have h : j0.toNat < nBV.toNat := by assumption
          omega
        have hj0LtL : j0.toNat < lws.length := by
          rw [hlL, Nat.add_mul, Nat.one_mul]; omega
        sym =>
          fsteps_nogrp
          · tactic =>
              have hj1 : (j0 + (1 : BitVec 64)).toNat = j0.toNat + 1 :=
                bv64_add_toNat_lt (by change j0.toNat + 1 < 2 ^ 64; omega)
              rw [hj1]; omega
          · tactic =>
              have hj1 : (j0 + (1 : BitVec 64)).toNat = j0.toNat + 1 :=
                bv64_add_toNat_lt (by change j0.toNat + 1 < 2 ^ 64; omega)
              have hj0Fin : f64IsFinite lws[j0.toNat] = true := by
                have hfk := (hFinAll ⟨j0.toNat, by rw [← hlL]; exact hj0LtL⟩).1
                rwa [← getElem_eq_getD lws 0#64 (i := j0.toNat) (j := j0.toNat) hj0LtL rfl] at hfk
              have hj0NN : 0 ≤ f64ValRat lws[j0.toNat] :=
                (fcmpLeaf_ge_zero_iff hj0Fin).mp (by assumption)
              refine ⟨by rw [hj1]; omega, fun j hj => ?_⟩
              rw [hj1] at hj
              by_cases hje : j.val = j0.toNat
              · unfold decodeLowerBand; dsimp only
                rw [ite_eq_left ⟨Nat.zero_le b, j.isLt⟩, Nat.zero_mul, Nat.zero_add,
                  ← getElem_eq_getD lws 0#64 hj0LtL hje.symm]
                exact hj0NN
              · exact hDiagInv j (by omega)
          · tactic => exact hFalse
    · ftactic =>
        have hj0Eq : j0.toNat = n := by
          have hnot : ¬(j0.toNat < nBV.toNat) := by assumption
          omega
        have hDiagAll : ∀ j : Fin n, 0 ≤ (decodeLowerBand n b lws).band 0 j.val :=
          fun j => hDiagInv j (by omega)
        exact check_chol_loop_j_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi
          hm hnEq hbEq hn1 hnM hbM hlL hmL htolF htolNN hFinAll
          (fun ok err' m' hm' hok =>
            hQ ok err' m' hm' (fun h =>
              let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok h
              ⟨h1, h2, h3, h4, h5, hDiagAll, h6, h7⟩))

/-! ## 4. Main Exported WP Theorem (`bwen_sc_check_chol_banded_wp`) -/

/-- `bwen_sc_check_chol_banded` satisfies `bwenScCheckCholBandedSpec`, certifying
`‖L L^T - M‖_F^2 ≤ (*err_out)^2` (and `*err_out ≤ tol_chol` when `tol_chol > 0`) via outward-rounded
`iv64.h` interval arithmetic. -/
public theorem bwen_sc_check_chol_banded_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenScCheckCholBandedSpec xs m Q X →
      Func.wp Γ bwen_sc_check_chol_banded_body xs m Q X := by
  rintro ⟨lPtr, mPtr, nAndB, tol, errPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_check_chol_banded_body
  let nBV : BitVec 64 := nAndB &&& 0xFFFFFFFF#64
  let bBV : BitVec 64 := nAndB >>> 32#64
  let n : Nat := nBV.toNat
  let b : Nat := bBV.toNat
  have hmaxD : bwenMaxDim = 1048576 := rfl
  have hmaxB : spcMaxBw = 64 := rfl
  have hnMod : n = nAndB.toNat % 2 ^ 32 := by
    dsimp only [n, nBV]
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hbDiv : b = nAndB.toNat / 2 ^ 32 := by
    dsimp only [b, bBV]
    change (nAndB >>> (32 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_eq_div_pow nAndB.toNat 32
  by_cases hBadC : lPtr = 0#64 ∨ mPtr = 0#64 ∨ errPtr = 0#64 ∨ n = 0 ∨
      bwenMaxDim < n ∨ spcMaxBw < b ∨ n ≤ b
  · have hF : Q (false, ()) mem := hBad hBadC
    clear hBad hGood
    refine wp_step_and_i64 (wp_step_lshr_i64 ?_)
    refine wp_jnz_eq (fun _ => hF) fun hlNe =>
      wp_jnz_eq (fun _ => hF) fun hmNe =>
      wp_jnz_eq (fun _ => hF) fun heNe =>
      wp_jnz_eq (fun _ => hF) fun hnNe =>
      wp_jnz_ugt (fun _ => hF) fun hnLe =>
      wp_jnz_ugt (fun _ => hF) fun hbLe =>
      wp_jnz_uge (fun _ => hF) fun hbLt => ?_
    exfalso
    dsimp only [Arg.val] at hlNe hmNe heNe hnNe hnLe hbLe hbLt
    have hnNe0 : n ≠ 0 := fun h => hnNe (BitVec.eq_of_toNat_eq h)
    have h1M : (1048576 : BitVec 64).toNat = 1048576 := rfl
    have h64 : (64 : BitVec 64).toNat = 64 := rfl
    have hbShift : (nAndB >>> ((32 : BitVec 64).toNat % 64)).toNat = b := rfl
    rcases hBadC with h | h | h | h | h | h | h
    · exact hlNe h
    · exact hmNe h
    · exact heNe h
    · exact hnNe0 h
    · change n ≤ (1048576 : BitVec 64).toNat at hnLe; omega
    · rw [hbShift] at hbLe; omega
    · rw [hbShift] at hbLt; change b < n at hbLt; omega
  · have hlNe : lPtr ≠ 0#64 := fun h => hBadC (Or.inl h)
    have hmNe : mPtr ≠ 0#64 := fun h => hBadC (Or.inr (Or.inl h))
    have heNe : errPtr ≠ 0#64 := fun h => hBadC (Or.inr (Or.inr (Or.inl h)))
    have hn1 : 1 ≤ n := by
      have : n ≠ 0 := fun h => hBadC (Or.inr (Or.inr (Or.inr (Or.inl h))))
      omega
    have hnM : n ≤ bwenMaxDim := by
      have : ¬(bwenMaxDim < n) := fun h => hBadC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      omega
    have hbM : b ≤ spcMaxBw := by
      have : ¬(spcMaxBw < b) :=
        fun h => hBadC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      omega
    have hbLt : b < n := by
      have : ¬(n ≤ b) := fun h => hBadC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      omega
    obtain ⟨lws, mws, err0, R, hm, hlL, hmL, hQ⟩ :=
      hGood hlNe hmNe heNe hn1 hnM hbM hbLt
    clear hBad hGood hBadC
    change lws.length = (b + 1) * n at hlL
    change mws.length = (b + 1) * n at hmL
    have hFalse : Q (false, ()) mem := hQ false err0 mem hm (fun h => nomatch h)
    have hprod : (b + 1) * n ≤ 65 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
    sym =>
      fsteps_nogrp
      all_goals try tactic => exact hFalse
      ftactic =>
        f64_fin htolF : tol
        have htolNN : 0 ≤ f64ValRat tol :=
          (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
        refine wp_loop_inv_same (ts := [i64])
          (fun (idx, ()) => idx.toNat ≤ (b + 1) * n ∧
            ∀ k : Fin ((b + 1) * n), k.val < idx.toNat →
              f64IsFinite (lws.getD k.val 0#64) = true ∧
              f64IsFinite (mws.getD k.val 0#64) = true)
          (fun (idx, ()) => (b + 1) * n - idx.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
          (fun J1 (idx, ()) ⟨hidxLe, hidxInv⟩ ih1 => ?_)
        sym =>
          fstep; fstep
          · ftactic =>
              have hidxLt : idx.toNat < (b + 1) * n := by
                have h : idx.toNat < (nAndB.toNat / 2 ^ 32 + 1) * (nAndB.toNat % 2 ^ 32) :=
                  by assumption
                rw [← hbDiv, ← hnMod] at h; exact h
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hidx1 : (idx + (1 : BitVec 64)).toNat = idx.toNat + 1 :=
                      bv64_add_toNat_lt (by change idx.toNat + 1 < 2 ^ 64; omega)
                    rw [hidx1]; omega
                · tactic =>
                    have hidx1 : (idx + (1 : BitVec 64)).toNat = idx.toNat + 1 :=
                      bv64_add_toNat_lt (by change idx.toNat + 1 < 2 ^ 64; omega)
                    refine ⟨by rw [hidx1]; omega, fun k hk => ?_⟩
                    rw [hidx1] at hk
                    by_cases hke : k.val = idx.toNat
                    · have hlE := getElem_eq_getD lws 0#64
                        (i := idx.toNat) (j := k.val) (by omega) hke.symm
                      have hmE := getElem_eq_getD mws 0#64
                        (i := idx.toNat) (j := k.val) (by omega) hke.symm
                      refine ⟨?_, ?_⟩
                      · rw [← hlE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                      · rw [← hmE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    · exact hidxInv k (by omega)
                · tactic => exact hFalse
                · tactic => exact hFalse
          · ftactic =>
              have hidxEq : idx.toNat = (b + 1) * n := by
                have h : (nAndB.toNat / 2 ^ 32 + 1) * (nAndB.toNat % 2 ^ 32) ≤ idx.toNat :=
                  by assumption
                rw [← hbDiv, ← hnMod] at h; omega
              have hFinAll : ∀ k : Fin ((b + 1) * n),
                  f64IsFinite (lws.getD k.val 0#64) = true ∧
                  f64IsFinite (mws.getD k.val 0#64) = true :=
                fun k => hidxInv k (by omega)
              exact check_chol_loop2_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi
                hm rfl rfl hn1 hnM hbM hlL hmL htolF htolNN hFinAll hQ

#assert_std3 bwen_sc_check_chol_banded_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CheckChol
