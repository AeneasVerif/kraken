/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderFilter2`: Sigma-Cap, Spike-Mask & Banded-Cholesky WP Proofs

Proves pure memory-safety + termination WP theorems (`<= std3`, zero `sorry`) for the last `2`
filter/Cholesky Part-B functions of `bwen_spectral_cond.h`, re-exported by `BuilderFilter`:
1. `bwen_sc_cap_sigma_and_spikes_wp`
2. `bwen_sc_form_normal_and_chol_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Shared BitVec & Array Framing Helpers -/

private theorem bv64_toNat_0 : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_1 : ((1 : BitVec 64)).toNat = 1 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_toNat_3 : ((3 : BitVec 64)).toNat = 3 := rfl
private theorem bv64_toNat_7 : ((7 : BitVec 64)).toNat = 7 := rfl
private theorem bv64_toNat_32 : ((32 : BitVec 64)).toNat = 32 := rfl
private theorem bv64_toNat_64 : ((64 : BitVec 64)).toNat = 64 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl

private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  omega

private theorem bv64_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_small {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem mul_succ_le_of_lt {a b k : Nat} (h : a < b) : a * k + k ≤ b * k := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k h

private theorem bv64_and_lo32 (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ushr_nat (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and_255 (x : BitVec 64) :
    (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_mul8_eq (k : BitVec 64) {n : Nat} (hk : k.toNat = n) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl, Nat.mul_comm]

private theorem bv64_add_mul8_eq (base a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    base + a * (8 : BitVec 64) + b * (8 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (na + nb)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ha, hb, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl]
  rw [show na * 8 % 2 ^ 64 = (8 * na) % 2 ^ 64 by rw [Nat.mul_comm],
    show nb * 8 % 2 ^ 64 = (8 * nb) % 2 ^ 64 by rw [Nat.mul_comm],
    ← Nat.add_mod, ← Nat.mul_add]

private theorem array64_slice_split (base : BitVec 64) (xs : List (BitVec 64))
    (off len : Nat) (h : off + len ≤ xs.length) :
    array64 base xs =
      (array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  rw [array64_split_at base xs off (by omega),
    array64_split_add base (xs.drop off) off len (by simp only [List.length_drop]; omega),
    List.drop_drop, sep_assoc]

private theorem array64_slice_join (base : BitVec 64) {off len : Nat}
    (l0 l1 l2 : List (BitVec 64)) (h0 : l0.length = off) (h1 : l1.length = len) :
    (array64 base l0 ⋆
      array64 (base + BitVec.ofNat 64 (8 * off)) l1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) l2) =
      array64 base (l0 ++ l1 ++ l2) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, h0, h1, sep_assoc]

private theorem cell_rejoin {base cellPtr : BitVec 64} {idx : Nat}
    {xs pk : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx + 1 ≤ xs.length) (hpk : pk.length = 1)
    (hptr : base + BitVec.ofNat 64 (8 * idx) = cellPtr)
    (hm : (array64 base (xs.take idx) ⋆
      (array64 cellPtr pk ⋆
        (array64 (base + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R))) m) :
    ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧ (array64 base xs' ⋆ R) m := by
  have hpreL : (xs.take idx).length = idx := List.length_take_of_le (by omega)
  refine ⟨xs.take idx ++ pk ++ xs.drop (idx + 1), by
    simp only [List.length_append, hpreL, hpk, List.length_drop]; omega, ?_⟩
  rw [← array64_slice_join base (xs.take idx) pk (xs.drop (idx + 1)) hpreL hpk, hptr]
  exact sep_cast hm (by sep_perm)

private theorem array64_split2_n (p : BitVec 64) (xs : List (BitVec 64)) (n : Nat)
    (h : 2 * n ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * n)) ((xs.drop n).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * n))) (xs.drop (2 * n))) := by
  rw [array64_split_at p xs n (by omega),
    array64_split_add p (xs.drop n) n n (by simp only [List.length_drop]; omega),
    List.drop_drop, show n + n = 2 * n by omega, sep_assoc]

private theorem array64_join2_n (p : BitVec 64) {n : Nat} (a b c : List (BitVec 64))
    (ha : a.length = n) (hb : b.length = n) :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * n))) c) = array64 p (a ++ b ++ c) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, ha, hb, show n + n = 2 * n by omega, sep_assoc]

private theorem array64_split3_n (p : BitVec 64) (xs : List (BitVec 64)) (n : Nat)
    (h : 3 * n ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * n)) ((xs.drop n).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (2 * n))) ((xs.drop (2 * n)).take n) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (3 * n))) (xs.drop (3 * n))) := by
  rw [array64_split2_n p xs n (by omega),
    array64_split_add p (xs.drop (2 * n)) (2 * n) n (by simp only [List.length_drop]; omega),
    List.drop_drop, show 2 * n + n = 3 * n by omega]
  sep_perm

private theorem array64_join3_n (p : BitVec 64) {n : Nat} (a b c d : List (BitVec 64))
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * n)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (2 * n))) c ⋆
      array64 (p + BitVec.ofNat 64 (8 * (3 * n))) d) = array64 p (a ++ b ++ c ++ d) := by
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, ha, hb, hc, show n + n = 2 * n by omega,
    show 2 * n + n = 3 * n by omega, sep_assoc]

/-! ## 2. `bwen_sc_cap_sigma_and_spikes_wp` -/

private def CapState (outPtr maskPtr scrPtr d2Ptr sbPtr yPtr : BitVec 64) (n : Nat)
    (yws : List (BitVec 64)) (Rcap : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sigO maskO s0 s1 s2 : List (BitVec 64),
    sigO.length = n ∧ maskO.length = n ∧ s0.length = n ∧ s1.length = n ∧ s2.length = n ∧
    (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆ array64 d2Ptr s1 ⋆
      array64 sbPtr s2 ⋆ array64 yPtr yws ⋆ Rcap) m

private theorem wp_call_sort {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {a1 a2 : Arg Val i64} {ptr nBV : BitVec 64} {k : Tup Val [] → Expr Val Cont [.bool]}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : a1.val = ptr) (h2 : a2.val = nBV)
    (hnMax : nBV.toNat ≤ 1048576) (hL : xs.length = nBV.toNat)
    (hm : (array64 ptr xs ⋆ R) m)
    (hk : ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = nBV.toNat → (array64 ptr xs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call («as» := [i64, i64]) (bs := []) "bwen_sc_sort_f64" (a1, a2, ()) k) m := by
  refine call_step (S := bwenScSortF64Spec) hSort ⟨fun _ => hk xs m hL hm, fun _ _ => ?_⟩
  exact ⟨by unfold bwenMaxDim; rw [h2]; omega, xs, R, h1 ▸ hm, h2 ▸ hL,
    fun xs' m' hL' hm' => hk xs' m' (h2 ▸ hL') (h1 ▸ hm')⟩

private c0_subexpr! capSigInSub from bwen_sc_cap_sigma_and_spikes_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT]

private theorem cap_sig_in_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {sigPtr outPtr scrPtr nBV maskPtr effCap : BitVec 64} {J : Tup Cont [[i64]]}
    {sigWs sigO0 maskO0 s00 : List (BitVec 64)} {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hsigL : nBV.toNat ≤ sigWs.length)
    (hso0 : sigO0.length = nBV.toNat) (hmo0 : maskO0.length = nBV.toNat)
    (hs00 : s00.length = nBV.toNat)
    (hm0 : (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s00 ⋆
      array64 sigPtr sigWs ⋆ Rrest) m0)
    (hJ : ∀ (i : BitVec 64) (sigO maskO s0 : List (BitVec 64)) (m' : Mem 64),
      sigO.length = nBV.toNat → maskO.length = nBV.toNat → s0.length = nBV.toNat →
      (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆
        array64 sigPtr sigWs ⋆ Rrest) m' → J.1 (i, ()) m') :
    wp Γ Q X (capSigInSub sigPtr outPtr scrPtr nBV maskPtr effCap J) m0 := by
  unfold capSigInSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  sym =>
    floop_inv
      (inv := fun (i, ()) ml =>
        i.toNat ≤ nBV.toNat ∧ ∃ s0 : List (BitVec 64), s0.length = nBV.toNat ∧
          (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s0 ⋆
            array64 sigPtr sigWs ⋆ Rrest) ml)
      (μ := fun (i, ()) => nBV.toNat - i.toNat)
    · fjump
      tactic => exact ⟨by omega, s00, hs00, hm0⟩
    · ftactic =>
        rename_i ml ihi hiLe s0 hs0L hml
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiInc := bv64_add1_toNat i (by omega)
              sym =>
                fjoin_same
                · fsteps_nogrp
                  · tactic => rw [hiInc]; omega
                  · tactic =>
                      refine ⟨by rw [hiInc]; omega, _, ?_, sep_cast (by assumption) (by fperm)⟩
                      omega
                · fsteps_nogrp
          · ftactic =>
              refine wp_call_sort hSort rfl rfl hnMax hs0L (sep_cast hml (by fperm))
                fun s0' m1 hs0' hm1 => ?_
              have hm1' : (array64 outPtr sigO0 ⋆ array64 maskPtr maskO0 ⋆ array64 scrPtr s0' ⋆
                  array64 sigPtr sigWs ⋆ Rrest) m1 := sep_cast hm1 (by fperm)
              clear hm1
              sym =>
                fsteps_nogrp
                fjoin_same
                · fjoin_same
                  · fsteps_nogrp
                    floop_inv
                      (inv := fun (i, ()) m2 =>
                        i.toNat ≤ nBV.toNat ∧ ∃ sigO maskO : List (BitVec 64),
                          sigO.length = nBV.toNat ∧ maskO.length = nBV.toNat ∧
                          (array64 outPtr sigO ⋆ array64 maskPtr maskO ⋆ array64 scrPtr s0' ⋆
                            array64 sigPtr sigWs ⋆ Rrest) m2)
                      (μ := fun (i, ()) => nBV.toNat - i.toNat)
                    · fjump
                      tactic => exact ⟨by omega, sigO0, maskO0, hso0, hmo0, hm1'⟩
                    · ftactic =>
                        rename_i m2 ihi2 hiLe2 sigO maskO hsoL hmoL hm2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hiInc := bv64_add1_toNat i (by omega)
                              sym =>
                                fjoin_same
                                · fjoin_same
                                  · fsteps_nogrp
                                    · tactic => rw [hiInc]; omega
                                    · tactic =>
                                        refine ⟨by rw [hiInc]; omega, _, _, ?_, ?_,
                                          sep_cast (by assumption) (by fperm)⟩ <;> omega
                                  · fsteps_nogrp
                                · fsteps_nogrp
                          · tactic => exact hJ i sigO maskO s0' m2 hsoL hmoL hs0' hm2
                  · fsteps_nogrp
                · fsteps_nogrp

private def SpikeTailState (maskPtr scrPtr d2Ptr sbPtr : BitVec 64) (n : Nat)
    (Rtail : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ maskO s0 s1 s2 : List (BitVec 64),
    maskO.length = n ∧ s0.length = n ∧ s1.length = n ∧ s2.length = n ∧
    (array64 maskPtr maskO ⋆ array64 scrPtr s0 ⋆ array64 d2Ptr s1 ⋆ array64 sbPtr s2 ⋆ Rtail) m

private c0_subexpr! capSpikeSub from bwen_sc_cap_sigma_and_spikes_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! capSpikeTailSub from capSpikeSub at
  [to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   after_call "bwen_sc_sort_f64" 1]

private c0_subexpr! capSpikeEndSub from capSpikeTailSub at
  [body 0, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   after_call "bwen_sc_sort_f64" 1]

private theorem cap_spike_end_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {scrPtr nBV maskPtr d2Ptr sbPtr madM : BitVec 64}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hn7 : 7 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576)
    (hSt0 : SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m0)
    (hQ : ∀ m', SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeEndSub scrPtr nBV maskPtr d2Ptr sbPtr madM) m0 := by
  unfold capSpikeEndSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  rcases hSt0 with ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · floop_inv
          (inv := fun (i, _, ()) m4 => m4 = m0 ∧ i.toNat ≤ nBV.toNat)
          (μ := fun (i, _, ()) => nBV.toNat - i.toNat)
        · fjump
          tactic => exact ⟨rfl, by omega⟩
        · ftactic =>
            rename_i ih3 hiLe3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiInc := bv64_add1_toNat i (by omega)
                  sym =>
                    fjoin_same
                    · fsteps_nogrp
                      · tactic => rw [hiInc]; omega
                      · tactic => exact ⟨rfl, by rw [hiInc]; omega⟩
                    · fsteps_nogrp
              · fjoin (fun (_, ()) m5 =>
                  SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m5)
                · ftactic =>
                    rename_i m5 hSt5
                    sym =>
                      fsteps_nogrp
                      tactic => exact hSt5
                · fsteps_nogrp
                  fjoin_same
                  · fsteps_nogrp
                    · floop_inv
                        (inv := fun (i, ()) m5 =>
                          i.toNat ≤ nBV.toNat ∧
                          SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m5)
                        (μ := fun (i, ()) => nBV.toNat - i.toNat)
                      · fjump
                        tactic => exact ⟨by omega, maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
                      · ftactic =>
                          rename_i m5 ih5 hiLe5 hSt5
                          rcases hSt5 with ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hiInc := bv64_add1_toNat i (by omega)
                                sym =>
                                  fjoin0 (SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail)
                                  · ftactic =>
                                      rename_i m6 hS6
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hiInc]; omega
                                        · tactic => exact ⟨by rw [hiInc]; omega, hS6⟩
                                  · fsteps_nogrp
                                    · tactic =>
                                        refine ⟨_, s05, s15, s25, ?_, hs05, hs15, hs25,
                                          sep_cast (by assumption) (by fperm)⟩; omega
                                    · tactic =>
                                        exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                                    · tactic =>
                                        exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                            · tactic =>
                                exact ⟨maskO5, s05, s15, s25, hmo5, hs05, hs15, hs25, hm5⟩
                    · tactic => exact ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
                  · fsteps_nogrp
      · fsteps_nogrp
    · fsteps_nogrp

private theorem cap_spike_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {scrPtr nBV maskPtr d2Ptr sbPtr : BitVec 64}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hn7 : 7 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576)
    (hSt0 : SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m0)
    (hQ : ∀ m', SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeTailSub scrPtr nBV maskPtr d2Ptr sbPtr) m0 := by
  unfold capSpikeTailSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have hmid := bv64_ushr_nat nBV 1
  have hnAnd1 : (nBV &&& (1 : BitVec 64)).toNat = nBV.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  rcases hSt0 with ⟨maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · floop_inv
          (inv := fun (i, ()) m2 =>
            i.toNat ≤ nBV.toNat ∧ SpikeTailState maskPtr scrPtr d2Ptr sbPtr nBV.toNat Rtail m2)
          (μ := fun (i, ()) => nBV.toNat - i.toNat)
        · fjump
          tactic => exact ⟨by omega, maskO, s0, s1, s2, hmo, hs0, hs1, hs2, hm0⟩
        · ftactic =>
            rename_i m2 ihi2 hiLe2 hSt2
            rcases hSt2 with ⟨maskO2, s02, s12, s22, hmo2, hs02, hs12, hs22, hm2⟩
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiInc := bv64_add1_toNat i (by omega)
                  rw [hiInc]; omega
              · tactic =>
                  have hiInc := bv64_add1_toNat i (by omega)
                  refine ⟨by rw [hiInc]; omega, maskO2, s02, s12, _, hmo2, hs02, hs12, ?_,
                    sep_cast (by assumption) (by fperm)⟩; omega
              · ftactic =>
                  refine wp_call_sort hSort (ptr := sbPtr) (nBV := nBV) rfl rfl hnMax hs22
                    (sep_cast hm2 (by fperm)) fun s23 m3 hs23 hm3 => ?_
                  exact cap_spike_end_wp hn7 hnMax
                    ⟨maskO2, s02, s12, s23, hmo2, hs02, hs12, hs23, sep_cast hm3 (by fperm)⟩ hQ
      · fsteps_nogrp
    · fsteps_nogrp

private theorem cap_spike_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {yPtr scrPtr nBV outPtr maskPtr : BitVec 64} {doSp shByp : Bool}
    {yws : List (BitVec 64)} {Rcap : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hyLen : nBV.toNat ≤ yws.length)
    (hSt0 : CapState outPtr maskPtr scrPtr (scrPtr + nBV * 8) (scrPtr + 2 * nBV * 8)
      yPtr nBV.toNat yws Rcap m0)
    (hQ : ∀ m', CapState outPtr maskPtr scrPtr (scrPtr + nBV * 8) (scrPtr + 2 * nBV * 8)
      yPtr nBV.toNat yws Rcap m' → Q (true, ()) m') :
    wp Γ Q X (capSpikeSub yPtr scrPtr nBV doSp shByp maskPtr) m0 := by
  unfold capSpikeSub
  let d2Ptr := scrPtr + nBV * 8
  let sbPtr := scrPtr + 2 * nBV * 8
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have h7 := bv64_toNat_7
  sym =>
    fsteps_nogrp
    · tactic => exact hSt0
    · tactic => exact hSt0
    · ftactic =>
        have hn7 : 7 ≤ nBV.toNat := by omega
        sym =>
          fsteps_nogrp
          floop_inv
            (inv := fun (i, ()) ml =>
              i.toNat ≤ nBV.toNat ∧
              CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap ml)
            (μ := fun (i, ()) => nBV.toNat - i.toNat)
          · fjump
            tactic => exact ⟨by omega, hSt0⟩
          · ftactic =>
              rename_i ml ihi hiLe hSt
              rcases hSt with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < nBV.toNat := by assumption
                    have hiInc := bv64_add1_toNat i (by omega)
                    sym =>
                      fjoin_same (fun (im2 : BitVec 64) => im2.toNat < nBV.toNat)
                      · ftactic =>
                          rename_i im2 him2
                          sym =>
                            fjoin_same (fun (im1 : BitVec 64) => im1.toNat < nBV.toNat)
                            · ftactic =>
                                rename_i im1 him1
                                sym =>
                                  fjoin_same (fun (ip1 : BitVec 64) => ip1.toNat < nBV.toNat)
                                  · ftactic =>
                                      rename_i ip1 hip1
                                      sym =>
                                        fjoin_same (fun (ip2 : BitVec 64) => ip2.toNat < nBV.toNat)
                                        · ftactic =>
                                            rename_i ip2 hip2
                                            sym =>
                                              fsteps_nogrp
                                              fjoin_same
                                              · fjoin_same
                                                · fjoin_same
                                                  · fjoin_same
                                                    · fsteps_nogrp
                                                      · tactic => rw [hiInc]; omega
                                                      · tactic =>
                                                          refine ⟨by rw [hiInc]; omega, sigO,
                                                            maskO, _, _, _, hsoL, hmoL, ?_, ?_, ?_,
                                                            sep_cast (by assumption) (by fperm)⟩ <;>
                                                            omega
                                                    · fsteps_nogrp
                                                  · fsteps_nogrp
                                                · fsteps_nogrp
                                              · fsteps_nogrp
                                        · fsteps_nogrp
                                          · tactic =>
                                              rw [bv64_add_small (by rw [h2]; omega), h2]; omega
                                          · tactic =>
                                              rw [bv64_sub_small (by rw [h1]; omega), h1]; omega
                                  · fsteps_nogrp
                                    · tactic => rw [hiInc]; omega
                                    · tactic =>
                                        rw [bv64_sub_small (by rw [h1]; omega), h1]; omega
                            · fsteps_nogrp
                              · tactic =>
                                  rw [bv64_sub_small (by rw [h1]; omega), h1]; omega
                              · tactic => omega
                      · fsteps_nogrp
                        · tactic =>
                            rw [bv64_sub_small (by rw [h2]; omega), h2]; omega
                        · tactic => omega
                · ftactic =>
                    refine wp_call_sort hSort (ptr := sbPtr) (nBV := nBV) rfl rfl hnMax hs2L
                      (sep_cast hml (by fperm)) fun s2' m1 hs2L' hm1 => ?_
                    exact cap_spike_tail_wp hSort hn7 hnMax
                      (Rtail := array64 outPtr sigO ⋆ array64 yPtr yws ⋆ Rcap)
                      ⟨maskO, s0, s1, s2', hmoL, hs0L, hs1L, hs2L', sep_cast hm1 (by fperm)⟩
                      fun m' ⟨maskO', s0', s1', s2'', hmo', hs0', hs1', hs2'', hm'⟩ =>
                        hQ m' ⟨sigO, maskO', s0', s1', s2'', hsoL, hmo', hs0', hs1', hs2'',
                          sep_cast hm' (by fperm)⟩
    · tactic => exact hSt0

public theorem bwen_sc_cap_sigma_and_spikes_wp (Γ : Env)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec) :
    ∀ xs m Q X, bwenScCapSigmaAndSpikesSpec xs m Q X →
      Func.wp Γ bwen_sc_cap_sigma_and_spikes_body xs m Q X := by
  rintro ⟨yPtr, sigPtr, nFlags, capRatio, outPtr, scrPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_cap_sigma_and_spikes_body
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have hMax := bv64_toNat_maxDim
  have hnDef := bv64_and_lo32 nFlags
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic =>
        have hEq : (nFlags &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl))))
    · tactic => unfold bwenMaxDim; rw [hnDef]; omega
    · ftactic =>
        have hYNe : yPtr ≠ 0#64 := by assumption
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ (nFlags &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hnMax : (nFlags &&& 0xFFFFFFFF#64).toNat ≤ bwenMaxDim := by
          unfold bwenMaxDim; rw [hnDef]; omega
        obtain ⟨yws, sigWs, ows0, sws0, R, hm0, hyLen, hsigLen, hoLen, hsLen, hQ⟩ :=
          hGood hYNe hOutNe hScrNe hn1 hnMax
        unfold bwenMaxDim at hnMax
        let nBV : BitVec 64 := nFlags &&& 0xFFFFFFFF#64
        have hnBVeq : nBV.toNat = nFlags.toNat % 2 ^ 32 := hnDef
        have hn1' : 1 ≤ nBV.toNat := hn1
        have hnMax' : nBV.toNat ≤ 1048576 := hnMax
        have h2nBV : ((2 : BitVec 64) * nBV).toNat = 2 * nBV.toNat :=
          bv64_mul_small (by rw [h2]; omega)
        let maskPtr : BitVec 64 := outPtr + nBV * 8
        let d2Ptr : BitVec 64 := scrPtr + nBV * 8
        let sbPtr : BitVec 64 := scrPtr + 2 * nBV * 8
        have hmaskPtr : outPtr + BitVec.ofNat 64 (8 * nBV.toNat) = maskPtr := by
          dsimp only [maskPtr]; rw [bv64_mul8_eq nBV rfl]
        have hd2Ptr : scrPtr + BitVec.ofNat 64 (8 * nBV.toNat) = d2Ptr := by
          dsimp only [d2Ptr]; rw [bv64_mul8_eq nBV rfl]
        have hsbPtr : scrPtr + BitVec.ofNat 64 (8 * (2 * nBV.toNat)) = sbPtr := by
          dsimp only [sbPtr]; rw [bv64_mul8_eq (2 * nBV) h2nBV]
        let outRest := ows0.drop (2 * nBV.toNat)
        let scrRest := sws0.drop (3 * nBV.toNat)
        let Rbase : Mem 64 → Prop :=
          array64 (outPtr + BitVec.ofNat 64 (8 * (2 * nBV.toNat))) outRest ⋆
            array64 (scrPtr + BitVec.ofNat 64 (8 * (3 * nBV.toNat))) scrRest ⋆ R
        let Rcap : Mem 64 → Prop :=
          (if sigPtr = 0#64 then emp else array64 sigPtr sigWs) ⋆ Rbase
        have hSt0 : CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap mem := by
          refine ⟨ows0.take nBV.toNat, (ows0.drop nBV.toNat).take nBV.toNat,
            sws0.take nBV.toNat, (sws0.drop nBV.toNat).take nBV.toNat,
            (sws0.drop (2 * nBV.toNat)).take nBV.toNat, List.length_take_of_le (by omega),
            by simp only [List.length_take, List.length_drop]; omega,
            List.length_take_of_le (by omega),
            by simp only [List.length_take, List.length_drop]; omega,
            by simp only [List.length_take, List.length_drop]; omega, ?_⟩
          rw [array64_split2_n outPtr ows0 nBV.toNat hoLen,
            array64_split3_n scrPtr sws0 nBV.toNat hsLen, hmaskPtr, hd2Ptr, hsbPtr] at hm0
          exact sep_cast hm0 (by dsimp only [Rcap, Rbase]; fperm)
        have hCapQ : ∀ m', CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap m' →
            Q (true, ()) m' := by
          rintro m' ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hm'⟩
          refine hQ true (sigO ++ maskO ++ outRest) (s0 ++ s1 ++ s2 ++ scrRest) m'
            (by simp only [List.length_append, hsoL, hmoL, outRest, List.length_drop]; omega)
            (by simp only [List.length_append, hs0L, hs1L, hs2L, scrRest, List.length_drop]; omega)
            ?_
          rw [← array64_join2_n outPtr sigO maskO outRest hsoL hmoL,
            ← array64_join3_n scrPtr s0 s1 s2 scrRest hs0L hs1L hs2L,
            hmaskPtr, hd2Ptr, hsbPtr]
          exact sep_cast hm' (by dsimp only [Rcap, Rbase]; fperm)
        sym =>
          fsteps_nogrp
          fjoin_same
          · fjoin (fun (_, ()) m1 =>
              CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap m1)
            · ftactic =>
                rename_i m1 hSt1
                exact cap_spike_wp hSort hn1' hnMax' hyLen hSt1 hCapQ
            · fsteps_nogrp
              · ftactic =>
                  have hSigNe : sigPtr ≠ 0#64 := by assumption
                  have hsInL := hsigLen hSigNe
                  rcases hSt0 with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hm⟩
                  have hRcapEq : Rcap = (array64 sigPtr sigWs ⋆ Rbase) := by
                    dsimp only [Rcap]; rw [ite_eq_right hSigNe]
                  rw [hRcapEq] at hm
                  exact cap_sig_in_wp hSort hn1' hnMax' hsInL hsoL hmoL hs0L
                    (Rrest := array64 d2Ptr s1 ⋆ array64 sbPtr s2 ⋆ array64 yPtr yws ⋆ Rbase)
                    (sep_cast hm (by fperm))
                    fun i sigO' maskO' s0' m' hso' hmo' hs0' hm' => by
                      apply_assumption
                      exact ⟨sigO', maskO', s0', s1, s2, hso', hmo', hs0', hs1L, hs2L,
                        by rw [hRcapEq]; exact sep_cast hm' (by fperm)⟩
              · floop_inv
                  (inv := fun (i, ()) ml =>
                    i.toNat ≤ nBV.toNat ∧
                    CapState outPtr maskPtr scrPtr d2Ptr sbPtr yPtr nBV.toNat yws Rcap ml)
                  (μ := fun (i, ()) => nBV.toNat - i.toNat)
                · fjump
                  tactic => exact ⟨by omega, hSt0⟩
                · ftactic =>
                    rename_i ml ihi hiLe hSt
                    rcases hSt with ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hiInc := bv64_add1_toNat i (by omega)
                          rw [hiInc]; omega
                      · tactic =>
                          have hiInc := bv64_add1_toNat i (by omega)
                          refine ⟨by rw [hiInc]; omega, _, _, s0, s1, s2, ?_, ?_, hs0L, hs1L,
                            hs2L, sep_cast (by assumption) (by fperm)⟩ <;> omega
                      · tactic =>
                          exact ⟨sigO, maskO, s0, s1, s2, hsoL, hmoL, hs0L, hs1L, hs2L, hml⟩
          · fsteps_nogrp

/-! ## 3. `bwen_sc_form_normal_and_chol_wp` -/

private def CholMLState (mPtr lPtr : BitVec 64) (mLen lLen : Nat) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ mws lws : List (BitVec 64), mws.length = mLen ∧ lws.length = lLen ∧
    (array64 mPtr mws ⋆ array64 lPtr lws ⋆ R) m

private def CholLState (lPtr : BitVec 64) (lLen : Nat) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ lws : List (BitVec 64), lws.length = lLen ∧ (array64 lPtr lws ⋆ R) m

private c0_subexpr! formNormalBlkSub from bwen_sc_form_normal_and_chol_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1]

private c0_subexpr! formCholSub from bwen_sc_form_normal_and_chol_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr! formCholJSub from formCholSub at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private theorem form_chol_j_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {lPtr nBV bBV att tBV : BitVec 64} {J : Tup Cont [[i64, i64]]}
    {lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64)
    (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholLState lPtr lLen R m0)
    (hQtrue : ∀ m', CholLState lPtr lLen R m' → Q (true, ()) m')
    (hJnext : ∀ m', CholLState lPtr lLen R m' → J.1 (tBV, att + 1, ()) m') :
    wp Γ Q X (formCholJSub lPtr nBV bBV J att tBV) m0 := by
  unfold formCholJSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have hTotLe : (bBV.toNat + 1) * nBV.toNat ≤ 65 * 1048576 := Nat.mul_le_mul (by omega) hnMax
  have hnLeL : nBV.toNat ≤ lLen := by
    have h1n : 1 * nBV.toNat ≤ (bBV.toNat + 1) * nBV.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1n; omega
  sym =>
    floop_inv
      (inv := fun (_, j, ()) mj => j.toNat ≤ nBV.toNat ∧ CholLState lPtr lLen R mj)
      (μ := fun (_, j, ()) => nBV.toNat - j.toNat)
    · fjump
      tactic => exact ⟨by omega, hSt0⟩
    · ftactic =>
        rename_i mj ihj hjLe hSt
        sym =>
          fjoin0 (CholLState lPtr lLen R)
          · ftactic =>
              rename_i mEx hEx
              sym =>
                fsteps_nogrp
                · tactic => exact hEx
                · tactic => exact hJnext mEx hEx
          · ftactic =>
              rcases hSt with ⟨lws, hlL, hmj⟩
              have hCur : CholLState lPtr lLen R mj := ⟨lws, hlL, hmj⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjLt : j.toNat < nBV.toNat := by assumption
                    have hjInc := bv64_add1_toNat j (by omega)
                    sym =>
                      fjoin (fun (_, ()) m1 => CholLState lPtr lLen R m1)
                      · ftactic =>
                          rename_i m1 hSt1
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hjInc]; omega
                            · tactic => exact ⟨by rw [hjInc]; omega, hSt1⟩
                      · fsteps_nogrp
                        · ftactic =>
                            have hn1j : (nBV - 1 - j).toNat = nBV.toNat - 1 - j.toNat := by
                              have hn1s := bv64_sub_small (a := nBV) (b := 1) (by rw [h1]; omega)
                              rw [bv64_sub_small (by rw [hn1s, h1]; omega), hn1s, h1]
                            sym =>
                              fjoin_same (fun (dm : BitVec 64) =>
                                dm.toNat = min bBV.toNat (nBV.toNat - 1 - j.toNat))
                              · ftactic =>
                                  rename_i dm hdm
                                  have hdmB : dm.toNat ≤ bBV.toNat := by omega
                                  have hdmN : j.toNat + dm.toNat < nBV.toNat := by omega
                                  sym =>
                                    fjoin0 (CholLState lPtr lLen R)
                                    · ftactic =>
                                        rename_i m2 hSt2
                                        sym => fsteps_nogrp; tactic => exact hSt2
                                    · fsteps_nogrp
                                      · floop_inv
                                          (inv := fun (d, ()) md =>
                                            1 ≤ d.toNat ∧ d.toNat ≤ dm.toNat + 1 ∧
                                            CholLState lPtr lLen R md)
                                          (μ := fun (d, ()) => dm.toNat + 1 - d.toNat)
                                        · fjump
                                          tactic =>
                                            refine ⟨by omega, by omega, _, ?_,
                                              sep_cast (by assumption) (by fperm)⟩; omega
                                        · ftactic =>
                                            rename_i md ihd hd1 hdLe hStd
                                            rcases hStd with ⟨lwsD, hlLD, hmd⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hdLeDm : d.toNat ≤ dm.toNat := by omega
                                                  have hdInc := bv64_add1_toNat d (by omega)
                                                  have hdnBd : d.toNat * nBV.toNat + nBV.toNat ≤
                                                      lwsD.length := by
                                                    have hm := Nat.mul_le_mul_right nBV.toNat
                                                      (by omega : d.toNat + 1 ≤ bBV.toNat + 1)
                                                    rw [Nat.succ_mul] at hm; omega
                                                  have hdnM : (d * nBV).toNat =
                                                      d.toNat * nBV.toNat := by
                                                    have hbd : d.toNat * nBV.toNat ≤ 65 * 1048576 :=
                                                      Nat.mul_le_mul (by omega) hnMax
                                                    exact bv64_mul_small (by omega)
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => rw [hdInc]; omega
                                                    · tactic =>
                                                        refine ⟨by rw [hdInc]; omega,
                                                          by rw [hdInc]; omega, _, ?_,
                                                          sep_cast (by assumption) (by fperm)⟩
                                                        omega
                                              · floop_inv
                                                  (inv := fun (r, ()) mr =>
                                                    r.toNat ≤ dm.toNat ∧ CholLState lPtr lLen R mr)
                                                  (μ := fun (r, ()) => dm.toNat - r.toNat)
                                                · fjump
                                                  tactic => exact ⟨by omega, lwsD, hlLD, hmd⟩
                                                · ftactic =>
                                                    rename_i mr ihr hrLe hStr
                                                    rcases hStr with ⟨lwsR, hlLR, hmr⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hrLt : r.toNat < dm.toNat :=
                                                            by assumption
                                                          have hrInc := bv64_add1_toNat r (by omega)
                                                          have hr1nBd :
                                                              (r.toNat + 1) * nBV.toNat +
                                                                nBV.toNat ≤ lwsR.length := by
                                                            have hm := Nat.mul_le_mul_right
                                                              nBV.toNat
                                                              (by omega : r.toNat + 2 ≤
                                                                bBV.toNat + 1)
                                                            rw [Nat.succ_mul] at hm; omega
                                                          have hr1n : ((r + 1) * nBV).toNat =
                                                              (r.toNat + 1) * nBV.toNat := by
                                                            have hbd : (r.toNat + 1) * nBV.toNat ≤
                                                                65 * 1048576 :=
                                                              Nat.mul_le_mul (by omega) hnMax
                                                            rw [bv64_mul_small
                                                              (by rw [hrInc]; omega), hrInc]
                                                          have hkEq : (j + 1 + r).toNat =
                                                              j.toNat + 1 + r.toNat := by
                                                            rw [bv64_add_small
                                                              (by rw [hjInc]; omega), hjInc]
                                                          have hremEq : (dm - r).toNat =
                                                              dm.toNat - r.toNat :=
                                                            bv64_sub_small (by omega)
                                                          sym =>
                                                            fsteps_nogrp
                                                            floop_inv
                                                              (inv := fun (s, ()) ms =>
                                                                s.toNat ≤ (dm - r).toNat ∧
                                                                CholLState lPtr lLen R ms)
                                                              (μ := fun (s, ()) =>
                                                                (dm - r).toNat - s.toNat)
                                                            · fjump
                                                              tactic =>
                                                                exact ⟨by omega, lwsR, hlLR, hmr⟩
                                                            · ftactic =>
                                                                rename_i ms ihs hsLe hSts
                                                                rcases hSts with ⟨lwsS, hlLS, hms⟩
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      have hsLt : s.toNat <
                                                                          dm.toNat - r.toNat :=
                                                                        by omega
                                                                      have hsInc :=
                                                                        bv64_add1_toNat s (by omega)
                                                                      have hsnBd : s.toNat *
                                                                          nBV.toNat + nBV.toNat ≤
                                                                          lwsS.length := by
                                                                        have hm :=
                                                                          Nat.mul_le_mul_right
                                                                            nBV.toNat (by omega :
                                                                              s.toNat + 1 ≤
                                                                                bBV.toNat + 1)
                                                                        rw [Nat.succ_mul] at hm
                                                                        omega
                                                                      have hrsBd : (r.toNat + 1 +
                                                                          s.toNat) * nBV.toNat +
                                                                          nBV.toNat ≤
                                                                          lwsS.length := by
                                                                        have hm :=
                                                                          Nat.mul_le_mul_right
                                                                            nBV.toNat (by omega :
                                                                              r.toNat + 1 +
                                                                                s.toNat + 1 ≤
                                                                                bBV.toNat + 1)
                                                                        rw [Nat.succ_mul] at hm
                                                                        omega
                                                                      have hsn : (s * nBV).toNat =
                                                                          s.toNat * nBV.toNat := by
                                                                        have hbd : s.toNat *
                                                                            nBV.toNat ≤
                                                                            65 * 1048576 :=
                                                                          Nat.mul_le_mul (by omega)
                                                                            hnMax
                                                                        exact bv64_mul_small
                                                                          (by omega)
                                                                      have hr1s : (r + 1 + s).toNat
                                                                          = r.toNat + 1 + s.toNat :=
                                                                        by rw [bv64_add_small
                                                                          (by rw [hrInc]; omega),
                                                                          hrInc]
                                                                      have hrsn : ((r + 1 + s) *
                                                                          nBV).toNat = (r.toNat + 1
                                                                          + s.toNat) * nBV.toNat :=
                                                                        by
                                                                        have hbd : (r.toNat + 1 +
                                                                            s.toNat) * nBV.toNat ≤
                                                                            65 * 1048576 :=
                                                                          Nat.mul_le_mul (by omega)
                                                                            hnMax
                                                                        rw [bv64_mul_small
                                                                          (by rw [hr1s]; omega),
                                                                          hr1s]
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · tactic =>
                                                                            rw [hsInc]; omega
                                                                        · tactic =>
                                                                            refine ⟨by
                                                                              rw [hsInc]; omega,
                                                                              _, ?_, sep_cast
                                                                                (by assumption)
                                                                                (by fperm)⟩; omega
                                                                  · tactic => rw [hrInc]; omega
                                                                  · tactic =>
                                                                      exact ⟨by rw [hrInc]; omega,
                                                                        lwsS, hlLS, hms⟩
                                                      · tactic => exact ⟨lwsR, hlLR, hmr⟩
                                      · tactic =>
                                          refine ⟨_, ?_, sep_cast (by assumption) (by fperm)⟩; omega
                              · fsteps_nogrp
                                · tactic => omega
                                · tactic => rw [hn1j]; omega
                        · tactic => exact hCur
                        · tactic => exact hCur
                · tactic => exact hCur
                · tactic => exact hCur

private theorem form_chol_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {mPtr lPtr nBV bBV totBV t0 : BitVec 64} {mLen lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hbLe : bBV.toNat ≤ 64)
    (htot : totBV.toNat = (bBV.toNat + 1) * nBV.toNat)
    (hmLen : (bBV.toNat + 1) * nBV.toNat ≤ mLen) (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholMLState mPtr lPtr mLen lLen R m0)
    (hQ : ∀ (ok : Bool) (m' : Mem 64), CholMLState mPtr lPtr mLen lLen R m' → Q (ok, ()) m') :
    wp Γ Q X (formCholSub mPtr lPtr nBV bBV totBV t0) m0 := by
  unfold formCholSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have hTotBd : totBV.toNat ≤ 65 * 1048576 := by rw [htot]; exact Nat.mul_le_mul (by omega) hnMax
  have hnLeM : nBV.toNat ≤ mLen := by
    have h1n : 1 * nBV.toNat ≤ (bBV.toNat + 1) * nBV.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1n; omega
  sym =>
    floop_inv
      (inv := fun (_, att, ()) ml => att.toNat ≤ 2 ∧ CholMLState mPtr lPtr mLen lLen R ml)
      (μ := fun (_, att, ()) => 2 - att.toNat)
    · fjump
      tactic => exact ⟨by omega, hSt0⟩
    · ftactic =>
        rename_i ml iha hattLe hSt
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hattLt : att.toNat < 2 := by omega
              have hattInc := bv64_add1_toNat att (by omega)
              sym =>
                fjoin0 (CholMLState mPtr lPtr mLen lLen R)
                · ftactic =>
                    rename_i m1 hSt1
                    sym =>
                      floop_inv
                        (inv := fun (t, ()) mt =>
                          t.toNat ≤ totBV.toNat ∧ CholMLState mPtr lPtr mLen lLen R mt)
                        (μ := fun (t, ()) => totBV.toNat - t.toNat)
                      · fjump
                        tactic => exact ⟨by omega, hSt1⟩
                      · ftactic =>
                          rename_i mt iht htLe hStt
                          rcases hStt with ⟨mws, lws, hmL, hlL, hmt⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have htInc := bv64_add1_toNat t (by omega)
                                rw [htInc]; omega
                            · tactic =>
                                have htInc := bv64_add1_toNat t (by omega)
                                refine ⟨by rw [htInc]; omega, mws, _, hmL, ?_,
                                  sep_cast (by assumption) (by fperm)⟩; omega
                            · ftactic =>
                                exact form_chol_j_wp hn1 hnMax hbLe hlLen
                                  (R := array64 mPtr mws ⋆ R)
                                  ⟨lws, hlL, sep_cast hmt (by fperm)⟩
                                  (fun m' ⟨lws', hlL', hm'⟩ =>
                                    hQ true m' ⟨mws, lws', hmL, hlL', sep_cast hm' (by fperm)⟩)
                                  (fun m' ⟨lws', hlL', hm'⟩ =>
                                    iha (t, att + 1, ()) m' (by rw [hattInc]; omega)
                                      ⟨by rw [hattInc]; omega, mws, lws', hmL, hlL',
                                        sep_cast hm' (by fperm)⟩)
                · ftactic =>
                    rcases hSt with ⟨mws0, lws0, hmL0, hlL0, hml⟩
                    sym =>
                      fsteps_nogrp
                      · floop_inv
                          (inv := fun (_, j, ()) mj => mj = ml ∧ j.toNat ≤ nBV.toNat)
                          (μ := fun (_, j, ()) => nBV.toNat - j.toNat)
                        · fjump
                          tactic => exact ⟨rfl, by omega⟩
                        · ftactic =>
                            rename_i ihj hjLe
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hjInc := bv64_add1_toNat j (by omega)
                                  rw [hjInc]; omega
                              · tactic =>
                                  have hjInc := bv64_add1_toNat j (by omega)
                                  exact ⟨rfl, by rw [hjInc]; omega⟩
                              · fsteps_nogrp
                                fjoin_same
                                · fsteps_nogrp
                                  floop_inv
                                    (inv := fun (j, ()) mj2 =>
                                      j.toNat ≤ nBV.toNat ∧ CholMLState mPtr lPtr mLen lLen R mj2)
                                    (μ := fun (j, ()) => nBV.toNat - j.toNat)
                                  · fjump
                                    tactic => exact ⟨by omega, mws0, lws0, hmL0, hlL0, hml⟩
                                  · ftactic =>
                                      rename_i mj2 ihj2 hjLe2 hSt2
                                      rcases hSt2 with ⟨mws2, lws2, hmL2, hlL2, hmj2⟩
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hjInc := bv64_add1_toNat j (by omega)
                                            rw [hjInc]; omega
                                        · tactic =>
                                            have hjInc := bv64_add1_toNat j (by omega)
                                            refine ⟨by rw [hjInc]; omega, _, lws2, ?_, hlL2,
                                              sep_cast (by assumption) (by fperm)⟩; omega
                                        · tactic => exact ⟨mws2, lws2, hmL2, hlL2, hmj2⟩
                                · fsteps_nogrp
                      · tactic => exact ⟨mws0, lws0, hmL0, hlL0, hml⟩
          · tactic => exact hSt

private theorem form_normal_blk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {fPtr wPtr delta mPtr lPtr nBV mBV nbBV bBV totBV t0 wBV : BitVec 64}
    {fws wws : List (BitVec 64)} {mLen lLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ 1048576) (hmLe : mBV.toNat ≤ 32)
    (hnb1 : 1 ≤ nbBV.toNat) (hnbLe : nbBV.toNat ≤ 3) (hbLe : bBV.toNat ≤ 64)
    (hwBV : wBV.toNat = 2 * mBV.toNat + 1) (htot : totBV.toNat = (bBV.toNat + 1) * nBV.toNat)
    (hfLen : nbBV.toNat * (nBV.toNat * (2 * mBV.toNat + 1)) ≤ fws.length)
    (hwLen : nbBV.toNat * nBV.toNat ≤ wws.length)
    (hmLen : (bBV.toNat + 1) * nBV.toNat ≤ mLen) (hlLen : (bBV.toNat + 1) * nBV.toNat ≤ lLen)
    (hSt0 : CholMLState mPtr lPtr mLen lLen (array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (m' : Mem 64),
      CholMLState mPtr lPtr mLen lLen (array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m' →
        Q (ok, ()) m') :
    wp Γ Q X (formNormalBlkSub fPtr wPtr delta mPtr lPtr nBV mBV nbBV bBV totBV t0 wBV) m0 := by
  unfold formNormalBlkSub
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  let w : Nat := 2 * mBV.toNat + 1
  let Rfull : Mem 64 → Prop := array64 fPtr fws ⋆ array64 wPtr wws ⋆ R
  have hnwLe : nBV.toNat * w ≤ 1048576 * 65 := Nat.mul_le_mul hnMax (by omega)
  have hnwBV : (nBV * wBV).toNat = nBV.toNat * w := by
    rw [bv64_mul_small (by rw [hwBV]; exact Nat.lt_of_le_of_lt hnwLe (by decide)), hwBV]
  have hnLeM : nBV.toNat ≤ mLen := by
    have h1n : 1 * nBV.toNat ≤ (bBV.toNat + 1) * nBV.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at h1n; omega
  sym =>
    floop_inv
      (inv := fun (blk, ()) mb => blk.toNat ≤ nbBV.toNat ∧ CholMLState mPtr lPtr mLen lLen Rfull mb)
      (μ := fun (blk, ()) => nbBV.toNat - blk.toNat)
    · fjump
      tactic => exact ⟨by omega, hSt0⟩
    · ftactic =>
        rename_i mb ihb hblkLe hStb
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hblkLt : blk.toNat < nbBV.toNat := by omega
              have hblkInc := bv64_add1_toNat blk (by omega)
              have hbn : (blk * nBV).toNat = blk.toNat * nBV.toNat := by
                have hbd : blk.toNat * nBV.toNat ≤ 3 * 1048576 := Nat.mul_le_mul (by omega) hnMax
                exact bv64_mul_small (by omega)
              have hbnw : (blk * (nBV * wBV)).toNat = blk.toNat * (nBV.toNat * w) := by
                have hbd : blk.toNat * (nBV.toNat * w) ≤ 3 * (1048576 * 65) :=
                  Nat.mul_le_mul (by omega) hnwLe
                rw [bv64_mul_small (by rw [hnwBV]; omega), hnwBV]
              have hwBd : blk.toNat * nBV.toNat + nBV.toNat ≤ wws.length := by
                have hm := Nat.mul_le_mul_right nBV.toNat (by omega : blk.toNat + 1 ≤ nbBV.toNat)
                rw [Nat.succ_mul] at hm; exact Nat.le_trans hm hwLen
              let wBlkPtr := wPtr + blk * nBV * 8
              have hwBlkPtr : wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat)) = wBlkPtr := by
                dsimp only [wBlkPtr]; rw [bv64_mul8_eq _ hbn]
              let wBlkWs := (wws.drop (blk.toNat * nBV.toNat)).take nBV.toNat
              have hwBlkL : wBlkWs.length = nBV.toNat := by
                simp only [wBlkWs, List.length_take, List.length_drop]; omega
              let RwBlk : Mem 64 → Prop :=
                array64 wPtr (wws.take (blk.toNat * nBV.toNat)) ⋆
                array64 (wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat + nBV.toNat)))
                  (wws.drop (blk.toNat * nBV.toNat + nBV.toNat)) ⋆ R
              have hWsplit : array64 wPtr wws =
                  (array64 wBlkPtr wBlkWs ⋆ array64 wPtr (wws.take (blk.toNat * nBV.toNat)) ⋆
                    array64 (wPtr + BitVec.ofNat 64 (8 * (blk.toNat * nBV.toNat + nBV.toNat)))
                      (wws.drop (blk.toNat * nBV.toNat + nBV.toNat))) := by
                rw [array64_slice_split wPtr wws (blk.toNat * nBV.toNat) nBV.toNat hwBd,
                  hwBlkPtr]; fperm
              sym =>
                fsteps_nogrp
                floop_inv
                  (inv := fun (i, ()) mi =>
                    i.toNat ≤ nBV.toNat ∧
                    CholMLState mPtr lPtr mLen lLen
                      (array64 fPtr fws ⋆ array64 wBlkPtr wBlkWs ⋆ RwBlk) mi)
                  (μ := fun (i, ()) => nBV.toNat - i.toNat)
                · fjump
                  tactic =>
                    rcases hStb with ⟨mwsB, lwsB, hmB, hlB, hmb⟩
                    refine ⟨by omega, mwsB, lwsB, hmB, hlB, ?_⟩
                    dsimp only [Rfull] at hmb; rw [hWsplit] at hmb
                    exact sep_cast hmb (by dsimp only [RwBlk]; fperm)
                · ftactic =>
                    rename_i mi ihi hiLe hSti
                    rcases hSti with ⟨mwsI, lwsI, hmI, hlI, hmi⟩
                    let Ri := array64 fPtr fws ⋆ array64 wBlkPtr wBlkWs ⋆ RwBlk
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hiLt : i.toNat < nBV.toNat := by omega
                          have hiInc := bv64_add1_toNat i (by omega)
                          sym =>
                            fjoin0 (CholMLState mPtr lPtr mLen lLen Ri)
                            · ftactic =>
                                rename_i mi' hSi'
                                sym =>
                                  fsteps_nogrp
                                  · tactic => rw [hiInc]; omega
                                  · tactic => exact ⟨by rw [hiInc]; omega, hSi'⟩
                            · fsteps_nogrp
                              · ftactic =>
                                  have hiw : (i * wBV).toNat = i.toNat * w := by
                                    have hbd : i.toNat * w ≤ 1048576 * 65 :=
                                      Nat.mul_le_mul (by omega) (by omega)
                                    rw [bv64_mul_small (by
                                      rw [hwBV]; exact Nat.lt_of_le_of_lt hbd (by decide)), hwBV]
                                  let fOff := blk.toNat * (nBV.toNat * w) + i.toNat * w
                                  have hfBd : fOff + w ≤ fws.length := by
                                    have h1i : (i.toNat + 1) * w ≤ nBV.toNat * w :=
                                      Nat.mul_le_mul_right w hiLt
                                    rw [Nat.succ_mul] at h1i
                                    have h1b : (blk.toNat + 1) * (nBV.toNat * w) ≤
                                        nbBV.toNat * (nBV.toNat * w) :=
                                      Nat.mul_le_mul_right _ hblkLt
                                    rw [Nat.succ_mul] at h1b
                                    have hfin := Nat.le_trans h1b hfLen
                                    dsimp only [fOff]; omega
                                  let rowPtr := fPtr + blk * (nBV * wBV) * 8 + i * wBV * 8
                                  have hrowPtr : fPtr + BitVec.ofNat 64 (8 * fOff) = rowPtr := by
                                    dsimp only [rowPtr, fOff]
                                    exact (bv64_add_mul8_eq fPtr (blk * (nBV * wBV)) (i * wBV)
                                      hbnw hiw).symm
                                  let rowWs := (fws.drop fOff).take w
                                  have hrowL : rowWs.length = w := by
                                    simp only [rowWs, List.length_take, List.length_drop]; omega
                                  let RfRow : Mem 64 → Prop :=
                                    array64 fPtr (fws.take fOff) ⋆
                                    array64 (fPtr + BitVec.ofNat 64 (8 * (fOff + w)))
                                      (fws.drop (fOff + w)) ⋆
                                    array64 wBlkPtr wBlkWs ⋆ RwBlk
                                  have hFsplit : array64 fPtr fws =
                                      (array64 rowPtr rowWs ⋆ array64 fPtr (fws.take fOff) ⋆
                                        array64 (fPtr + BitVec.ofNat 64 (8 * (fOff + w)))
                                          (fws.drop (fOff + w))) := by
                                    rw [array64_slice_split fPtr fws fOff w hfBd, hrowPtr]; fperm
                                  sym =>
                                    fjoin_same (fun (j0 : BitVec 64) =>
                                      j0.toNat = if mBV.toNat < i.toNat then i.toNat - mBV.toNat
                                        else 0)
                                    · ftactic =>
                                        rename_i j0 hj0
                                        sym =>
                                          fsteps_nogrp
                                          fjoin_same (fun (j1 : BitVec 64) =>
                                            j1.toNat = min nBV.toNat (i.toNat + mBV.toNat + 1))
                                          · ftactic =>
                                              rename_i j1 hj1
                                              have hj0Lo : i.toNat ≤ j0.toNat + mBV.toNat := by
                                                split at hj0 <;> omega
                                              have hj0Le1 : j0.toNat ≤ j1.toNat := by
                                                split at hj0 <;> omega
                                              have hj1N : j1.toNat ≤ nBV.toNat := by omega
                                              have hj1IM : j1.toNat ≤ i.toNat + mBV.toNat + 1 := by
                                                omega
                                              sym =>
                                                fsteps_nogrp
                                                floop_inv
                                                  (inv := fun (c1, ()) mc1 =>
                                                    j0.toNat ≤ c1.toNat ∧ c1.toNat ≤ j1.toNat ∧
                                                    CholMLState mPtr lPtr mLen lLen
                                                      (array64 rowPtr rowWs ⋆ RfRow) mc1)
                                                  (μ := fun (c1, ()) => j1.toNat - c1.toNat)
                                                · fjump
                                                  tactic =>
                                                    refine ⟨by omega, by omega, mwsI, lwsI, hmI,
                                                      hlI, ?_⟩
                                                    rw [hFsplit] at hmi
                                                    exact sep_cast hmi
                                                      (by dsimp only [RfRow]; fperm)
                                                · ftactic =>
                                                    rename_i mc1 ihc1 hc1Lo hc1Hi hStc1
                                                    rcases hStc1 with ⟨mws1, lws1, hm1, hl1, hmc1⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hc1Lt : c1.toNat < j1.toNat :=
                                                            by assumption
                                                          have hc1Inc := bv64_add1_toNat c1
                                                            (by omega)
                                                          sym =>
                                                            fjoin_same (fun (c2m : BitVec 64) =>
                                                              c2m.toNat =
                                                                min j1.toNat
                                                                  (c1.toNat + bBV.toNat + 1))
                                                            · ftactic =>
                                                                rename_i c2m hc2m
                                                                sym =>
                                                                  floop_inv
                                                                    (inv := fun (c2, ()) mc2 =>
                                                                      c1.toNat ≤ c2.toNat ∧
                                                                      c2.toNat ≤ c2m.toNat ∧
                                                                      CholMLState mPtr lPtr mLen
                                                                        lLen (array64 rowPtr rowWs
                                                                          ⋆ RfRow) mc2)
                                                                    (μ := fun (c2, ()) =>
                                                                      c2m.toNat - c2.toNat)
                                                                  · fjump
                                                                    tactic =>
                                                                      exact ⟨by omega, by omega,
                                                                        mws1, lws1, hm1, hl1, hmc1⟩
                                                                  · ftactic =>
                                                                      rename_i mc2 ihc2 hc2Lo hc2Hi
                                                                        hStc2
                                                                      rcases hStc2 with ⟨mws2, lws2,
                                                                        hm2, hl2, hmc2⟩
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic =>
                                                                            have hc2Lt :
                                                                                c2.toNat < c2m.toNat
                                                                              := by assumption
                                                                            have hc2J1 :
                                                                                c2.toNat < j1.toNat
                                                                              := by omega
                                                                            have hc2Inc :=
                                                                              bv64_add1_toNat c2
                                                                                (by omega)
                                                                            have hsub :
                                                                                (c2 - c1).toNat =
                                                                                c2.toNat -
                                                                                  c1.toNat :=
                                                                              bv64_sub_small hc2Lo
                                                                            have hdnBd : (c2.toNat -
                                                                                c1.toNat) *
                                                                                nBV.toNat +
                                                                                nBV.toNat ≤
                                                                                mws2.length := by
                                                                              have hm :=
                                                                                mul_succ_le_of_lt
                                                                                  (k := nBV.toNat)
                                                                                  (by omega :
                                                                                    c2.toNat -
                                                                                      c1.toNat <
                                                                                      bBV.toNat + 1)
                                                                              omega
                                                                            have hdnBound :
                                                                                (c2.toNat -
                                                                                  c1.toNat) *
                                                                                  nBV.toNat ≤
                                                                                  65 * 1048576 :=
                                                                              Nat.mul_le_mul
                                                                                (by omega) hnMax
                                                                            have hdnM : ((c2 - c1) *
                                                                                nBV).toNat =
                                                                                (c2.toNat -
                                                                                  c1.toNat) *
                                                                                  nBV.toNat := by
                                                                              rw [bv64_mul_small
                                                                                (by rw [hsub]
                                                                                    omega), hsub]
                                                                            have hidxM :
                                                                                ((c2 - c1) * nBV +
                                                                                  c1).toNat =
                                                                                (c2.toNat -
                                                                                  c1.toNat) *
                                                                                  nBV.toNat +
                                                                                  c1.toNat := by
                                                                              rw [bv64_add_small
                                                                                (by rw [hdnM]
                                                                                    omega), hdnM]
                                                                            let idxM := (c2.toNat -
                                                                              c1.toNat) * nBV.toNat
                                                                              + c1.toNat
                                                                            let cellPtr := mPtr +
                                                                              ((c2 - c1) * nBV + c1)
                                                                                * 8
                                                                            have hcellPtr :
                                                                                mPtr + BitVec.ofNat
                                                                                  64 (8 * idxM) =
                                                                                  cellPtr := by
                                                                              dsimp only [cellPtr,
                                                                                idxM]
                                                                              rw [bv64_mul8_eq _
                                                                                hidxM]
                                                                            have hcurML :
                                                                                (List.take 1
                                                                                  (List.drop idxM
                                                                                    mws2)).length =
                                                                                  1 :=
                                                                              by simp only [
                                                                                List.length_take,
                                                                                List.length_drop]
                                                                                 dsimp only [idxM]
                                                                                 omega
                                                                            let Rc :=
                                                                              array64 lPtr lws2 ⋆
                                                                              (array64 rowPtr rowWs
                                                                                ⋆ RfRow)
                                                                            have hMsplit :=
                                                                              array64_slice_split
                                                                                mPtr mws2 idxM 1
                                                                                (by dsimp only
                                                                                      [idxM]; omega)
                                                                            rw [hcellPtr] at hMsplit
                                                                            rw [hMsplit] at hmc2
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              · tactic =>
                                                                                  rw [hc2Inc]; omega
                                                                              · tactic =>
                                                                                  rename_i pk _ hpk
                                                                                    hst
                                                                                  obtain ⟨mws3, h3L,
                                                                                    hm3⟩ :=
                                                                                    cell_rejoin
                                                                                      (xs := mws2)
                                                                                      (pk := pk)
                                                                                      (R := Rc)
                                                                                      (by dsimp only
                                                                                            [idxM]
                                                                                          omega)
                                                                                      (by omega)
                                                                                      hcellPtr hst
                                                                                  exact ⟨by
                                                                                    rw [hc2Inc];
                                                                                      omega, by
                                                                                    rw [hc2Inc];
                                                                                      omega, mws3,
                                                                                    lws2, by omega,
                                                                                    hl2, sep_cast
                                                                                      hm3
                                                                                      (by dsimp only
                                                                                            [Rc]
                                                                                          fperm)⟩
                                                                        · tactic =>
                                                                            rw [hc1Inc]; omega
                                                                        · tactic =>
                                                                            exact ⟨by
                                                                              rw [hc1Inc]; omega,
                                                                              by rw [hc1Inc]; omega,
                                                                              mws2, lws2, hm2, hl2,
                                                                              hmc2⟩
                                                            · fsteps_nogrp
                                                              · tactic => omega
                                                              · tactic =>
                                                                  have hcb : (c1 + bBV + 1).toNat =
                                                                      c1.toNat + bBV.toNat + 1 := by
                                                                    have h1a := bv64_add_small
                                                                      (a := c1) (b := bBV)
                                                                      (by omega)
                                                                    rw [bv64_add_small
                                                                      (by rw [h1a, h1]; omega),
                                                                      h1a, h1]
                                                                  rw [hcb]; omega
                                                      · tactic =>
                                                          refine ⟨mws1, lws1, hm1, hl1, ?_⟩
                                                          dsimp only [Ri]; rw [hFsplit]
                                                          exact sep_cast hmc1
                                                            (by dsimp only [RfRow]; fperm)
                                          · fsteps_nogrp
                                            · tactic => omega
                                            · tactic =>
                                                have him : (i + mBV + 1).toNat =
                                                    i.toNat + mBV.toNat + 1 := by
                                                  have h1a := bv64_add_small (a := i) (b := mBV)
                                                    (by omega)
                                                  rw [bv64_add_small (by rw [h1a, h1]; omega),
                                                    h1a, h1]
                                                rw [him]; omega
                                    · fsteps_nogrp
                                      · tactic => rw [bv64_sub_small (by omega)]; split <;> omega
                                      · tactic => split <;> omega
                              · tactic => exact ⟨mwsI, lwsI, hmI, hlI, hmi⟩
                      · tactic => rw [hblkInc]; omega
                      · tactic =>
                          refine ⟨by rw [hblkInc]; omega, mwsI, lwsI, hmI, hlI, ?_⟩
                          dsimp only [Rfull]; rw [hWsplit]
                          exact sep_cast hmi (by dsimp only [RwBlk]; fperm)
          · fjoin0 (CholMLState mPtr lPtr mLen lLen Rfull)
            · ftactic =>
                rename_i mD hStD
                exact form_chol_wp hn1 hnMax hbLe htot hmLen hlLen hStD hQ
            · fsteps_nogrp
              · floop_inv
                  (inv := fun (j, ()) mj =>
                    j.toNat ≤ nBV.toNat ∧ CholMLState mPtr lPtr mLen lLen Rfull mj)
                  (μ := fun (j, ()) => nBV.toNat - j.toNat)
                · fjump
                  tactic => exact ⟨by omega, hStb⟩
                · ftactic =>
                    rename_i mj ihj hjLe hStj
                    rcases hStj with ⟨mwsJ, lwsJ, hmJ, hlJ, hmj⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjInc := bv64_add1_toNat j (by omega)
                          rw [hjInc]; omega
                      · tactic =>
                          have hjInc := bv64_add1_toNat j (by omega)
                          refine ⟨by rw [hjInc]; omega, _, lwsJ, ?_, hlJ,
                            sep_cast (by assumption) (by fperm)⟩; omega
                      · tactic => exact ⟨mwsJ, lwsJ, hmJ, hlJ, hmj⟩
              · tactic => exact hStb

public theorem bwen_sc_form_normal_and_chol_wp (Γ : Env) :
    ∀ xs m Q X, bwenScFormNormalAndCholSpec xs m Q X →
      Func.wp Γ bwen_sc_form_normal_and_chol_body xs m Q X := by
  rintro ⟨fPtr, wPtr, nmn, delta, mPtr, lPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_form_normal_and_chol_body
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have h3 := bv64_toNat_3
  have h32 := bv64_toNat_32
  have h64 := bv64_toNat_64
  have hMax := bv64_toNat_maxDim
  have hnDef := bv64_and_lo32 nmn
  have hmDef : ((nmn >>> 32#64) &&& 255#64).toNat = (nmn.toNat / 2 ^ 32) % 256 := by
    rw [bv64_and_255]
    change (nmn >>> (32 : Nat)).toNat % 256 = _
    rw [bv64_ushr_nat]
  have hnbDef : ((nmn >>> 40#64) &&& 255#64).toNat = (nmn.toNat / 2 ^ 40) % 256 := by
    rw [bv64_and_255]
    change (nmn >>> (40 : Nat)).toNat % 256 = _
    rw [bv64_ushr_nat]
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic =>
        have hEq : (nmn &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl)))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          unfold bwenMaxDim; rw [hnDef]; omega))))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hmDef]; omega)))))))
    · tactic =>
        have hEq2 : ((nmn >>> (40 : Nat)) &&& 255#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          change ((nmn >>> (40 : Nat)) &&& 255#64).toNat = 0; rw [hEq2]; rfl))))))))
    · tactic =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [hnbDef]; omega))))))))
    · ftactic =>
        have hFNe : fPtr ≠ 0#64 := by assumption
        have hWNe : wPtr ≠ 0#64 := by assumption
        have hMNe : mPtr ≠ 0#64 := by assumption
        have hLNe : lPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ (nmn &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hnMax : (nmn &&& 0xFFFFFFFF#64).toNat ≤ bwenMaxDim := by
          unfold bwenMaxDim; rw [hnDef]; omega
        have hmLe : ((nmn >>> 32#64) &&& 255#64).toNat ≤ 32 := by rw [hmDef]; omega
        have hnb1 : 1 ≤ ((nmn >>> 40#64) &&& 255#64).toNat :=
          bv64_toNat_ne_zero (by assumption)
        have hnbLe : ((nmn >>> 40#64) &&& 255#64).toNat ≤ 3 := by rw [hnbDef]; omega
        obtain ⟨fws, wws, mws0, lws0, R, hm0, hfLen, hwLen, hmLen, hlLen, hQ⟩ :=
          hGood hFNe hWNe hMNe hLNe hn1 hnMax hmLe hnb1 hnbLe
        unfold bwenMaxDim at hnMax
        let nBV : BitVec 64 := nmn &&& (4294967295 : BitVec 64)
        let mBV : BitVec 64 := (nmn >>> (32 : Nat)) &&& (255 : BitVec 64)
        let nbBV : BitVec 64 := (nmn >>> (40 : Nat)) &&& (255 : BitVec 64)
        have hnEq : nBV.toNat = nmn.toNat % 2 ^ 32 := hnDef
        have hmEq : mBV.toNat = (nmn.toNat / 2 ^ 32) % 256 := hmDef
        have hnbEq : nbBV.toNat = (nmn.toNat / 2 ^ 40) % 256 := hnbDef
        have hn1' : 1 ≤ nBV.toNat := hn1
        have hnMax' : nBV.toNat ≤ 1048576 := hnMax
        have hmLe' : mBV.toNat ≤ 32 := hmLe
        have hnb1' : 1 ≤ nbBV.toNat := hnb1
        have hnbLe' : nbBV.toNat ≤ 3 := hnbLe
        let Rfull : Mem 64 → Prop := array64 fPtr fws ⋆ array64 wPtr wws ⋆ R
        have hSt0 : CholMLState mPtr lPtr mws0.length lws0.length Rfull mem :=
          ⟨mws0, lws0, rfl, rfl, sep_cast hm0 (by dsimp only [Rfull]; fperm)⟩
        have hQfull : ∀ (ok : Bool) (m' : Mem 64),
            CholMLState mPtr lPtr mws0.length lws0.length Rfull m' → Q (ok, ()) m' := by
          rintro ok m' ⟨mws', lws', hmL', hlL', hm'⟩
          exact hQ ok mws' lws' m' hmL' hlL' (sep_cast hm' (by dsimp only [Rfull]; fperm))
        sym =>
          fsteps_nogrp
          fjoin_same (fun (bBV : BitVec 64) => bBV.toNat = min (nBV.toNat - 1) (2 * mBV.toNat))
          · ftactic =>
              rename_i bBV hbEq
              have hbLe : bBV.toNat ≤ 64 := by omega
              have hTotEq : ((bBV + 1) * nBV).toNat = (bBV.toNat + 1) * nBV.toNat := by
                have hb1 := bv64_add1_toNat bBV (by omega)
                have hbd : (bBV.toNat + 1) * nBV.toNat ≤ 65 * 1048576 :=
                  Nat.mul_le_mul (by omega) hnMax'
                rw [bv64_mul_small (by rw [hb1]; omega), hb1]
              have hmLenB : (bBV.toNat + 1) * nBV.toNat ≤ mws0.length := by rw [hbEq]; exact hmLen
              have hlLenB : (bBV.toNat + 1) * nBV.toNat ≤ lws0.length := by rw [hbEq]; exact hlLen
              have hTotBd : ((bBV + 1) * nBV).toNat ≤ 65 * 1048576 := by
                rw [hTotEq]; exact Nat.mul_le_mul (by omega) hnMax'
              have hTotLeM : ((bBV + 1) * nBV).toNat ≤ mws0.length := by rw [hTotEq]; exact hmLenB
              have hwBV : ((2 : BitVec 64) * mBV + 1).toNat = 2 * mBV.toNat + 1 := by
                have h2m : ((2 : BitVec 64) * mBV).toNat = 2 * mBV.toNat :=
                  bv64_mul_small (by rw [h2]; omega)
                rw [bv64_add_small (by rw [h2m, h1]; omega), h2m, h1]
              sym =>
                fsteps_nogrp
                floop_inv
                  (inv := fun (t, ()) mt =>
                    t.toNat ≤ ((bBV + 1) * nBV).toNat ∧
                    CholMLState mPtr lPtr mws0.length lws0.length Rfull mt)
                  (μ := fun (t, ()) => ((bBV + 1) * nBV).toNat - t.toNat)
                · fjump
                  tactic => exact ⟨by omega, hSt0⟩
                · ftactic =>
                    rename_i mt iht htLe hStt
                    rcases hStt with ⟨mws, lws, hmL, hlL, hmt⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have htLt : t.toNat < ((bBV + 1) * nBV).toNat := by
                            rw [hTotEq, hnEq]; assumption
                          have htInc := bv64_add1_toNat t (by omega)
                          rw [htInc]; omega
                      · tactic =>
                          have htLt : t.toNat < ((bBV + 1) * nBV).toNat := by
                            rw [hTotEq, hnEq]; assumption
                          have htInc := bv64_add1_toNat t (by omega)
                          refine ⟨by rw [htInc]; omega, _, lws, ?_, hlL,
                            sep_cast (by assumption) (by fperm)⟩; omega
                      · ftactic =>
                          exact form_normal_blk_wp hn1' hnMax' hmLe' hnb1' hnbLe' hbLe hwBV hTotEq
                            hfLen hwLen hmLenB hlLenB ⟨mws, lws, hmL, hlL, hmt⟩ hQfull
          · fsteps_nogrp
            · tactic =>
                rw [bv64_sub_small (a := nBV) (b := 1) (by rw [h1]; omega), h1]; omega
            · tactic =>
                rw [bv64_mul_small (a := 2) (b := mBV) (by rw [h2]; omega), h2]; omega

#assert_std3 bwen_sc_cap_sigma_and_spikes_wp
#assert_std3 bwen_sc_form_normal_and_chol_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2
