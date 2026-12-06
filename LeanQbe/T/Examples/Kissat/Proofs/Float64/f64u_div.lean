/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_div` (`Proofs.Float64.f64u_div`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

local macro "f64_step" : grind =>
  `(grind| (
    fsteps_nogrp
    all_goals try fcall
    all_goals try ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]))

private theorem wp_let_udiv64_gen {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : ∀ d : BitVec 64, wp Γ Q X (k (d, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.udiv 64) (a, b, ())) k) m :=
  wp_udiv a b k hb fun d _ => hk d

private theorem wp_let_op_gen {Γ : Env} {sig ts rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : OpCode sig ts} {args : Tup (Arg Val) sig}
    {k : Tup Val ts → Expr Val Cont rs}
    (hok : c.wp (vals args) (fun _ => True))
    (hk : ∀ v, wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk c args) k) m := by
  rw [wp_let_op]
  exact OpCode.wp_mono c (vals args) (fun v _ => hk v) hok

private theorem div_mb_shl_ne_zero {mb r : BitVec 64}
    (hmb0 : mb ≠ 0#64) (hmblt : mb.toNat < 2 ^ 52) (hmsb : MsbBound mb r) :
    mb <<< ((52#64 - r).toNat % 64) ≠ 0#64 := by
  obtain ⟨hr_lt, hlo, hhi⟩ := hmsb hmb0
  have hr52 : r.toNat < 52 := Classical.byContradiction fun hge => by
    have hpow : 2 ^ 52 ≤ 2 ^ r.toNat := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsh : (52#64 - r).toNat % 64 = 52 - r.toNat := by bv_omega
  have hpow52 : 2 ^ r.toNat * 2 ^ (52 - r.toNat) = 2 ^ 52 := by
    rw [← Nat.pow_add, show r.toNat + (52 - r.toNat) = 52 by omega]
  have hpow53 : 2 ^ (r.toNat + 1) * 2 ^ (52 - r.toNat) = 2 ^ 53 := by
    rw [← Nat.pow_add, show r.toNat + 1 + (52 - r.toNat) = 53 by omega]
  have hprod_lo : 2 ^ 52 ≤ mb.toNat * 2 ^ (52 - r.toNat) := by
    rw [← hpow52]; exact Nat.mul_le_mul_right _ hlo
  have hprod_hi : mb.toNat * 2 ^ (52 - r.toNat) < 2 ^ 53 := by
    rw [← hpow53]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by omega))
  have hshl : (mb <<< ((52#64 - r).toNat % 64)).toNat = mb.toNat * 2 ^ (52 - r.toNat) := by
    rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hprod_hi (by decide))
  intro heq
  have hz : (mb <<< ((52#64 - r).toNat % 64)).toNat = 0 := by rw [heq]; rfl
  rw [hshl] at hz
  have : 0 < 2 ^ 52 := Nat.pow_pos (by omega)
  omega

private theorem div_mb_sub_ok {b : BitVec 64} (hb0 : b ≠ 0#64) (heb0 : b >>> 52#64 = 0#64) :
    let mb := b &&& ((1#64 <<< 52#64) - 1#64)
    mb ≠ 0#64 ∧ mb.toNat < 2 ^ 52 := by
  have hblt : b.toNat < 2 ^ 52 := by
    have h0 : (b >>> 52#64).toNat = 0 := by rw [heb0]; rfl
    change (b >>> (52 : Nat)).toNat = 0 at h0
    rw [BitVec.toNat_ushiftRight] at h0
    have := Nat.div_add_mod b.toNat (2 ^ 52)
    have := Nat.mod_lt b.toNat (Nat.pow_pos (a := 2) (n := 52) (by omega))
    omega
  have hand : b &&& ((1#64 <<< 52#64) - 1#64) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show ((1#64 <<< 52#64) - 1#64 : BitVec 64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hblt]
  exact ⟨by rwa [hand], by rwa [hand]⟩

private theorem div_mb_norm_ne_zero (b : BitVec 64) :
    (1#64 <<< 52#64) ||| (b &&& ((1#64 <<< 52#64) - 1#64)) ≠ 0#64 := by
  intro hzero
  have hbit : (((1#64 <<< 52#64) ||| (b &&& ((1#64 <<< 52#64) - 1#64))).getLsbD 52) = true := by
    simp [show (1#64 <<< 52#64 : BitVec 64) = 0x0010000000000000#64 from rfl]
  rw [hzero] at hbit
  simp at hbit

public theorem f64u_div_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uDivSpec a m Q X → Func.wp Γ f64u_div_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_div_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hb0 : b ≠ 0#64 := by assumption
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group
              (fun (mb, ()) m1 =>
                m1 = m ∧ mb ≠ 0#64 ∧ (b >>> 52#64 = 0#64 → mb.toNat < 2 ^ 52)) ?_ ?_
            · rintro _ ⟨mb, ⟨⟩⟩ m1 ⟨rfl, hmb0, hmblt⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                  · rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                        · rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                              · rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group
                                      (fun (mb', _, ()) m2 => m2 = m1 ∧ mb' ≠ 0#64) ?_ ?_
                                    · rintro _ ⟨mb', ean', ⟨⟩⟩ m2 ⟨rfl, hmb'0⟩
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                                          · rw [Blocks.get_here]
                                            repeat
                                              first
                                              | (refine wp_let_udiv64_gen hmb'0 fun _ => ?_)
                                              | (refine wp_let_op_gen (by trivial) fun _ => ?_)
                                            sym =>
                                              f64_step
                                              all_goals try f64_step
                                              all_goals try f64_step
                                              all_goals try f64_step
                                          · sym =>
                                              f64_step
                                              all_goals try f64_step
                                              all_goals try f64_step
                                    · intro _ hJmb
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have heb0 : b >>> 52#64 = 0#64 := by assumption
                                            c0_hcall hMsb
                                            refine fun r hmsb => ?_
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact ⟨rfl,
                                                  div_mb_shl_ne_zero hmb0 (hmblt heb0) hmsb⟩
                                        · ftactic => exact ⟨rfl, hmb0⟩
                              · sym =>
                                  f64_step
                                  all_goals try f64_step
                                  all_goals try f64_step
                        · sym =>
                            f64_step
                            all_goals try f64_step
                            all_goals try f64_step
                  · sym =>
                      f64_step
                      all_goals try f64_step
                      all_goals try f64_step
            · intro _ hJmb0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have heb0 : b >>> 52#64 = 0#64 := by assumption
                    obtain ⟨h1, h2⟩ := div_mb_sub_ok hb0 heb0
                    exact ⟨rfl, h1, fun _ => h2⟩
                · ftactic =>
                    exact ⟨rfl, div_mb_norm_ne_zero b, fun h => absurd h (by assumption)⟩
      · sym =>
          f64_step
          all_goals try f64_step
          all_goals try f64_step

end LeanQbe.T.Examples.Kissat.Proofs.Float64
