/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dmul
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dzero
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `ar_dmul` (`Arisca.Proofs.Driver.ar_dmul`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

private theorem bv32_or_lt_16 {i j : BitVec 32} (hi : i.toNat < 16) (hj : j.toNat < 16) :
    (i ||| j).toNat < 16 := by
  rw [BitVec.toNat_or]
  have H : ∀ a < 16, ∀ b < 16, (a ||| b) < 16 := by decide
  exact H i.toNat hi j.toNat hj

/-- WP soundness proof for `ar_dmul` against `arDmulSpec`. -/
public theorem ar_dmul_wp (Γ : LeanQbe.T.Env)
    (hDzero : Γ.Has "ar_dzero" arDzeroSpec) :
    ∀ xs m Q X, arDmulSpec xs m Q X → Func.wp Γ ar_dmul_body xs m Q X := by
  rintro ⟨pa, pb, pc, ⟨⟩⟩ m Q X ⟨a, b, c0, R, ha_len, hb_len, hc_len, hm, hQ⟩
  unfold Func.wp ar_dmul_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_call hDzero
      refine ⟨c0, array64 pa a ⋆ array64 pb b ⋆ R, hc_len,
        by dsimp only [Arg.val]; framecalc,
        fun c1 m1 hc1_len hc1_drop _ hc1_eval hm1 => ?_⟩
      dsimp only [Arg.val] at hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i32])
            (fun (i, ()) ml => ∃ c : List (BitVec 64),
              i.toNat ≤ 16 ∧ c.length = c0.length ∧ c.drop 16 = c0.drop 16 ∧
              (∀ σ4 : Nat → Bool, denseEval64 σ4 c =
                (List.range i.toNat).foldl (fun acc q => acc + denseTerm64 σ4 a q) 0#64 *
                  denseEval64 σ4 b) ∧
              (array64 pa a ⋆ array64 pb b ⋆ array64 pc c ⋆ R) ml)
            (fun (i, ()) _ => 16 - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi_inv ih => ?_)
          · sym =>
              fsteps
              tactic =>
                refine ⟨c1, Nat.zero_le 16, hc1_len, hc1_drop, fun σ4 => by simp [hc1_eval σ4],
                  by framecalc⟩
          · rcases hi_inv with ⟨c, hi_le, hclen, hcdrop, heval, hml⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi : i.toNat < 16 := by bv_omega
                  have hip1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  refine wp_join_group (ts := []) (fun _ ml' => ∃ c' : List (BitVec 64),
                      c'.length = c0.length ∧ c'.drop 16 = c0.drop 16 ∧
                      (∀ σ4 : Nat → Bool, denseEval64 σ4 c' =
                        (List.range (i.toNat + 1)).foldl
                          (fun acc q => acc + denseTerm64 σ4 a q) 0#64 * denseEval64 σ4 b) ∧
                      (array64 pa a ⋆ array64 pb b ⋆ array64 pc c' ⋆ R) ml')
                    (fun _ _ ml' ⟨c', hc'len, hc'drop, hc'eval, hc'ml⟩ => by
                      sym =>
                        fsteps
                        · tactic => bv_omega
                        · tactic =>
                            refine ⟨c', by bv_omega, hc'len, hc'drop, ?_, hc'ml⟩
                            rw [hip1]; exact hc'eval)
                    (fun J1 hJ1 => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hnz : a[i.toNat]'(by omega) ≠ 0#64 := by assumption
                            refine wp_loop_inv (ts := [i32])
                              (fun (j, ()) ml' => ∃ c_in : List (BitVec 64),
                                j.toNat ≤ 16 ∧ c_in.length = c0.length ∧
                                c_in.drop 16 = c0.drop 16 ∧
                                (∀ σ4 : Nat → Bool, denseEval64 σ4 c_in = denseEval64 σ4 c +
                                  denseTerm64 σ4 a i.toNat *
                                    (List.range j.toNat).foldl
                                      (fun acc q => acc + denseTerm64 σ4 b q) 0#64) ∧
                                (array64 pa a ⋆ array64 pb b ⋆ array64 pc c_in ⋆ R) ml')
                              (fun (j, ()) _ => 16 - j.toNat)
                              (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml' hj_inv ih2 => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  refine ⟨c, Nat.zero_le 16, hclen, hcdrop,
                                    fun σ4 => by simp [heval σ4], hml⟩
                            · rcases hj_inv with ⟨c_in, hj_le, hlen', hdrop', heval', hml'⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj : j.toNat < 16 := by bv_omega
                                    have h_ij_lt : (i ||| j).toNat < c_in.length := by
                                      have := bv32_or_lt_16 hi hj; omega
                                    have hai : i.toNat < a.length := by omega
                                    have hbj : j.toNat < b.length := by omega
                                    sym =>
                                      fsteps
                                      · tactic => bv_omega
                                      · tactic =>
                                          have hjp1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                                          have hij16 : (i ||| j).toNat < 16 := bv32_or_lt_16 hi hj
                                          let v := c_in.getD (i ||| j).toNat 0#64 +
                                            a.getD i.toNat 0#64 * b.getD j.toNat 0#64
                                          have hv_eq : v = c_in[(i ||| j).toNat]'h_ij_lt +
                                              a[i.toNat]'hai * b[j.toNat]'hbj := by
                                            dsimp only [v]
                                            rw [← d_getD_eq_getElem c_in 0#64 h_ij_lt,
                                              ← d_getD_eq_getElem a 0#64 hai,
                                              ← d_getD_eq_getElem b 0#64 hbj]
                                          have heval'' : ∀ σ4 : Nat → Bool,
                                              denseEval64 σ4 (c_in.set (i ||| j).toNat v) =
                                                denseEval64 σ4 c + denseTerm64 σ4 a i.toNat *
                                                  (List.range (j + 1).toNat).foldl
                                                    (fun acc q => acc + denseTerm64 σ4 b q)
                                                    0#64 := by
                                            intro σ4
                                            rw [denseEval64_set_add σ4 c_in hij16 (by omega),
                                              heval' σ4, hjp1, range_foldl_add_succ,
                                              BitVec.toNat_or, denseTerm64_or_mul, BitVec.mul_add,
                                              BitVec.add_assoc]
                                          refine ⟨c_in.set (i ||| j).toNat v, by bv_omega,
                                            by simp [hlen'],
                                            by rw [List.drop_set_of_lt hij16, hdrop'], heval'', ?_⟩
                                          rw [hv_eq]
                                          framecalc
                                · tactic =>
                                    have heqj : j.toNat = 16 := by bv_omega
                                    rw [heqj] at heval'
                                    refine ⟨c_in, hlen', hdrop', fun σ4 => ?_, hml'⟩
                                    rw [heval' σ4, heval σ4,
                                      range_foldl_add_succ (denseTerm64 σ4 a) i.toNat,
                                      BitVec.add_mul]
                                    rfl
                        · tactic =>
                            have hz : a[i.toNat]'(by omega) = 0#64 := by assumption
                            refine ⟨c, hclen, hcdrop, fun σ4 => ?_, hml⟩
                            rw [heval σ4, range_foldl_add_succ, BitVec.add_mul]
                            have hterm0 : denseTerm64 σ4 a i.toNat = 0#64 := by
                              unfold denseTerm64
                              rw [d_getD_eq_getElem a 0#64 (by omega), hz]
                              cases denseMono σ4 i.toNat <;> rfl
                            rw [hterm0, BitVec.zero_mul, BitVec.add_zero])
              · tactic =>
                  have heqi : i.toNat = 16 := by bv_omega
                  rw [heqi] at heval
                  exact hQ c ml hclen hcdrop heval hml

end LeanQbe.T.Examples.Arisca.Proofs.Driver
