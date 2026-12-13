/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_daxpy
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_daxpy` (`Arisca.Proofs.Driver.ar_daxpy`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-- WP soundness proof for `ar_daxpy` against `arDaxpySpec`. -/
public theorem ar_daxpy_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arDaxpySpec xs m Q X → Func.wp Γ ar_daxpy_body xs m Q X := by
  rintro ⟨py, k, px, ⟨⟩⟩ m Q X ⟨y0, x, R, hyl0, hxl, hm, hQ⟩
  unfold Func.wp ar_daxpy_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml => ∃ y : List (BitVec 64),
          i.toNat ≤ 16 ∧ y.length = y0.length ∧ y.drop 16 = y0.drop 16 ∧
          (∀ q < i.toNat, y.getD q 0#64 = y0.getD q 0#64 + k * x.getD q 0#64) ∧
          (∀ q, i.toNat ≤ q → y.getD q 0#64 = y0.getD q 0#64) ∧
          (∀ σ4 : Nat → Bool, denseEval64 σ4 y = denseEval64 σ4 y0 +
            k * (List.range i.toNat).foldl (fun acc q => acc + denseTerm64 σ4 x q) 0#64) ∧
          (array64 py y ⋆ array64 px x ⋆ R) ml)
        (fun (i, ()) _ => 16 - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨y0, Nat.zero_le 16, rfl, rfl,
              fun _ hq => absurd hq (Nat.not_lt_zero _), fun _ _ => rfl, fun σ4 => by simp, hm⟩
      · rcases hi with ⟨y, hle, hlen, hdrop, hupd, hrest, heval, hml⟩
        sym =>
          fsteps
          · tactic =>
              have hlt : i.toNat < 16 := by simp only [BitVec.reduceToNat] at hc; exact hc
              bv_omega
          · tactic =>
              have hlt : i.toNat < 16 := by simp only [BitVec.reduceToNat] at hc; exact hc
              have hyl : i.toNat < y.length := by omega
              have hxl' : i.toNat < x.length := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hy_idx : y.getD i.toNat 0#64 = y0.getD i.toNat 0#64 :=
                hrest i.toNat (Nat.le_refl _)
              let v := y0.getD i.toNat 0#64 + k * x.getD i.toNat 0#64
              have hv_eq : v = y[i.toNat]'hyl + k * x[i.toNat]'hxl' := by
                dsimp only [v]
                rw [← d_getD_eq_getElem y 0#64 hyl, ← d_getD_eq_getElem x 0#64 hxl', hy_idx]
              have hupd' : ∀ q < (i + 1).toNat,
                  (y.set i.toNat v).getD q 0#64 = y0.getD q 0#64 + k * x.getD q 0#64 := by
                intro q hq; rw [hi1] at hq
                by_cases hqi : q = i.toNat
                · subst hqi; exact d_getD_set_eq y 0#64 v hyl
                · rw [getD_set_ne y 0#64 v hqi]; exact hupd q (by omega)
              have hrest' : ∀ q, (i + 1).toNat ≤ q →
                  (y.set i.toNat v).getD q 0#64 = y0.getD q 0#64 := by
                intro q hq; rw [hi1] at hq
                rw [getD_set_ne y 0#64 v (by omega)]; exact hrest q (by omega)
              have heval' : ∀ σ4 : Nat → Bool, denseEval64 σ4 (y.set i.toNat v) =
                  denseEval64 σ4 y0 + k * (List.range (i + 1).toNat).foldl
                    (fun acc q => acc + denseTerm64 σ4 x q) 0#64 := by
                intro σ4
                rw [show y.set i.toNat v =
                    y.set i.toNat (y.getD i.toNat 0#64 + k * x.getD i.toNat 0#64) by rw [hy_idx],
                  denseEval64_set_add σ4 y hlt (by omega), heval σ4, hi1, range_foldl_add_succ]
                unfold denseTerm64
                cases denseMono σ4 i.toNat <;> simp [BitVec.mul_add, BitVec.add_assoc]
              refine ⟨y.set i.toNat v, by bv_omega, by simp [hlen],
                by rw [List.drop_set_of_lt hlt, hdrop], hupd', hrest', heval', ?_⟩
              rw [hv_eq]
              framecalc
          · tactic =>
              have heq : i.toNat = 16 := by bv_omega
              rw [heq] at hupd heval
              exact hQ y ml hlen hdrop hupd heval hml

end LeanQbe.T.Examples.Arisca.Proofs.Driver
