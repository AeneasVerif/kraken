/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared FrameCalc Helpers for `Proofs.Gates` (`Proofs.Gates.Basic`)

Pure BitVec / `List` / `ScrFrame` / `LitMarkClear` helpers shared across
`Proofs/Gates/*.lean` (`0` `Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure BitVec, Nat, and List Helpers -/

public theorem getElem_congr {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  simp only [h]

public theorem zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_xor1_lt {nv : Nat} (l : BitVec 32) (hl : l.toNat < 2 * nv) :
    (l ^^^ 1#32).toNat = l.toNat ^^^ 1 ∧ (l ^^^ 1#32).toNat < 2 * nv := by
  have hx : (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := BitVec.toNat_xor l 1#32
  have hd := nat_xor1_div2 l.toNat
  exact ⟨hx, by rw [hx]; omega⟩

public theorem u32_and7fff_self (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    (j &&& 0x7FFFFFFF#32).toNat = j.toNat := by
  rw [BitVec.toNat_and]
  change j.toNat &&& (2 ^ 31 - 1) = j.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj]

private theorem u32_and7fff_or8000 (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = j := by
  rw [BitVec.and_or_distrib_right,
    show (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 from rfl, BitVec.or_zero]
  exact BitVec.eq_of_toNat_eq (u32_and7fff_self j hj)

public theorem u32_and7fff_or8000_toNat (j : BitVec 32) (hj : j.toNat < 2 ^ 31) :
    ((j ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = j.toNat :=
  congrArg BitVec.toNat (u32_and7fff_or8000 j hj)

/-! ## 2. `ScrFrame` & `LitMarkClear` Helpers -/

public theorem scrFrame_refl (scr : List (BitVec 32)) (lo hi : Nat) :
    ScrFrame scr scr lo hi :=
  ⟨rfl, fun _ _ _ => rfl⟩

public theorem scrFrame_trans {scr0 scr1 scr2 : List (BitVec 32)} {lo hi : Nat}
    (h01 : ScrFrame scr0 scr1 lo hi) (h12 : ScrFrame scr1 scr2 lo hi) :
    ScrFrame scr0 scr2 lo hi :=
  ⟨h12.1.trans h01.1, fun i hi_len hor =>
    (h12.2 i (h01.1.symm ▸ hi_len) hor).trans (h01.2 i hi_len hor)⟩

public theorem scrFrame_set {scr : List (BitVec 32)} {idx lo hi : Nat} {v : BitVec 32}
    (hlo : lo ≤ idx) (hhi : idx < hi) :
    ScrFrame scr (scr.set idx v) lo hi :=
  ⟨List.length_set, fun i _ hor => List.getElem?_set_ne (by omega)⟩

public theorem lm_set_at {lm : List (BitVec 8)} {l : Nat} {v : BitVec 8} {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y) (hnew : P l) :
    ∀ y < (lm.set l v).length, (lm.set l v)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  rw [List.length_set] at hy
  by_cases hyl : y = l
  · subst hyl; exact hnew
  · rw [List.getElem?_set_ne (Ne.symm hyl)] at hnz; exact hprev y hy hnz

public theorem lm_clear_step {lm : List (BitVec 8)} {l : Nat} {P : Nat → Prop}
    (hlm : l < lm.length)
    (hprev : ∀ x < lm.length, lm[x]?.getD 0#8 ≠ 0#8 → x = l ∨ P x) :
    ∀ x < (lm.set l 0#8).length, (lm.set l 0#8)[x]?.getD 0#8 ≠ 0#8 → P x := by
  intro x hx hnz
  rw [List.length_set] at hx
  by_cases hxl : x = l
  · subst hxl; simp [List.getElem?_set_self hlm] at hnz
  · rw [List.getElem?_set_ne (Ne.symm hxl)] at hnz
    exact (hprev x hx hnz).resolve_left hxl

end LeanQbe.T.Examples.Kissat.Proofs.Gates
