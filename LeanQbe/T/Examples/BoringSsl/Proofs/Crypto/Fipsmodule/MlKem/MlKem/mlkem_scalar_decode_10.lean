/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_decode_10`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem flatten_const_len_getElem? {α : Type} (l : List (List α)) (w : Nat) (hw : 0 < w)
    (hlen : ∀ xs ∈ l, xs.length = w) :
    ∀ k, l.flatten[k]? = (l[k / w]?).bind (fun xs => xs[k % w]?) := by
  induction l with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    have hxL : x.length = w := hlen x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y.length = w := fun y hy => hlen y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons]
    by_cases hk : k < w
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_append_right (by omega), hxL, ih hrest (k - w)]
      have hdiv : k / w = (k - w) / w + 1 := by
        have := Nat.div_eq_sub_div hw (by omega : w ≤ k); omega
      have hmod : k % w = (k - w) % w := Nat.mod_eq_sub_mod (by omega : w ≤ k)
      rw [hdiv, hmod]; rfl

private theorem dec10_bits_0 (b0 b1 : Nat) (hb0 : b0 < 256) (_hb1 : b1 < 256) :
    (List.range 10).foldl (fun acc j =>
      acc + (if j < 8 then (b0 / 2 ^ j) % 2 else (b1 / 2 ^ (j - 8)) % 2) * 2 ^ j) 0 =
      b0 + 256 * (b1 % 4) := by
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]; simp; omega

private theorem dec10_bits_1 (b1 b2 : Nat) (hb1 : b1 < 256) (_hb2 : b2 < 256) :
    (List.range 10).foldl (fun acc j =>
      acc + (if j < 6 then (b1 / 2 ^ (2 + j)) % 2 else (b2 / 2 ^ (j - 6)) % 2) * 2 ^ j) 0 =
      b1 / 4 + 64 * (b2 % 16) := by
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]; simp; omega

private theorem dec10_bits_2 (b2 b3 : Nat) (hb2 : b2 < 256) (_hb3 : b3 < 256) :
    (List.range 10).foldl (fun acc j =>
      acc + (if j < 4 then (b2 / 2 ^ (4 + j)) % 2 else (b3 / 2 ^ (j - 4)) % 2) * 2 ^ j) 0 =
      b2 / 16 + 16 * (b3 % 64) := by
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]; simp; omega

private theorem dec10_bits_3 (b3 b4 : Nat) (hb3 : b3 < 256) (hb4 : b4 < 256) :
    (List.range 10).foldl (fun acc j =>
      acc + (if j < 2 then (b3 / 2 ^ (6 + j)) % 2 else (b4 / 2 ^ (j - 2)) % 2) * 2 ^ j) 0 =
      b3 / 64 + 4 * b4 := by
  rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]; simp; omega

private theorem byteDecode10_quad (bs : List UInt8) (hl : bs.length = 320) (k : Nat) (hk : k < 64) :
    (byteDecode 10 bs).getD (4 * k) 0 =
      (bs[5 * k]'(by omega)).toNat + 256 * ((bs[5 * k + 1]'(by omega)).toNat % 4) ∧
    (byteDecode 10 bs).getD (4 * k + 1) 0 =
      (bs[5 * k + 1]'(by omega)).toNat / 4 + 64 * ((bs[5 * k + 2]'(by omega)).toNat % 16) ∧
    (byteDecode 10 bs).getD (4 * k + 2) 0 =
      (bs[5 * k + 2]'(by omega)).toNat / 16 + 16 * ((bs[5 * k + 3]'(by omega)).toNat % 64) ∧
    (byteDecode 10 bs).getD (4 * k + 3) 0 =
      (bs[5 * k + 3]'(by omega)).toNat / 64 + 4 * (bs[5 * k + 4]'(by omega)).toNat := by
  have hn : mlkemN = 256 := rfl
  unfold byteDecode bytesToBits
  have htk : bs.take (32 * 10) = bs := by rw [show 32 * 10 = bs.length by omega, List.take_length]
  rw [htk]
  let rows : List (List Nat) := bs.map fun b => (List.range 8).map fun j => (b.toNat / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 8 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hbit : ∀ (idx : Nat) (hidx : idx < 2560),
      rows.flatten.getD idx 0 =
        ((bs[idx / 8]'(by rw [hl]; omega)).toNat / 2 ^ (idx % 8)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 8 (by decide) hrowsL]
    have hlt8 : idx / 8 < bs.length := by rw [hl]; omega
    simp [rows, List.getElem?_eq_getElem hlt8, Nat.mod_lt idx (by decide : 0 < 8)]
  have hcongr : ∀ (base : Nat) (g : Nat → Nat),
      (∀ j < 10, rows.flatten.getD (base + j) 0 = g j) →
      (List.range 10).foldl (fun acc j => acc + rows.flatten.getD (base + j) 0 * 2 ^ j) 0 =
      (List.range 10).foldl (fun acc j => acc + g j * 2 ^ j) 0 := by
    intro base g hg
    have hgo : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 10) →
        js.foldl (fun acc j => acc + rows.flatten.getD (base + j) 0 * 2 ^ j) init =
        js.foldl (fun acc j => acc + g j * 2 ^ j) init := by
      intro js; induction js with
      | nil => intro _ _; rfl
      | cons j rest ih =>
        intro init hall; simp only [List.foldl_cons]
        rw [hg j (hall j (List.mem_cons_self ..))]
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hgo (List.range 10) 0 (fun j hj => by simpa [List.mem_range] using hj)
  have hb0 : (bs[5 * k]'(by omega)).toNat < 256 := (bs[5 * k]'(by omega)).toBitVec.isLt
  have hb1 : (bs[5 * k + 1]'(by omega)).toNat < 256 := (bs[5 * k + 1]'(by omega)).toBitVec.isLt
  have hb2 : (bs[5 * k + 2]'(by omega)).toNat < 256 := (bs[5 * k + 2]'(by omega)).toBitVec.isLt
  have hb3 : (bs[5 * k + 3]'(by omega)).toNat < 256 := (bs[5 * k + 3]'(by omega)).toBitVec.isLt
  have hb4 : (bs[5 * k + 4]'(by omega)).toNat < 256 := (bs[5 * k + 4]'(by omega)).toBitVec.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 4 * k < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 10).foldl (fun acc j => acc + rows.flatten.getD (10 * (4 * k) + j) 0 * 2 ^ j)
      0 % 1024 = _
    rw [hcongr (10 * (4 * k))
      (fun j => if j < 8 then ((bs[5 * k]'(by omega)).toNat / 2 ^ j) % 2
        else ((bs[5 * k + 1]'(by omega)).toNat / 2 ^ (j - 8)) % 2)
      (fun j hj => by
        rw [hbit (10 * (4 * k) + j) (by omega)]
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceIte, show (10 * (4 * k) + j) / 8 = 5 * k by omega,
            show (10 * (4 * k) + j) % 8 = j by omega]
        · simp only [hj8, ↓reduceIte, show (10 * (4 * k) + j) / 8 = 5 * k + 1 by omega,
            show (10 * (4 * k) + j) % 8 = j - 8 by omega])]
    rw [dec10_bits_0 _ _ hb0 hb1]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 4 * k + 1 < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 10).foldl
      (fun acc j => acc + rows.flatten.getD (10 * (4 * k + 1) + j) 0 * 2 ^ j) 0 % 1024 = _
    rw [hcongr (10 * (4 * k + 1))
      (fun j => if j < 6 then ((bs[5 * k + 1]'(by omega)).toNat / 2 ^ (2 + j)) % 2
        else ((bs[5 * k + 2]'(by omega)).toNat / 2 ^ (j - 6)) % 2)
      (fun j hj => by
        rw [hbit (10 * (4 * k + 1) + j) (by omega)]
        by_cases hj6 : j < 6
        · simp only [hj6, ↓reduceIte, show (10 * (4 * k + 1) + j) / 8 = 5 * k + 1 by omega,
            show (10 * (4 * k + 1) + j) % 8 = 2 + j by omega]
        · simp only [hj6, ↓reduceIte, show (10 * (4 * k + 1) + j) / 8 = 5 * k + 2 by omega,
            show (10 * (4 * k + 1) + j) % 8 = j - 6 by omega])]
    rw [dec10_bits_1 _ _ hb1 hb2]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 4 * k + 2 < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 10).foldl
      (fun acc j => acc + rows.flatten.getD (10 * (4 * k + 2) + j) 0 * 2 ^ j) 0 % 1024 = _
    rw [hcongr (10 * (4 * k + 2))
      (fun j => if j < 4 then ((bs[5 * k + 2]'(by omega)).toNat / 2 ^ (4 + j)) % 2
        else ((bs[5 * k + 3]'(by omega)).toNat / 2 ^ (j - 4)) % 2)
      (fun j hj => by
        rw [hbit (10 * (4 * k + 2) + j) (by omega)]
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte, show (10 * (4 * k + 2) + j) / 8 = 5 * k + 2 by omega,
            show (10 * (4 * k + 2) + j) % 8 = 4 + j by omega]
        · simp only [hj4, ↓reduceIte, show (10 * (4 * k + 2) + j) / 8 = 5 * k + 3 by omega,
            show (10 * (4 * k + 2) + j) % 8 = j - 4 by omega])]
    rw [dec10_bits_2 _ _ hb2 hb3]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 4 * k + 3 < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 10).foldl
      (fun acc j => acc + rows.flatten.getD (10 * (4 * k + 3) + j) 0 * 2 ^ j) 0 % 1024 = _
    rw [hcongr (10 * (4 * k + 3))
      (fun j => if j < 2 then ((bs[5 * k + 3]'(by omega)).toNat / 2 ^ (6 + j)) % 2
        else ((bs[5 * k + 4]'(by omega)).toNat / 2 ^ (j - 2)) % 2)
      (fun j hj => by
        rw [hbit (10 * (4 * k + 3) + j) (by omega)]
        by_cases hj2 : j < 2
        · simp only [hj2, ↓reduceIte, show (10 * (4 * k + 3) + j) / 8 = 5 * k + 3 by omega,
            show (10 * (4 * k + 3) + j) % 8 = 6 + j by omega]
        · simp only [hj2, ↓reduceIte, show (10 * (4 * k + 3) + j) / 8 = 5 * k + 4 by omega,
            show (10 * (4 * k + 3) + j) % 8 = j - 2 by omega])]
    rw [dec10_bits_3 _ _ hb3 hb4]; exact Nat.mod_eq_of_lt (by omega)

private def dec10Prefix (out0 target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else out0.getD i 0

private theorem dec10Prefix_zero (out0 target : Poly) (hl : out0.length = mlkemN) :
    dec10Prefix out0 target 0 = out0 := by
  unfold dec10Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec10Prefix_full (out0 target : Poly) (hl : target.length = mlkemN) :
    dec10Prefix out0 target mlkemN = target := by
  unfold dec10Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec10Prefix_step4 (out0 target : Poly) (k : Nat) (hk : k + 3 < mlkemN) :
    ((((dec10Prefix out0 target k).set k (target.getD k 0)).set (k + 1) (target.getD (k + 1) 0)).set
      (k + 2) (target.getD (k + 2) 0)).set (k + 3) (target.getD (k + 3) 0) =
      dec10Prefix out0 target (k + 4) := by
  unfold dec10Prefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases h3 : i = k + 3
    · subst h3; rw [List.getElem_set_self]; simp [show k + 3 < k + 4 by omega]
    · rw [List.getElem_set_ne (Ne.symm h3)]
      by_cases h2 : i = k + 2
      · subst h2; rw [List.getElem_set_self]; simp [show k + 2 < k + 4 by omega]
      · rw [List.getElem_set_ne (Ne.symm h2)]
        by_cases h1' : i = k + 1
        · subst h1'; rw [List.getElem_set_self]; simp [show k + 1 < k + 4 by omega]
        · rw [List.getElem_set_ne (Ne.symm h1')]
          by_cases h0 : i = k
          · subst h0; rw [List.getElem_set_self]; simp [show i < i + 4 by omega]
          · rw [List.getElem_set_ne (Ne.symm h0)]; simp only [List.getElem_map, List.getElem_range]
            by_cases hlt : i < k
            · simp [hlt, show i < k + 4 by omega]
            · simp [hlt, show ¬ (i < k + 4) by omega]

private theorem bv32_zext16_sshiftRight (v : BitVec 16) (k : Nat) :
    (BitVec.setWidth 32 v).sshiftRight k = BitVec.setWidth 32 v >>> k := by
  have hmsb : (BitVec.setWidth 32 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hv := v.isLt
    have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]

private theorem dec10_bv_mix (a b : UInt8) (shR mask shL : Nat)
    (hcase : (shR = 0 ∧ mask = 3 ∧ shL = 8) ∨ (shR = 2 ∧ mask = 15 ∧ shL = 6) ∨
      (shR = 4 ∧ mask = 63 ∧ shL = 4) ∨ (shR = 6 ∧ mask = 255 ∧ shL = 2)) :
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 a.toBitVec)).sshiftRight
        ((BitVec.ofNat 32 shR).toNat % 32) |||
        ((BitVec.setWidth 32 (BitVec.setWidth 16 b.toBitVec) &&& BitVec.ofNat 32 mask) <<<
          ((BitVec.ofNat 32 shL).toNat % 32))) =
      BitVec.ofNat 16 (a.toNat / 2 ^ shR + 2 ^ shL * (b.toNat % (mask + 1))) := by
  rw [bv32_zext16_sshiftRight]
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h8 : ∀ (x : UInt8) (j : Nat), x.toBitVec.getLsbD j =
      (decide (j < 8) && decide ((x.toNat / 2 ^ j) % 2 = 1)) := fun x j => by
    by_cases hj : j < 8
    · simp [hj, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, UInt8.toNat_toBitVec]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ofNat, show k < 32 by omega, h8, Nat.testBit_eq_decide_div_mod_eq]
    have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp;
        first | omega | (constructor <;> omega)))

private theorem bv64_add_mul2 (i : BitVec 64) (d : Nat) (hi : i.toNat < 256) (hd : d ≤ 3) :
    (i + BitVec.ofNat 64 d) * (2 : BitVec 64) = BitVec.ofNat 64 (2 * (i.toNat + d)) := by
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2n,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i.toNat + d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (i.toNat + d) * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + d) < 2 ^ 64), Nat.mul_comm]

/-- WP soundness proof for `mlkem_scalar_decode_10` against `mlkemScalarDecode10Spec`. -/
public theorem mlkem_scalar_decode_10_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarDecode10Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_decode_10_body xs m Q X := by
  rintro ⟨outPtr, inPtr, ⟨⟩⟩ m Q X ⟨bs, R, hbsL, hm0, hQ⟩
  obtain ⟨out0, hout0L, hm0'⟩ :=
    region512_to_scalar outPtr (R := Eq (bs.At inPtr) ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_scalar_decode_10_body
  dsimp only
  let target := byteDecode 10 bs
  have htargetL : target.length = mlkemN := by simp [target, byteDecode]
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (off, i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 4 = 0 ∧ off.toNat = 5 * (i.toNat / 4) ∧
    (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ Eq (bs.At inPtr) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (off, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl, rfl, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, dec10Prefix_zero out0 target hout0L]
      fperm hm0'⟩
  · rcases hI with ⟨hile, hmod4, hoffEq, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hkLt : i.toNat / 4 < 64 := by omega
      have h4k : 4 * (i.toNat / 4) = i.toNat := by omega
      have hoffAdd : ∀ d : Nat, d ≤ 4 → BitVec.ofNat 64 (off.toNat + d) = off + BitVec.ofNat 64 d :=
        fun d hd => by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off.toNat + d < 2 ^ 64)]
      have hld0 := load_byte_off_ro ro inPtr bs 320 off.toNat
        (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld1 := load_byte_off_ro ro inPtr bs 320 (off.toNat + 1)
        (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld2 := load_byte_off_ro ro inPtr bs 320 (off.toNat + 2)
        (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld3 := load_byte_off_ro ro inPtr bs 320 (off.toNat + 3)
        (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld4 := load_byte_off_ro ro inPtr bs 320 (off.toNat + 4)
        (ScalarMem outPtr (dec10Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      rw [show BitVec.ofNat 64 off.toNat = off by simp] at hld0
      rw [hoffAdd 1 (by decide)] at hld1
      rw [hoffAdd 2 (by decide)] at hld2
      rw [hoffAdd 3 (by decide)] at hld3
      rw [hoffAdd 4 (by decide)] at hld4
      let b0 := bs[off.toNat]'(by omega); let b1 := bs[off.toNat + 1]'(by omega)
      let b2 := bs[off.toNat + 2]'(by omega); let b3 := bs[off.toNat + 3]'(by omega)
      let b4 := bs[off.toNat + 4]'(by omega)
      have hq := byteDecode10_quad bs hbsL (i.toNat / 4) hkLt
      simp only [h4k, ← hoffEq] at hq
      have hbv0 : BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) |||
          ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec) &&& (3 : BitVec 32)) <<<
            ((8 : BitVec 32).toNat % 32))) = BitVec.ofNat 16 (target.getD i.toNat 0) := by
        have h := dec10_bv_mix b0 b1 0 3 8 (Or.inl ⟨rfl, rfl, rfl⟩)
        rw [bv32_zext16_sshiftRight] at h
        rw [show target.getD i.toNat 0 = b0.toNat + 256 * (b1.toNat % 4) from hq.1]
        simpa using h
      have hbv1 : BitVec.setWidth 16
          ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)).sshiftRight ((2 :
            BitVec 32).toNat % 32) |||
            ((BitVec.setWidth 32 (BitVec.setWidth 16 b2.toBitVec) &&& (15 : BitVec 32)) <<<
              ((6 : BitVec 32).toNat % 32))) = BitVec.ofNat 16 (target.getD (i.toNat + 1) 0) := by
        have h := dec10_bv_mix b1 b2 2 15 6 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        rw [show target.getD (i.toNat + 1) 0 = b1.toNat / 4 + 64 * (b2.toNat % 16) from hq.2.1]
        exact h
      have hbv2 : BitVec.setWidth 16
          ((BitVec.setWidth 32 (BitVec.setWidth 16 b2.toBitVec)).sshiftRight ((4 :
            BitVec 32).toNat % 32) |||
            ((BitVec.setWidth 32 (BitVec.setWidth 16 b3.toBitVec) &&& (63 : BitVec 32)) <<<
              ((4 : BitVec 32).toNat % 32))) = BitVec.ofNat 16 (target.getD (i.toNat + 2) 0) := by
        have h := dec10_bv_mix b2 b3 4 63 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        rw [show target.getD (i.toNat + 2) 0 = b2.toNat / 16 + 16 * (b3.toNat % 64) from hq.2.2.1]
        exact h
      have hbv3 : BitVec.setWidth 16
          ((BitVec.setWidth 32 (BitVec.setWidth 16 b3.toBitVec)).sshiftRight ((6 :
            BitVec 32).toNat % 32) |||
            (BitVec.setWidth 32 (BitVec.setWidth 16 b4.toBitVec) <<< ((2 :
              BitVec 32).toNat % 32))) =
          BitVec.ofNat 16 (target.getD (i.toNat + 3) 0) := by
        have h := dec10_bv_mix b3 b4 6 255 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        have hb4 : b4.toNat < 256 := b4.toBitVec.isLt
        have hand : BitVec.setWidth 32 (BitVec.setWidth 16 b4.toBitVec) &&& BitVec.ofNat 32 255 =
            BitVec.setWidth 32 (BitVec.setWidth 16 b4.toBitVec) := by
          apply BitVec.eq_of_toNat_eq
          have h255 : (BitVec.ofNat 32 255).toNat = 255 := by decide
          rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h255,
            UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b4.toNat < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : b4.toNat < 2 ^ 32),
            show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            Nat.mod_eq_of_lt hb4]
        rw [hand, show b4.toNat % (255 + 1) = b4.toNat from Nat.mod_eq_of_lt hb4] at h
        rw [show target.getD (i.toNat + 3) 0 = b3.toNat / 64 + 4 * b4.toNat from hq.2.2.2]
        exact h
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        simpa [BitVec.add_zero] using bv64_add_mul2 i 0 hiLt (by decide)
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := bv64_add_mul2 i 1 hiLt (by decide)
      have hm2_2 : (i + (2 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 2)) := bv64_add_mul2 i 2 hiLt (by decide)
      have hm2_3 : (i + (3 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 3)) := bv64_add_mul2 i 3 hiLt (by decide)
      have hn : mlkemN = 256 := rfl
      have hcurL : (dec10Prefix out0 target i.toNat).length = mlkemN := by simp [dec10Prefix]
      obtain ⟨hs0, hm1⟩ := store_scalar_at (f := dec10Prefix out0 target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt)
        (R := Eq (bs.At inPtr) ⋆ R) (by fperm hml)
      obtain ⟨hs1, hm2⟩ := store_scalar_at (i.toNat + 1) (target.getD (i.toNat + 1) 0)
        (by rw [List.length_set, hcurL]; omega) hm1
      obtain ⟨hs2, hm3⟩ := store_scalar_at (i.toNat + 2) (target.getD (i.toNat + 2) 0)
        (by rw [List.length_set, List.length_set, hcurL]; omega) hm2
      obtain ⟨hs3, hm4⟩ := store_scalar_at (i.toNat + 3) (target.getD (i.toNat + 3) 0)
        (by rw [List.length_set, List.length_set, List.length_set, hcurL]; omega) hm3
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hld0 ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hld1 ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hld2 ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hld3 ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load hld4 ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [hm2_0, hbv0]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [hm2_1, hbv1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_2]; exact hs2) ?_
      dsimp only [Arg.val]; rw [hm2_2, hbv2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_3]; exact hs3) ?_
      dsimp only [Arg.val]; rw [hm2_3, hbv3]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi4ToNat : (i + (4 : BitVec 64)).toNat = i.toNat + 4 := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        rw [BitVec.toNat_add, h4n]; exact Nat.mod_eq_of_lt (by omega)
      have hoff5ToNat : (off + (5 : BitVec 64)).toNat = off.toNat + 5 := by
        have h5n : (5 : BitVec 64).toNat = 5 := rfl
        rw [BitVec.toNat_add, h5n]; exact Nat.mod_eq_of_lt (by omega)
      rw [dec10Prefix_step4 out0 target i.toNat (by omega)] at hm4
      exact ih (off + (5 : BitVec 64), i + (4 : BitVec 64), ()) _
        (by dsimp only; rw [hi4ToNat]; omega)
        ⟨by rw [hi4ToNat]; omega, by rw [hi4ToNat]; omega,
          by rw [hoff5ToNat, hi4ToNat]; omega, by rw [hi4ToNat]; fperm hm4⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, dec10Prefix_full out0 target htargetL] at hml
      exact hQ ml hml

#assert_std3 mlkem_scalar_decode_10_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
