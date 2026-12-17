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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_decode_4`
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

private theorem nibble_lo_hi_bits (b : UInt8) :
    ((List.range 4).foldl (fun acc j => acc + ((b.toNat / 2 ^ j) % 2) * 2 ^ j) 0 = b.toNat % 16) ∧
    ((List.range 4).foldl (fun acc j => acc + ((b.toNat / 2 ^ (j + 4)) % 2) * 2 ^ j) 0 =
      b.toNat / 16) := by
  have h : ∀ n : Fin 256,
      ((List.range 4).foldl (fun acc j => acc + ((n.val / 2 ^ j) % 2) * 2 ^ j) 0 = n.val % 16) ∧
      ((List.range 4).foldl (fun acc j => acc + ((n.val / 2 ^ (j + 4)) % 2) * 2 ^ j) 0 =
        n.val / 16) := by decide +kernel
  exact h ⟨b.toNat, b.toBitVec.isLt⟩

private theorem byteDecode4_getElem (bs : List UInt8) (hl : bs.length =
  128) (k : Nat) (hk : k < 128) :
    (byteDecode 4 bs).getD (2 * k) 0 = (bs[k]'(by omega)).toNat % 16 ∧
    (byteDecode 4 bs).getD (2 * k + 1) 0 = (bs[k]'(by omega)).toNat / 16 := by
  have hn : mlkemN = 256 := rfl
  unfold byteDecode bytesToBits
  have htk : bs.take (32 * 4) = bs := by rw [show 32 * 4 = bs.length by omega, List.take_length]
  rw [htk]
  let rows : List (List Nat) := bs.map fun b => (List.range 8).map fun j => (b.toNat / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 8 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hgetBit : ∀ (idx : Nat) (hidx : idx < 1024),
      rows.flatten.getD idx 0 =
        ((bs[idx / 8]'(by rw [hl]; omega)).toNat / 2 ^ (idx % 8)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 8 (by decide) hrowsL]
    have hlt8 : idx / 8 < bs.length := by rw [hl]; omega
    simp [rows, List.getElem?_eq_getElem hlt8, Nat.mod_lt idx (by decide : 0 < 8)]
  have hbLt : (bs[k]'(by omega)).toNat < 256 := (bs[k]'(by omega)).toBitVec.isLt
  constructor
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k < mlkemN), Option.map_some, Option.getD_some]
    have hfold : (List.range 4).foldl
        (fun acc j => acc + rows.flatten.getD (4 * (2 * k) + j) 0 * 2 ^ j) 0 =
        (List.range 4).foldl (fun acc j => acc + (((bs[k]'(by omega)).toNat / 2 ^ j) % 2) * 2 ^ j)
          0 := by
      have hcongr : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 4) →
          js.foldl (fun acc j => acc + rows.flatten.getD (4 * (2 * k) + j) 0 * 2 ^ j) init =
          js.foldl (fun acc j => acc + (((bs[k]'(by omega)).toNat / 2 ^ j) % 2) * 2 ^ j) init := by
        intro js; induction js with
        | nil => intro _ _; rfl
        | cons j rest ih =>
          intro init hall; simp only [List.foldl_cons]
          have hj4 := hall j (List.mem_cons_self ..)
          simp only [hgetBit (4 * (2 * k) + j) (by omega),
            show (4 * (2 * k) + j) / 8 = k by omega, show (4 * (2 * k) + j) % 8 = j by omega]
          exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact hcongr (List.range 4) 0 (fun j hj => by simpa [List.mem_range] using hj)
    change (List.range 4).foldl (fun acc j => acc + rows.flatten.getD (4 * (2 * k) + j) 0 * 2 ^ j)
      0 % 16 = _
    rw [hfold, (nibble_lo_hi_bits (bs[k]'(by omega))).1]; exact Nat.mod_eq_of_lt (by omega)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k + 1 < mlkemN), Option.map_some, Option.getD_some]
    have hfold : (List.range 4).foldl
        (fun acc j => acc + rows.flatten.getD (4 * (2 * k + 1) + j) 0 * 2 ^ j) 0 =
        (List.range 4).foldl
          (fun acc j => acc + (((bs[k]'(by omega)).toNat / 2 ^ (j + 4)) % 2) * 2 ^ j) 0 := by
      have hcongr : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 4) →
          js.foldl (fun acc j => acc + rows.flatten.getD (4 * (2 * k + 1) + j) 0 * 2 ^ j) init =
          js.foldl (fun acc j => acc + (((bs[k]'(by omega)).toNat / 2 ^ (j + 4)) % 2) * 2 ^ j)
            init := by
        intro js; induction js with
        | nil => intro _ _; rfl
        | cons j rest ih =>
          intro init hall; simp only [List.foldl_cons]
          have hj4 := hall j (List.mem_cons_self ..)
          simp only [hgetBit (4 * (2 * k + 1) + j) (by omega),
            show (4 * (2 * k + 1) + j) / 8 = k by omega,
            show (4 * (2 * k + 1) + j) % 8 = j + 4 by omega]
          exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact hcongr (List.range 4) 0 (fun j hj => by simpa [List.mem_range] using hj)
    change (List.range 4).foldl
      (fun acc j => acc + rows.flatten.getD (4 * (2 * k + 1) + j) 0 * 2 ^ j) 0 % 16 = _
    rw [hfold, (nibble_lo_hi_bits (bs[k]'(by omega))).2]; exact Nat.mod_eq_of_lt (by omega)

private def dec4Prefix (out0 target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else out0.getD i 0

private theorem dec4Prefix_zero (out0 target : Poly) (hl : out0.length = mlkemN) :
    dec4Prefix out0 target 0 = out0 := by
  unfold dec4Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec4Prefix_full (out0 target : Poly) (hl : target.length = mlkemN) :
    dec4Prefix out0 target mlkemN = target := by
  unfold dec4Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec4Prefix_step2 (out0 target : Poly) (k : Nat) (hk : k + 1 < mlkemN) :
    ((dec4Prefix out0 target k).set k (target.getD k 0)).set (k + 1) (target.getD (k + 1) 0) =
      dec4Prefix out0 target (k + 2) := by
  unfold dec4Prefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases h2 : i = k + 1
    · subst h2; rw [List.getElem_set_self]; simp [show k + 1 < k + 2 by omega]
    · rw [List.getElem_set_ne (Ne.symm h2)]
      by_cases h1' : i = k
      · subst h1'; rw [List.getElem_set_self]; simp [show i < i + 2 by omega]
      · rw [List.getElem_set_ne (Ne.symm h1')]; simp only [List.getElem_map, List.getElem_range]
        by_cases hlt : i < k
        · simp [hlt, show i < k + 2 by omega]
        · simp [hlt, show ¬ (i < k + 2) by omega]

private theorem bv8_lo_hi (b : UInt8) :
    BitVec.setWidth 16 (BitVec.setWidth 32 b.toBitVec &&& (15 : BitVec 32)) =
      BitVec.ofNat 16 (b.toNat % 16) ∧
    BitVec.setWidth 16 ((BitVec.setWidth 32 b.toBitVec).sshiftRight ((4 : BitVec 32).toNat % 32)) =
      BitVec.ofNat 16 (b.toNat / 16) := by
  have h : ∀ n : Fin 256,
      BitVec.setWidth 16 (BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec &&& (15 : BitVec 32)) =
        BitVec.ofNat 16 (n.val % 16) ∧
      BitVec.setWidth 16 ((BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec).sshiftRight
        ((4 : BitVec 32).toNat % 32)) = BitVec.ofNat 16 (n.val / 16) := by decide +kernel
  have hb : UInt8.ofNat b.toNat = b := by simp
  simpa [hb] using h ⟨b.toNat, b.toBitVec.isLt⟩

/-- WP soundness proof for `mlkem_scalar_decode_4` against `mlkemScalarDecode4Spec`. -/
public theorem mlkem_scalar_decode_4_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarDecode4Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_decode_4_body xs m Q X := by
  rintro ⟨outPtr, inPtr, ⟨⟩⟩ m Q X ⟨bs, R, hbsL, hm0, hQ⟩
  obtain ⟨out0, hout0L, hm0'⟩ :=
    region512_to_scalar outPtr (R := Eq (bs.At inPtr) ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_scalar_decode_4_body
  dsimp only
  let target := byteDecode 4 bs
  have htargetL : target.length = mlkemN := by simp [target, byteDecode]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 2 = 0 ∧
    (ScalarMem outPtr (dec4Prefix out0 target i.toNat) ⋆ Eq (bs.At inPtr) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, rfl, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, dec4Prefix_zero out0 target hout0L]
      fperm hm0'⟩
  · rcases hI with ⟨hile, heven, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hkLt : i.toNat / 2 < 128 := by omega
      have h2k : 2 * (i.toNat / 2) = i.toNat := by omega
      have hshr1 : i >>> ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) =
          BitVec.ofNat 64 (i.toNat / 2) := by
        have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
        rw [h1]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : i.toNat / 2 < 2 ^ 64)]
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + 1) < 2 ^ 64), Nat.mul_comm]
      have hld := load_byte_off_ro ro inPtr bs 128 (i.toNat / 2)
        (ScalarMem outPtr (dec4Prefix out0 target i.toNat) ⋆ R) ml hbsL hkLt (by decide)
        (by fperm hml)
      let b := bs[i.toNat / 2]'(by rw [hbsL]; exact hkLt)
      have hdec := byteDecode4_getElem bs hbsL (i.toNat / 2) hkLt
      rw [h2k] at hdec
      have hlo := (bv8_lo_hi b).1
      have hhi := (bv8_lo_hi b).2
      have hn : mlkemN = 256 := rfl
      have hcurL : (dec4Prefix out0 target i.toNat).length = mlkemN := by simp [dec4Prefix]
      obtain ⟨hs0, hm1⟩ := store_scalar_at (f := dec4Prefix out0 target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt)
        (R := Eq (bs.At inPtr) ⋆ R) (by fperm hml)
      obtain ⟨hs1, hm2⟩ := store_scalar_at (i.toNat + 1) (target.getD (i.toNat + 1) 0)
        (by rw [List.length_set, hcurL]; omega) hm1
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hshr1]; exact hld) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [hm2_0, hlo, ← hdec.1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [hm2_1, hhi, ← hdec.2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi2ToNat : (i + (2 : BitVec 64)).toNat = i.toNat + 2 := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2n]; exact Nat.mod_eq_of_lt (by omega)
      rw [dec4Prefix_step2 out0 target i.toNat (by omega)] at hm2
      exact ih (i + (2 : BitVec 64), ()) _ (by dsimp only; rw [hi2ToNat]; omega)
        ⟨by rw [hi2ToNat]; omega, by rw [hi2ToNat]; omega, by rw [hi2ToNat]; fperm hm2⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, dec4Prefix_full out0 target htargetL] at hml
      exact hQ ml hml

#assert_std3 mlkem_scalar_decode_4_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
