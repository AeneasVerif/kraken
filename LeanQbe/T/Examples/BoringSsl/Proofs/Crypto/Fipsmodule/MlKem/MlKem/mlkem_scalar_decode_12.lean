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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_decode_12`

Certifies the FIPS 203 §7.2 strict `< 3329` modulus check (`byteDecode12Checked`) in
`mlkem_scalar_decode_12`: returns `1#32` with `ScalarMem outPtr f` iff every decoded 12-bit
coefficient is strictly `< 3329`, and `0#32` with reclaimed `region outPtr 512` otherwise.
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

private def rawDecode12 (bs : List UInt8) : Poly :=
  let bits := bytesToBits bs
  (List.range mlkemN).map fun i =>
    (List.range 12).foldl (fun acc j => acc + bits.getD (12 * i + j) 0 * 2 ^ j) 0

private theorem dec12_bits_even (b0 b1 : Nat) (hb0 : b0 < 256) (_hb1 : b1 < 256) :
    (List.range 12).foldl (fun acc j =>
      acc + (if j < 8 then (b0 / 2 ^ j) % 2 else (b1 / 2 ^ (j - 8)) % 2) * 2 ^ j) 0 =
      b0 + 256 * (b1 % 16) := by
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]; simp; omega

private theorem dec12_bits_odd (b1 b2 : Nat) (hb1 : b1 < 256) (hb2 : b2 < 256) :
    (List.range 12).foldl (fun acc j =>
      acc + (if j < 4 then (b1 / 2 ^ (4 + j)) % 2 else (b2 / 2 ^ (j - 4)) % 2) * 2 ^ j) 0 =
      b1 / 16 + 16 * b2 := by
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]; simp; omega

private theorem rawDecode12_pair (bs : List UInt8) (hl : bs.length = 384) (k : Nat) (hk : k < 128) :
    (rawDecode12 bs).getD (2 * k) 0 =
      (bs[3 * k]'(by omega)).toNat + 256 * ((bs[3 * k + 1]'(by omega)).toNat % 16) ∧
    (rawDecode12 bs).getD (2 * k + 1) 0 =
      (bs[3 * k + 1]'(by omega)).toNat / 16 + 16 * (bs[3 * k + 2]'(by omega)).toNat := by
  have hn : mlkemN = 256 := rfl
  unfold rawDecode12 bytesToBits
  let rows : List (List Nat) := bs.map fun b => (List.range 8).map fun j => (b.toNat / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 8 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hbit : ∀ (idx : Nat) (hidx : idx < 3072),
      rows.flatten.getD idx 0 =
        ((bs[idx / 8]'(by rw [hl]; omega)).toNat / 2 ^ (idx % 8)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 8 (by decide) hrowsL]
    have hlt8 : idx / 8 < bs.length := by rw [hl]; omega
    simp [rows, List.getElem?_eq_getElem hlt8, Nat.mod_lt idx (by decide : 0 < 8)]
  have hcongr : ∀ (base : Nat) (g : Nat → Nat),
      (∀ j < 12, rows.flatten.getD (base + j) 0 = g j) →
      (List.range 12).foldl (fun acc j => acc + rows.flatten.getD (base + j) 0 * 2 ^ j) 0 =
      (List.range 12).foldl (fun acc j => acc + g j * 2 ^ j) 0 := by
    intro base g hg
    have hgo : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 12) →
        js.foldl (fun acc j => acc + rows.flatten.getD (base + j) 0 * 2 ^ j) init =
        js.foldl (fun acc j => acc + g j * 2 ^ j) init := by
      intro js; induction js with
      | nil => intro _ _; rfl
      | cons j rest ih =>
        intro init hall; simp only [List.foldl_cons]
        rw [hg j (hall j (List.mem_cons_self ..))]
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hgo (List.range 12) 0 (fun j hj => by simpa [List.mem_range] using hj)
  constructor
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 12).foldl (fun acc j =>
      acc + rows.flatten.getD (12 * (2 * k) + j) 0 * 2 ^ j) 0 = _
    rw [hcongr (12 * (2 * k))
      (fun j => if j < 8 then ((bs[3 * k]'(by omega)).toNat / 2 ^ j) % 2
        else ((bs[3 * k + 1]'(by omega)).toNat / 2 ^ (j - 8)) % 2)
      (fun j hj => by
        rw [hbit (12 * (2 * k) + j) (by omega)]
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceIte, show (12 * (2 * k) + j) / 8 = 3 * k by omega,
            show (12 * (2 * k) + j) % 8 = j by omega]
        · simp only [hj8, ↓reduceIte, show (12 * (2 * k) + j) / 8 = 3 * k + 1 by omega,
            show (12 * (2 * k) + j) % 8 = j - 8 by omega])]
    exact dec12_bits_even _ _ (bs[3 * k]'(by omega)).toBitVec.isLt
      (bs[3 * k + 1]'(by omega)).toBitVec.isLt
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k + 1 < mlkemN), Option.map_some, Option.getD_some]
    change (List.range 12).foldl
      (fun acc j => acc + rows.flatten.getD (12 * (2 * k + 1) + j) 0 * 2 ^ j) 0 = _
    rw [hcongr (12 * (2 * k + 1))
      (fun j => if j < 4 then ((bs[3 * k + 1]'(by omega)).toNat / 2 ^ (4 + j)) % 2
        else ((bs[3 * k + 2]'(by omega)).toNat / 2 ^ (j - 4)) % 2)
      (fun j hj => by
        rw [hbit (12 * (2 * k + 1) + j) (by omega)]
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte, show (12 * (2 * k + 1) + j) / 8 = 3 * k + 1 by omega,
            show (12 * (2 * k + 1) + j) % 8 = 4 + j by omega]
        · simp only [hj4, ↓reduceIte, show (12 * (2 * k + 1) + j) / 8 = 3 * k + 2 by omega,
            show (12 * (2 * k + 1) + j) % 8 = j - 4 by omega])]
    exact dec12_bits_odd _ _ (bs[3 * k + 1]'(by omega)).toBitVec.isLt
      (bs[3 * k + 2]'(by omega)).toBitVec.isLt

private def dec12Prefix (out0 target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else out0.getD i 0

private theorem dec12Prefix_zero (out0 target : Poly) (hl : out0.length = mlkemN) :
    dec12Prefix out0 target 0 = out0 := by
  unfold dec12Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec12Prefix_full (out0 target : Poly) (hl : target.length = mlkemN) :
    dec12Prefix out0 target mlkemN = target := by
  unfold dec12Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec12Prefix_step2 (out0 target : Poly) (k : Nat) (hk : k + 1 < mlkemN) :
    ((dec12Prefix out0 target k).set k (target.getD k 0)).set (k + 1) (target.getD (k + 1) 0) =
      dec12Prefix out0 target (k + 2) := by
  unfold dec12Prefix; apply List.ext_getElem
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

private theorem bv32_zext16_sshiftRight (v : BitVec 16) (k : Nat) :
    (BitVec.setWidth 32 v).sshiftRight k = BitVec.setWidth 32 v >>> k := by
  have hmsb : (BitVec.setWidth 32 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hv := v.isLt
    have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]

private theorem dec12_bv_pair (b0 b1 b2 : UInt8) :
    BitVec.setWidth 16
      (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) |||
        ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec) &&& (15 : BitVec 32)) <<<
          ((8 : BitVec 32).toNat % 32))) =
      BitVec.ofNat 16 (b0.toNat + 256 * (b1.toNat % 16)) ∧
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)).sshiftRight ((4 :
        BitVec 32).toNat % 32) |||
        (BitVec.setWidth 32 (BitVec.setWidth 16 b2.toBitVec) <<< ((4 : BitVec 32).toNat % 32))) =
      BitVec.ofNat 16 (b1.toNat / 16 + 16 * b2.toNat) := by
  have hsh8 : (8 : BitVec 32).toNat % 32 = 8 := by decide
  have hsh4 : (4 : BitVec 32).toNat % 32 = 4 := by decide
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  rw [bv32_zext16_sshiftRight, hsh8, hsh4]
  have h8 : ∀ (x : UInt8) (j : Nat), x.toBitVec.getLsbD j =
      (decide (j < 8) && decide ((x.toNat / 2 ^ j) % 2 = 1)) := fun x j => by
    by_cases hj : j < 8
    · simp [hj, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, UInt8.toNat_toBitVec]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show (15 : BitVec 32) = BitVec.ofNat 32 15 from rfl]
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
      show k < 32 by omega, show k - 8 < 32 by omega, show k - 8 < 16 by omega,
      h8, Nat.testBit_eq_decide_div_mod_eq]
    have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp; first | omega | (constructor <;> omega))
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      show k < 32 by omega,
      show k - 4 < 32 by omega, show k - 4 < 16 by omega, h8, Nat.testBit_eq_decide_div_mod_eq]
    have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp; first | omega | (constructor <;> omega))

private theorem bv32_or_eq_zero_iff (a b : BitVec 32) :
    (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.1
    · have := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.2
  · rintro ⟨rfl, rfl⟩; decide

/-- WP soundness proof for `mlkem_scalar_decode_12` against `mlkemScalarDecode12Spec`. -/
public theorem mlkem_scalar_decode_12_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGt : Γ.Has "mlkem_ct_gt_u32" mlkemCtGtU32Spec) :
    ∀ xs m Q X, mlkemScalarDecode12Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_decode_12_body xs m Q X := by
  rintro ⟨outPtr, inPtr, ⟨⟩⟩ m Q X ⟨bs, R, hbsL, hm0, hPost⟩
  obtain ⟨out0, hout0L, hm0'⟩ :=
    region512_to_scalar outPtr (R := Eq (bs.At inPtr) ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_scalar_decode_12_body
  dsimp only
  let target := rawDecode12 bs
  have htargetL : target.length = mlkemN := by simp [target, rawDecode12]
  let Inv : Tup Val [i32, i64, i64] → Mem 64 → Prop := fun (bad, off, i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 2 = 0 ∧ off.toNat = 3 * (i.toNat / 2) ∧
    (bad = 0#32 ↔ ∀ j < i.toNat, target.getD j 0 < mlkemQ) ∧
    (ScalarMem outPtr (dec12Prefix out0 target i.toNat) ⋆ Eq (bs.At inPtr) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (_, _, i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (bad, off, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#32, 0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl, rfl,
      ⟨fun _ _ hj => by have : (0#64 : BitVec 64).toNat = 0 := rfl; omega, fun _ => rfl⟩,
      by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, dec12Prefix_zero out0 target hout0L]
         fperm hm0'⟩
  · rcases hI with ⟨hile, heven, hoffEq, hbad, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hkLt : i.toNat / 2 < 128 := by omega
      have h2k : 2 * (i.toNat / 2) = i.toNat := by omega
      have hoff0 : BitVec.ofNat 64 off.toNat = off := by simp
      have hoff1 : BitVec.ofNat 64 (off.toNat + 1) = off + 1#64 := by
        have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_add, h1n,
          Nat.mod_eq_of_lt (by omega : off.toNat + 1 < 2 ^ 64)]
      have hoff2 : BitVec.ofNat 64 (off.toNat + 2) = off + 2#64 := by
        have h2n : (2#64 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_add, h2n,
          Nat.mod_eq_of_lt (by omega : off.toNat + 2 < 2 ^ 64)]
      have hld0 := load_byte_off_ro ro inPtr bs 384 off.toNat
        (ScalarMem outPtr (dec12Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld1 := load_byte_off_ro ro inPtr bs 384 (off.toNat + 1)
        (ScalarMem outPtr (dec12Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      have hld2 := load_byte_off_ro ro inPtr bs 384 (off.toNat + 2)
        (ScalarMem outPtr (dec12Prefix out0 target i.toNat) ⋆ R) ml hbsL (by omega) (by decide)
        (by fperm hml)
      rw [hoff0] at hld0; rw [hoff1] at hld1; rw [hoff2] at hld2
      let b0 := bs[off.toNat]'(by omega)
      let b1 := bs[off.toNat + 1]'(by omega)
      let b2 := bs[off.toNat + 2]'(by omega)
      have hpair := rawDecode12_pair bs hbsL (i.toNat / 2) hkLt
      simp only [h2k, ← hoffEq] at hpair
      have hbv := dec12_bv_pair b0 b1 b2
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := by
        have h1n : (1 : BitVec 64).toNat = 1 := rfl
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_add, h1n, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (i.toNat + 1) * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + 1) < 2 ^ 64), Nat.mul_comm]
      have hn : mlkemN = 256 := rfl
      have hcurL : (dec12Prefix out0 target i.toNat).length = mlkemN := by simp [dec12Prefix]
      obtain ⟨hs0, hm1⟩ := store_scalar_at (f := dec12Prefix out0 target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt)
        (R := Eq (bs.At inPtr) ⋆ R) (by fperm hml)
      obtain ⟨hs1, hm2⟩ := store_scalar_at (i.toNat + 1) (target.getD (i.toNat + 1) 0)
        (by rw [List.length_set, hcurL]; omega) hm1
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
      refine wpRoInd_call_m hGt ?_
      dsimp only [mlkemCtGtU32Spec, vals, Arg.val]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hGt ?_
      dsimp only [mlkemCtGtU32Spec, vals, Arg.val]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [hm2_0, hbv.1, ← hpair.1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [hm2_1, hbv.2, ← hpair.2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi2ToNat : (i + (2 : BitVec 64)).toNat = i.toNat + 2 := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2n]; exact Nat.mod_eq_of_lt (by omega)
      have hoff3ToNat : (off + (3 : BitVec 64)).toNat = off.toNat + 3 := by
        have h3n : (3 : BitVec 64).toNat = 3 := rfl
        rw [BitVec.toNat_add, h3n]; exact Nat.mod_eq_of_lt (by omega)
      rw [dec12Prefix_step2 out0 target i.toNat (by omega)] at hm2
      refine ih (_, off + (3 : BitVec 64), i + (2 : BitVec 64), ()) _
        (by dsimp only; rw [hi2ToNat]; omega)
        ⟨by rw [hi2ToNat]; omega, by rw [hi2ToNat]; omega,
          by rw [hoff3ToNat, hi2ToNat]; omega, ?_, by rw [hi2ToNat]; fperm hm2⟩
      rw [hi2ToNat, bv32_or_eq_zero_iff, bv32_or_eq_zero_iff, hbad]
      have h3329 : (BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32))).toNat = mlkemQ := by
        decide
      have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
      have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
      have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
      have hs0Lt : target.getD i.toNat 0 < 4096 := by
        rw [hpair.1]; dsimp only [b0, b1] at hb0 hb1; omega
      have hs1Lt : target.getD (i.toNat + 1) 0 < 4096 := by
        rw [hpair.2]; dsimp only [b1, b2] at hb1 hb2; omega
      have hs0p1 : (BitVec.setWidth 32 (BitVec.ofNat 16 (target.getD i.toNat 0)) +
          (1 : BitVec 32)).toNat = target.getD i.toNat 0 + 1 := by
        have h1n : (1 : BitVec 32).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1n,
          Nat.mod_eq_of_lt (by omega : target.getD i.toNat 0 < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : target.getD i.toNat 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : target.getD i.toNat 0 + 1 < 2 ^ 32)]
      have hs1p1 : (BitVec.setWidth 32 (BitVec.ofNat 16 (target.getD (i.toNat + 1) 0)) +
          (1 : BitVec 32)).toNat = target.getD (i.toNat + 1) 0 + 1 := by
        have h1n : (1 : BitVec 32).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1n,
          Nat.mod_eq_of_lt (by omega : target.getD (i.toNat + 1) 0 < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : target.getD (i.toNat + 1) 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : target.getD (i.toNat + 1) 0 + 1 < 2 ^ 32)]
      dsimp only [target] at hs0p1 hs1p1
      rw [h3329, hs0p1, hs1p1]
      have hgt0 : (if (rawDecode12 bs).getD i.toNat 0 + 1 > mlkemQ then 1#32 else 0#32) = 0#32 ↔
          target.getD i.toNat 0 < mlkemQ := by
        split
        · exact iff_of_false (by decide) (by dsimp only [target]; omega)
        · exact iff_of_true rfl (by dsimp only [target]; omega)
      have hgt1 :
          (if (rawDecode12 bs).getD (i.toNat + 1) 0 + 1 > mlkemQ then 1#32 else 0#32) = 0#32 ↔
          target.getD (i.toNat + 1) 0 < mlkemQ := by
        split
        · exact iff_of_false (by decide) (by dsimp only [target]; omega)
        · exact iff_of_true rfl (by dsimp only [target]; omega)
      rw [hgt0, hgt1]
      constructor
      · rintro ⟨⟨hall, h0⟩, h1⟩ j hj
        by_cases hj1 : j = i.toNat + 1
        · subst hj1; exact h1
        · by_cases hj0 : j = i.toNat
          · subst hj0; exact h0
          · exact hall j (by omega)
      · intro hall; exact ⟨⟨fun j hj => hall j (by omega), hall i.toNat (by omega)⟩,
          hall (i.toNat + 1) (by omega)⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, dec12Prefix_full out0 target htargetL] at hml
      rw [hiEq] at hbad
      -- Step `return (bad == 0u) ? 1 : 0;`
      let InvRet : Tup Val [i32] → Mem 64 → Prop := fun (rv, ()) mr =>
        mr = ml ∧ rv = (if bad = 0#32 then 1#32 else 0#32)
      refine wpRoInd_group1 (ts := [i32]) InvRet (fun Jr hJr => ?_) (fun _ xs mr hIr => ?_)
      · refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
          exact hp) ?_
        refine mlkem_wp_jnz (fun ht => ?_) (fun hf => ?_)
        · dsimp only [Arg.val] at ht
          have hb0 : bad = 0#32 := of_decide_eq_true ht
          dsimp only [wpRoInd, vals, Arg.val]
          exact hJr (1#32, ()) ml ⟨rfl, by simp [hb0]⟩
        · dsimp only [Arg.val] at hf
          have hbne : bad ≠ 0#32 := of_decide_eq_false hf
          dsimp only [wpRoInd, vals, Arg.val]
          exact hJr (0#32, ()) ml ⟨rfl, by simp [hbne]⟩
      · rcases xs with ⟨rv, ⟨⟩⟩; rcases hIr with ⟨rfl, rfl⟩
        dsimp only [wpRoInd, vals, Arg.val]
        have hall_iff : target.all (· < mlkemQ) = true ↔ ∀ j < 256, target.getD j 0 < mlkemQ := by
          rw [List.all_eq_true]
          constructor
          · intro hall j hj
            have hltL : j < target.length := by rw [htargetL]; exact hj
            have hmem : target[j]'hltL ∈ target := List.getElem_mem hltL
            have hget : target.getD j 0 = target[j]'hltL := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL]
            rw [hget]; exact of_decide_eq_true (hall _ hmem)
          · intro hall x hx
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            have hget : target.getD j 0 = target[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [decide_eq_true_eq, ← hget]
            exact hall j (by have : target.length = 256 := htargetL; omega)
        have hdecEq : byteDecode12Checked bs =
            if target.all (· < mlkemQ) then some target else none := by
          unfold byteDecode12Checked; simp [hbsL, target, rawDecode12]
        rw [hdecEq] at hPost
        by_cases hb0 : bad = 0#32
        · have hall : target.all (· < mlkemQ) = true := hall_iff.mpr (hbad.mp hb0)
          simp only [hb0, ↓reduceIte, hall] at hPost ⊢
          exact hPost mr hml
        · have hnot : ¬ (target.all (· < mlkemQ) = true) := fun h => hb0 (hbad.mpr (hall_iff.mp h))
          have hfalse : target.all (· < mlkemQ) = false := by
            cases hc : target.all (· < mlkemQ)
            · rfl
            · exact False.elim (hnot hc)
          simp only [hb0, ↓reduceIte, hfalse] at hPost ⊢
          have hreg : (region outPtr bsslMlKemScalarBytes ⋆ (Eq (bs.At inPtr) ⋆ R)) mr :=
            sep_mono (fun _ h => scalar_to_region512 htargetL h) (by fperm hml)
          exact hPost mr (by fperm hreg)

#assert_std3 mlkem_scalar_decode_12_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
