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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_decode_1`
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

private theorem byteDecode1_getElem (bs : List UInt8) (hl : bs.length = 32) (k j : Nat)
    (hk : k < 32) (hj : j < 8) :
    (byteDecode 1 bs).getD (8 * k + j) 0 = ((bs[k]'(by omega)).toNat / 2 ^ j) % 2 := by
  have hn : mlkemN = 256 := rfl
  unfold byteDecode bytesToBits
  have htk : bs.take (32 * 1) = bs := by rw [show 32 * 1 = bs.length by omega, List.take_length]
  rw [htk]
  let rows : List (List Nat) := bs.map fun b => (List.range 8).map fun t => (b.toNat / 2 ^ t) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 8 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : 8 * k + j < mlkemN), Option.map_some, Option.getD_some,
    List.range_one, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.add_zero, Nat.pow_zero,
    Nat.mul_one, Nat.zero_add]
  change (rows.flatten[8 * k + j]?.getD 0) % 2 = _
  rw [flatten_const_len_getElem? rows 8 (by decide) hrowsL]
  have hd : (8 * k + j) / 8 = k := by omega
  have hm : (8 * k + j) % 8 = j := by omega
  rw [hd, hm]; simp [rows, List.getElem?_eq_getElem (by omega : k < bs.length), hj]

private def dec1Prefix (out0 target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else out0.getD i 0

private theorem dec1Prefix_zero (out0 target : Poly) (hl : out0.length = mlkemN) :
    dec1Prefix out0 target 0 = out0 := by
  unfold dec1Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec1Prefix_full (out0 target : Poly) (hl : target.length = mlkemN) :
    dec1Prefix out0 target mlkemN = target := by
  unfold dec1Prefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem dec1Prefix_step (out0 target : Poly) (k : Nat) (hk : k < mlkemN) :
    (dec1Prefix out0 target k).set k (target.getD k 0) = dec1Prefix out0 target (k + 1) := by
  unfold dec1Prefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

private theorem bv8_bit_extract (b : UInt8) (j : Nat) (_hj : j < 8) :
    BitVec.setWidth 16 (((BitVec.setWidth 32 b.toBitVec).sshiftRight j) &&& (1 : BitVec 32)) =
      BitVec.ofNat 16 ((b.toNat / 2 ^ j) % 2) := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hmsb : (BitVec.setWidth 32 b.toBitVec).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hlt : (BitVec.setWidth 32 b.toBitVec).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  have h1n : (1 : BitVec 32).toNat = 1 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.shiftRight_eq_div_pow, h1n, BitVec.toNat_ofNat, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt (b.toNat / 2 ^ j) (by decide : 0 < 2); omega)]

/-- WP soundness proof for `mlkem_scalar_decode_1` against `mlkemScalarDecode1Spec`. -/
public theorem mlkem_scalar_decode_1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarDecode1Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_decode_1_body xs m Q X := by
  rintro ⟨outPtr, inPtr, ⟨⟩⟩ m Q X ⟨bs, R, hbsL, hm0, hQ⟩
  obtain ⟨out0, hout0L, hm0'⟩ :=
    region512_to_scalar outPtr (R := Eq (bs.At inPtr) ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_scalar_decode_1_body
  dsimp only
  let target := byteDecode 1 bs
  have htargetL : target.length = mlkemN := by simp [target, byteDecode]
  let InvO : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 8 = 0 ∧
    (ScalarMem outPtr (dec1Prefix out0 target i.toNat) ⋆ Eq (bs.At inPtr) ⋆ R) ml
  refine wpRoInd_loop_inv InvO (fun (i, ()) _ => 256 - i.toNat) (fun Jo hJo => ?_)
    (fun Jo (i, ()) ml hIo ihO => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJo (0#64, ()) m ⟨Nat.zero_le _, rfl, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, dec1Prefix_zero out0 target hout0L]
      fperm hm0'⟩
  · rcases hIo with ⟨hile, hmod8, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hkLt : i.toNat / 8 < 32 := by omega
      have h8k : 8 * (i.toNat / 8) = i.toNat := by omega
      have hshr3 : i >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64) =
          BitVec.ofNat 64 (i.toNat / 8) := by
        have h3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
        rw [h3]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : i.toNat / 8 < 2 ^ 64)]
      have hld := load_byte_off_ro ro inPtr bs 32 (i.toNat / 8)
        (ScalarMem outPtr (dec1Prefix out0 target i.toNat) ⋆ R) ml hbsL hkLt (by decide)
        (by fperm hml)
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64])
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hshr3]; exact hld) ?_
      let b := bs[i.toNat / 8]'(by rw [hbsL]; exact hkLt)
      let InvJ : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) mj =>
        j.toNat ≤ 8 ∧
        (ScalarMem outPtr (dec1Prefix out0 target (i.toNat + j.toNat)) ⋆ Eq (bs.At inPtr) ⋆ R) mj
      refine wpRoInd_loop_inv InvJ (fun (j, ()) _ => 8 - j.toNat) (fun Jj hJj => ?_)
        (fun Jj (j, ()) mj hIj ihJ => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJj (0#64, ()) ml ⟨Nat.zero_le _, by simpa using hml⟩
      · rcases hIj with ⟨hjle, hmj⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        by_cases hjlt : j < 8#64
        · obtain ⟨hjLt, hj1Eq, hj1Le, hdecJ⟩ := bv_step_lt hjlt
          have hjLt8 : j.toNat < 8 := hjLt
          have hcj : BitVec.ult j (8 : BitVec 64) = true := by simp [BitVec.ult, hjLt8]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcj] at hf; cases hf)
          have hn : mlkemN = 256 := rfl
          have hijLt : i.toNat + j.toNat < mlkemN := by omega
          have hijMul2 : (i + j) * (2 : BitVec 64) = BitVec.ofNat 64 (2 * (i.toNat + j.toNat)) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : i.toNat + j.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + j.toNat) < 2 ^ 64), Nat.mul_comm]
          have hsh : (BitVec.setWidth 32 j).toNat % 32 = j.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega)]
          have hbit := bv8_bit_extract b j.toNat hjLt8
          have hdec := byteDecode1_getElem bs hbsL (i.toNat / 8) j.toNat hkLt hjLt8
          rw [h8k] at hdec
          have hcurL : (dec1Prefix out0 target (i.toNat + j.toNat)).length = mlkemN := by
            simp [dec1Prefix]
          obtain ⟨hst, hmj'⟩ := store_scalar_at (f := dec1Prefix out0 target (i.toNat + j.toNat))
            (i.toNat + j.toNat) (target.getD (i.toNat + j.toNat) 0)
            (by rw [hcurL]; exact hijLt) (R := Eq (bs.At inPtr) ⋆ R) (by fperm hmj)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hijMul2]; exact hst) ?_
          dsimp only [Arg.val]; rw [hijMul2, hsh, hbit, ← hdec]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hj1_eq : j + BitVec.signExtend 64 (1 : BitVec 32) = j + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hj1_eq]
          rw [dec1Prefix_step out0 target (i.toNat + j.toNat) hijLt] at hmj'
          exact ihJ (j + 1#64, ()) _ hdecJ ⟨hj1Le, by
            rw [hj1Eq, ← Nat.add_assoc]; fperm hmj'⟩
        · have hjEq : j.toNat = 8 := bv_eq_of_le_not_lt hjle hjlt
          have hcj : BitVec.ult j (8 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcj] at ht; cases ht)
            (fun _ => ?_)
          repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          dsimp only [wpRoInd, vals, Arg.val]
          have hi8ToNat : (i + (8 : BitVec 64)).toNat = i.toNat + 8 := by
            have h8n : (8 : BitVec 64).toNat = 8 := rfl
            rw [BitVec.toNat_add, h8n]; exact Nat.mod_eq_of_lt (by omega)
          rw [hjEq] at hmj
          exact ihO (i + (8 : BitVec 64), ()) _ (by dsimp only; rw [hi8ToNat]; omega)
            ⟨by rw [hi8ToNat]; omega, by rw [hi8ToNat]; omega, by rw [hi8ToNat]; exact hmj⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, dec1Prefix_full out0 target htargetL] at hml
      exact hQ ml hml

#assert_std3 mlkem_scalar_decode_1_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
