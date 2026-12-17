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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_encode_1`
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

private def enc1ByteAcc (f : Poly) (base k : Nat) : Nat :=
  (List.range k).foldl (fun acc j => acc + (f.getD (base + j) 0 % 2) * 2 ^ j) 0

private theorem enc1ByteAcc_lt (f : Poly) (base : Nat) :
    ∀ k, enc1ByteAcc f base k < 2 ^ k
  | 0 => by simp [enc1ByteAcc]
  | k + 1 => by
    unfold enc1ByteAcc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := enc1ByteAcc_lt f base k
    have hm : f.getD (base + k) 0 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hmul : f.getD (base + k) 0 % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    unfold enc1ByteAcc at ih; omega

private theorem enc1ByteAcc_step_bv8 (acc b j : Nat) (hacc : acc < 2 ^ j) (hb : b < 2) (hj :
  j < 8) :
    BitVec.setWidth 8
      (BitVec.setWidth 32 (BitVec.ofNat 8 acc) |||
        ((BitVec.setWidth 32 (BitVec.ofNat 16 b) &&& (1 : BitVec 32)) <<<
          ((BitVec.ofNat 64 j).toNat % 32))) =
      BitVec.ofNat 8 (acc + b * 2 ^ j) := by
  have hpow : 2 ^ j < 256 := by
    have : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsh : (BitVec.ofNat 64 j).toNat % 32 = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, show k < 32 by omega]
  by_cases hkj : k < j
  · have hnk : ¬ (j ≤ k) := by omega
    have h1 : (acc + b * 2 ^ j).testBit k = acc.testBit k := by
      have hdiv : (acc + b * 2 ^ j) / 2 ^ k = acc / 2 ^ k + b * 2 ^ (j - k) := by
        have hp : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ k), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      have hev : (b * 2 ^ (j - k)) % 2 = 0 := by
        have hpos : 1 ≤ j - k := by omega
        have hp : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
          rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc, Nat.mul_mod_right]
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.add_mod, hev, Nat.add_zero,
        Nat.mod_mod]
    simp [hnk, h1]
  · by_cases heq : k = j
    · subst heq
      have hacc0 : acc.testBit k = false := Nat.testBit_lt_two_pow hacc
      have h1 : (acc + b * 2 ^ k).testBit k = b.testBit 0 := by
        simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
        rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hacc, Nat.zero_add]
      simp [hacc0, h1]
    · have hgt : j < k := by omega
      have hacc0 : acc.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_trans hacc (Nat.pow_lt_pow_right (by decide) hgt))
      have hb0 : (acc + b * 2 ^ j).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        have h2 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        have hmul : b * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
        omega
      simp [hacc0, hb0, show j ≤ k by omega]; omega

private theorem byteEncode1_eq_bytes (f : Poly) :
    byteEncode 1 f = (List.range 32).map fun k => UInt8.ofNat (enc1ByteAcc f (8 * k) 8) := by
  unfold byteEncode bitsToBytes
  have hflat : ((List.range mlkemN).map fun i =>
      (List.range 1).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten =
      (List.range mlkemN).map fun i => f.getD i 0 % 2 := by
    have hgo : ∀ l : List Nat, (l.map fun i => [f.getD i 0 % 2]).flatten =
        l.map fun i => f.getD i 0 % 2 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, List.flatten_cons, List.singleton_append, List.map_cons, ih]
    simpa [List.range_one] using hgo (List.range mlkemN)
  dsimp only
  rw [hflat, List.length_map, List.length_range, show mlkemN / 8 = 32 from rfl]
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    congr 1; unfold enc1ByteAcc
    have hcongr : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 8) →
        js.foldl (fun acc j =>
          acc + (((List.range mlkemN).map fun i => f.getD i 0 % 2).getD (8 * k + j) 0 % 2) *
            2 ^ j) init =
        js.foldl (fun acc j => acc + (f.getD (8 * k + j) 0 % 2) * 2 ^ j) init := by
      intro js; induction js with
      | nil => intro _ _; rfl
      | cons j rest ih =>
        intro init hall; simp only [List.foldl_cons]
        have hj := hall j (List.mem_cons_self ..)
        have hn : mlkemN = 256 := rfl
        have hstep : ((List.range mlkemN).map fun i => f.getD i 0 % 2).getD (8 * k + j) 0 % 2 =
            f.getD (8 * k + j) 0 % 2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega : 8 * k + j < mlkemN)]
          simp
        rw [hstep]
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hcongr (List.range 8) 0 (fun j hj => by simpa [List.mem_range] using hj)

/-- WP soundness proof for `mlkem_scalar_encode_1` against `mlkemScalarEncode1Spec`. -/
public theorem mlkem_scalar_encode_1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarEncode1Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_encode_1_body xs m Q X := by
  rintro ⟨outPtr, sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfB, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_encode_1_body
  dsimp only
  let outBs := (List.range 32).map fun k => UInt8.ofNat (enc1ByteAcc f (8 * k) 8)
  have houtL : outBs.length = 32 := by simp [outBs]
  let InvO : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 8 = 0 ∧
    (Eq ((outBs.take (i.toNat / 8)).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) (32 - i.toNat / 8) ⋆
      ScalarMem sPtr f ⋆ R) ml
  refine wpRoInd_loop_inv InvO (fun (i, ()) _ => 256 - i.toNat) (fun Jo hJo => ?_)
    (fun Jo (i, ()) ml hIo ihO => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJo (0#64, ()) m ⟨Nat.zero_le _, rfl, ?_⟩
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_div, List.take_zero,
      list_At_nil_eq_empty, BitVec.add_zero, Nat.sub_zero]
    have hemp : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; exact hm0
  · rcases hIo with ⟨hile, hmod8, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      -- Inner loop j = 0..8 accumulating 8 bits into byte b
      let InvJ : Tup Val [i8, i64] → Mem 64 → Prop := fun (b, j, ()) mj =>
        mj = ml ∧ j.toNat ≤ 8 ∧ b = BitVec.ofNat 8 (enc1ByteAcc f i.toNat j.toNat)
      refine wpRoInd_loop_inv InvJ (fun (_, j, ()) _ => 8 - j.toNat) (fun Jj hJj => ?_)
        (fun Jj (b, j, ()) mj hIj ihJ => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJj (0#8, 0#64, ()) ml ⟨rfl, Nat.zero_le _, rfl⟩
      · rcases hIj with ⟨rfl, hjle, rfl⟩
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
          have hld := load_scalar_at ro (i.toNat + j.toNat) (by rw [hfB.1]; exact hijLt)
            (by fperm hml)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hijMul2]; exact hld) ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hj1_eq : j + BitVec.signExtend 64 (1 : BitVec 32) = j + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hj1_eq]
          refine ihJ (_, j + 1#64, ()) mj hdecJ ⟨rfl, hj1Le, ?_⟩
          rw [hj1Eq]
          have hstep : enc1ByteAcc f i.toNat (j.toNat + 1) =
              enc1ByteAcc f i.toNat j.toNat + (f.getD (i.toNat + j.toNat) 0 % 2) * 2 ^ j.toNat := by
            unfold enc1ByteAcc; rw [List.range_succ, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
          rw [hstep, Nat.mod_eq_of_lt (hfB.2 _ hijLt)]
          have hjOf : BitVec.ofNat 64 j.toNat = j := by simp
          have hpack := enc1ByteAcc_step_bv8 (enc1ByteAcc f i.toNat j.toNat)
            (f.getD (i.toNat + j.toNat) 0) j.toNat (enc1ByteAcc_lt f i.toNat j.toNat)
            (hfB.2 _ hijLt) hjLt8
          have hjTrunc : (BitVec.setWidth 32 j).toNat % 32 = (BitVec.ofNat 64 j.toNat).toNat % 32 :=
            by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64)]
          rw [hjTrunc]; exact hpack
        · have hjEq : j.toNat = 8 := bv_eq_of_le_not_lt hjle hjlt
          have hcj : BitVec.ult j (8 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcj] at ht; cases ht)
            (fun _ => ?_)
          rw [hjEq]
          have hkLt : i.toNat / 8 < 32 := by omega
          have h8k : 8 * (i.toNat / 8) = i.toNat := by omega
          have hshr3 : i >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64) =
              BitVec.ofNat 64 (i.toNat / 8) := by
            have h3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
            rw [h3]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
              Nat.mod_eq_of_lt (by omega : i.toNat / 8 < 2 ^ 64)]
          have hregSp : region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) (32 - i.toNat / 8) =
              (region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) 1 ⋆
                region (outPtr + BitVec.ofNat 64 (i.toNat / 8 + 1)) (32 - (i.toNat / 8 + 1))) := by
            have h1 : 32 - i.toNat / 8 = 1 + (32 - (i.toNat / 8 + 1)) := by omega
            calc region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) (32 - i.toNat / 8)
                = region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) (1 + (32 - (i.toNat / 8 + 1))) :=
                  by
                  rw [h1]
              _ = (region (outPtr + BitVec.ofNat 64 (i.toNat / 8)) 1 ⋆
                    region (outPtr + BitVec.ofNat 64 (i.toNat / 8 + 1)) (32 - (i.toNat / 8 + 1))) :=
                      by
                  rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [hregSp] at hml
          obtain ⟨b0, hml_cell⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
            region_to_cell_bits (a := outPtr + BitVec.ofNat 64 (i.toNat / 8)) (b := 1) h)
            (by fperm hml))
          let outByte := UInt8.ofNat (enc1ByteAcc f i.toNat 8)
          have hbvEq : BitVec.ofNat 8 (enc1ByteAcc f i.toNat 8) = outByte.toBitVec := rfl
          obtain ⟨hst, hml'⟩ := store_cell (t := i8) outByte.toBitVec (by decide) hml_cell
          repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hshr3]; exact hst) ?_
          dsimp only [Arg.val]; rw [hshr3, hbvEq]
          repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          dsimp only [wpRoInd, vals, Arg.val]
          have hi8ToNat : (i + (8 : BitVec 64)).toNat = i.toNat + 8 := by
            have h8n : (8 : BitVec 64).toNat = 8 := rfl
            rw [BitVec.toNat_add, h8n]; exact Nat.mod_eq_of_lt (by omega)
          have hcellEq : cell (t := i8) (outPtr + BitVec.ofNat 64 (i.toNat / 8)) outByte.toBitVec =
              Eq ([outByte].At (outPtr + BitVec.ofNat 64 (i.toNat / 8))) :=
            (byte_At_eq_cell_i8 _ _).symm
          rw [hcellEq] at hml'
          have htkNext : outBs.take (i.toNat / 8 + 1) = outBs.take (i.toNat / 8) ++ [outByte] := by
            rw [List.take_succ_eq_append_getElem (by rw [houtL]; exact hkLt)]
            congr 2; simp [outBs, outByte, h8k]
          have hat := Mem.At_append_sep (outBs.take (i.toNat / 8)) [outByte] outPtr
            (by simp [houtL]; omega)
          rw [List.length_take, houtL, Nat.min_eq_left (by omega)] at hat
          have hml'' : ((Eq ((outBs.take (i.toNat / 8)).At outPtr) ⋆
              Eq ([outByte].At (outPtr + BitVec.ofNat 64 (i.toNat / 8)))) ⋆
              (region (outPtr + BitVec.ofNat 64 (i.toNat / 8 + 1)) (32 - (i.toNat / 8 + 1)) ⋆
                ScalarMem sPtr f ⋆ R))
              (storeMem mj i8 (outPtr + BitVec.ofNat 64 (i.toNat / 8)) outByte.toBitVec) := by
            fperm hml'
          rw [← hat, ← htkNext] at hml''
          refine ihO (i + (8 : BitVec 64), ()) _ (by dsimp only; rw [hi8ToNat]; omega)
            ⟨by rw [hi8ToNat]; omega, by rw [hi8ToNat]; omega, ?_⟩
          rw [hi8ToNat, show (i.toNat + 8) / 8 = i.toNat / 8 + 1 by omega]; fperm hml''
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) / 8 = 32 from rfl, Nat.sub_self, region_zero,
        ← houtL, List.take_length,
        show outBs = byteEncode 1 f from (byteEncode1_eq_bytes f).symm] at hml
      exact hQ ml (by fperm hml)

#assert_std3 mlkem_scalar_encode_1_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
