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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_encode_4`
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

private theorem nibble_bits_pack (a b : Nat) (ha : a < 16) (hb : b < 16) :
    (List.range 8).foldl
      (fun acc j =>
        acc + ((if j < 4 then (a / 2 ^ j) % 2 else (b / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j) 0 =
      a + 16 * b := by
  have h : ∀ (x y : Fin 16),
      (List.range 8).foldl
        (fun acc j =>
          acc + ((if j < 4 then (x.val / 2 ^ j) % 2 else (y.val / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j)
        0 = x.val + 16 * y.val := by decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩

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
      have hmod : k % w = (k - w) % w := by
        have := Nat.mod_eq_sub_mod (by omega : w ≤ k); exact this
      rw [hdiv, hmod]; rfl

private theorem byteEncode4_eq_nibbles (f : Poly) (hb : polyBound 16 f) :
    byteEncode 4 f = (List.range 128).map fun k =>
      UInt8.ofNat (f.getD (2 * k) 0 + 16 * f.getD (2 * k + 1) 0) := by
  unfold byteEncode bitsToBytes
  let rows : List (List Nat) := (List.range mlkemN).map fun i =>
    (List.range 4).map fun j => (f.getD i 0 / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 4 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hflatL : rows.flatten.length = 1024 := by
    have hgo : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = 4) →
        l.flatten.length = 4 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        rw [List.flatten_cons, List.length_append, hl x (List.mem_cons_self ..),
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
    rw [hgo rows hrowsL]; simp [rows, mlkemN]
  have hgetBit : ∀ k j, k < 128 → j < 8 →
      rows.flatten.getD (8 * k + j) 0 =
        if j < 4 then (f.getD (2 * k) 0 / 2 ^ j) % 2
        else (f.getD (2 * k + 1) 0 / 2 ^ (j - 4)) % 2 := by
    intro k j hk hj
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 4 (by decide) hrowsL]
    by_cases hj4 : j < 4
    · have hd : (8 * k + j) / 4 = 2 * k := by omega
      have hm : (8 * k + j) % 4 = j := by omega
      rw [hd, hm]; simp [rows, mlkemN, show 2 * k < 256 by omega, hj4]
    · have hd : (8 * k + j) / 4 = 2 * k + 1 := by omega
      have hm : (8 * k + j) % 4 = j - 4 := by omega
      rw [hd, hm]; simp [rows, mlkemN, show 2 * k + 1 < 256 by omega, hj4, show j - 4 < 4 by omega]
  change (List.range (rows.flatten.length / 8)).map _ = _
  rw [hflatL, show (1024 : Nat) / 8 = 128 from rfl]
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    have hfold : (List.range 8).foldl
        (fun acc j => acc + (rows.flatten.getD (8 * k + j) 0 % 2) * 2 ^ j) 0 =
        (List.range 8).foldl
          (fun acc j => acc +
            ((if j < 4 then (f.getD (2 * k) 0 / 2 ^ j) % 2
              else (f.getD (2 * k + 1) 0 / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j) 0 := by
      have hcongr : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 8) →
          js.foldl (fun acc j => acc + (rows.flatten.getD (8 * k + j) 0 % 2) * 2 ^ j) init =
          js.foldl (fun acc j => acc +
            ((if j < 4 then (f.getD (2 * k) 0 / 2 ^ j) % 2
              else (f.getD (2 * k + 1) 0 / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j) init := by
        intro js; induction js with
        | nil => intro _ _; rfl
        | cons j rest ih =>
          intro init hall
          simp only [List.foldl_cons]
          rw [hgetBit k j hk (hall j (List.mem_cons_self ..))]
          exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact hcongr (List.range 8) 0 (fun j hj => by simpa [List.mem_range] using hj)
    rw [hfold]
    have hn : mlkemN = 256 := rfl
    exact nibble_bits_pack _ _ (hb.2 (2 * k) (by omega)) (hb.2 (2 * k + 1) (by omega))

private theorem bv16_nibble_pack (a b : Nat) (ha : a < 16) (hb : b < 16) :
    BitVec.setWidth 8
      ((BitVec.setWidth 32 (BitVec.ofNat 16 a) &&& (15 : BitVec 32)) |||
        ((BitVec.setWidth 32 (BitVec.ofNat 16 b) &&& (15 : BitVec 32)) <<<
          ((4 : BitVec 32).toNat % 32))) =
      (UInt8.ofNat (a + 16 * b)).toBitVec := by
  have h : ∀ (x y : Fin 16),
      BitVec.setWidth 8
        ((BitVec.setWidth 32 (BitVec.ofNat 16 x.val) &&& (15 : BitVec 32)) |||
          ((BitVec.setWidth 32 (BitVec.ofNat 16 y.val) &&& (15 : BitVec 32)) <<<
            ((4 : BitVec 32).toNat % 32))) =
        (UInt8.ofNat (x.val + 16 * y.val)).toBitVec := by decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩

/-- WP soundness proof for `mlkem_scalar_encode_4` against `mlkemScalarEncode4Spec`. -/
public theorem mlkem_scalar_encode_4_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarEncode4Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_encode_4_body xs m Q X := by
  rintro ⟨outPtr, sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfB, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_encode_4_body
  dsimp only
  let nibbles := (List.range 128).map fun k =>
    UInt8.ofNat (f.getD (2 * k) 0 + 16 * f.getD (2 * k + 1) 0)
  have hnibL : nibbles.length = 128 := by simp [nibbles]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 2 = 0 ∧
    (Eq ((nibbles.take (i.toNat / 2)).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) (128 - i.toNat / 2) ⋆
      ScalarMem sPtr f ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJ (0#64, ()) m ⟨Nat.zero_le _, rfl, ?_⟩
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_div, List.take_zero,
      list_At_nil_eq_empty, BitVec.add_zero, Nat.sub_zero]
    have hemp : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; exact hm0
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
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + 1) < 2 ^ 64), Nat.mul_comm]
      have hshr1 : i >>> ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) =
          BitVec.ofNat 64 (i.toNat / 2) := by
        have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
        rw [h1]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : i.toNat / 2 < 2 ^ 64)]
      have hn : mlkemN = 256 := rfl
      have hld0 := load_scalar_at ro i.toNat (by rw [hfB.1]; omega) (by fperm hml)
      have hld1 := load_scalar_at ro (i.toNat + 1) (by rw [hfB.1]; omega) (by fperm hml)
      -- Pop 1 byte from region (outPtr + k) (128 - k)
      have hregSp : region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) (128 - i.toNat / 2) =
          (region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) 1 ⋆
            region (outPtr + BitVec.ofNat 64 (i.toNat / 2 + 1)) (128 - (i.toNat / 2 + 1))) := by
        have h1 : 128 - i.toNat / 2 = 1 + (128 - (i.toNat / 2 + 1)) := by omega
        calc region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) (128 - i.toNat / 2)
            = region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) (1 + (128 - (i.toNat / 2 + 1))) := by
              rw [h1]
          _ = (region (outPtr + BitVec.ofNat 64 (i.toNat / 2)) 1 ⋆
                region (outPtr + BitVec.ofNat 64 (i.toNat / 2 + 1)) (128 - (i.toNat / 2 + 1))) := by
              rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hregSp] at hml
      obtain ⟨b0, hml_cell⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + BitVec.ofNat 64 (i.toNat / 2)) (b := 1) h)
        (by fperm hml))
      let outByte := UInt8.ofNat (f.getD i.toNat 0 + 16 * f.getD (i.toNat + 1) 0)
      obtain ⟨hst, hml'⟩ := store_cell (t := i8) outByte.toBitVec (by decide) hml_cell
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_0]; exact hld0) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_1]; exact hld1) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hshr1]; exact hst) ?_
      dsimp only [Arg.val]; rw [hshr1, bv16_nibble_pack _ _ (hfB.2 i.toNat hiLt)
        (hfB.2 (i.toNat + 1) (by omega))]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi2ToNat : (i + (2 : BitVec 64)).toNat = i.toNat + 2 := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2n]; exact Nat.mod_eq_of_lt (by omega)
      have hdiv2 : (i.toNat + 2) / 2 = i.toNat / 2 + 1 := by omega
      -- Merge written byte into Eq ((nibbles.take (k+1)).At outPtr)
      have hcellEq : cell (t := i8) (outPtr + BitVec.ofNat 64 (i.toNat / 2)) outByte.toBitVec =
          Eq ([outByte].At (outPtr + BitVec.ofNat 64 (i.toNat / 2))) :=
        (byte_At_eq_cell_i8 _ _).symm
      rw [hcellEq] at hml'
      have htkNext : nibbles.take (i.toNat / 2 + 1) = nibbles.take (i.toNat / 2) ++ [outByte] := by
        rw [List.take_succ_eq_append_getElem (by rw [hnibL]; exact hkLt)]
        congr 2; simp [nibbles, outByte, h2k]
      have hat := Mem.At_append_sep (nibbles.take (i.toNat / 2)) [outByte] outPtr
        (by simp [hnibL]; omega)
      rw [List.length_take, hnibL, Nat.min_eq_left (by omega)] at hat
      have hml'' : ((Eq ((nibbles.take (i.toNat / 2)).At outPtr) ⋆
          Eq ([outByte].At (outPtr + BitVec.ofNat 64 (i.toNat / 2)))) ⋆
          (region (outPtr + BitVec.ofNat 64 (i.toNat / 2 + 1)) (128 - (i.toNat / 2 + 1)) ⋆
            ScalarMem sPtr f ⋆ R))
          (storeMem ml i8 (outPtr + BitVec.ofNat 64 (i.toNat / 2)) outByte.toBitVec) := by
        fperm hml'
      rw [← hat, ← htkNext] at hml''
      refine ih (i + (2 : BitVec 64), ()) _ (by dsimp only; rw [hi2ToNat]; omega)
        ⟨by rw [hi2ToNat]; omega, by rw [hi2ToNat]; omega, ?_⟩
      rw [hi2ToNat, hdiv2]; fperm hml''
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hiEq, show (256 : Nat) / 2 = 128 from rfl, Nat.sub_self, region_zero,
        ← hnibL, List.take_length,
        show nibbles = byteEncode 4 f from (byteEncode4_eq_nibbles f hfB).symm] at hml
      exact hQ ml (by fperm hml)

#assert_std3 mlkem_scalar_encode_4_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
