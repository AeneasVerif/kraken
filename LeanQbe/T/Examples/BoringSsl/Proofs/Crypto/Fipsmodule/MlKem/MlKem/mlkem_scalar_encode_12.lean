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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_encode_12`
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

private theorem enc12_bytes_fold0 (s0 : Nat) :
    (List.range 8).foldl (fun acc j => acc + (((s0 / 2 ^ j) % 2) % 2) * 2 ^ j) 0 = s0 % 256 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc12_bytes_fold1 (s0 s1 : Nat) (hs0 : s0 < 4096) :
    (List.range 8).foldl (fun acc j =>
      acc + ((if j < 4 then (s0 / 2 ^ (8 + j)) % 2 else (s1 / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j) 0 =
      s0 / 256 + 16 * (s1 % 16) := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc12_bytes_fold2 (s1 : Nat) (hs1 : s1 < 4096) :
    (List.range 8).foldl (fun acc j => acc + (((s1 / 2 ^ (4 + j)) % 2) % 2) * 2 ^ j) 0 =
      s1 / 16 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private def enc12PairBytes (f : Poly) (k : Nat) : List UInt8 :=
  let s0 := f.getD (2 * k) 0
  let s1 := f.getD (2 * k + 1) 0
  [UInt8.ofNat (s0 % 256), UInt8.ofNat (s0 / 256 + 16 * (s1 % 16)), UInt8.ofNat (s1 / 16)]

private def enc12Bytes (f : Poly) : List UInt8 :=
  ((List.range 128).map (enc12PairBytes f)).flatten

private theorem enc12Bytes_len (f : Poly) : (enc12Bytes f).length = 384 := by
  have hgo : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 3) →
      l.flatten.length = 3 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      rw [List.flatten_cons, List.length_append, hl x (List.mem_cons_self ..),
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
  unfold enc12Bytes
  rw [hgo _ (fun xs hxs => by
    simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl)]
  simp

private theorem byteEncode12_eq_enc12Bytes (f : Poly) (hb : polyBound 4096 f) :
    byteEncode 12 f = enc12Bytes f := by
  unfold byteEncode bitsToBytes
  let rows : List (List Nat) := (List.range mlkemN).map fun i =>
    (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 12 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hflatL : rows.flatten.length = 3072 := by
    have hgo : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = 12) →
        l.flatten.length = 12 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        rw [List.flatten_cons, List.length_append, hl x (List.mem_cons_self ..),
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
    rw [hgo rows hrowsL]; simp [rows, mlkemN]
  have hbit : ∀ idx, idx < 3072 →
      rows.flatten.getD idx 0 = (f.getD (idx / 12) 0 / 2 ^ (idx % 12)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 12 (by decide) hrowsL]
    have hd : idx / 12 < mlkemN := by dsimp only [mlkemN]; omega
    have hm : idx % 12 < 12 := Nat.mod_lt _ (by decide)
    simp [rows, hd, hm]
  change (List.range (rows.flatten.length / 8)).map _ = enc12Bytes f
  rw [hflatL, show (3072 : Nat) / 8 = 384 from rfl]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, enc12Bytes_len]
  · intro m hm _
    rw [List.length_map, List.length_range] at hm
    simp only [List.getElem_map, List.getElem_range]
    have hpairL : ∀ xs ∈ (List.range 128).map (enc12PairBytes f), xs.length = 3 := by
      intro xs hxs; simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl
    have hgetR : (enc12Bytes f)[m]'(by rw [enc12Bytes_len]; exact hm) =
        (enc12PairBytes f (m / 3))[m % 3]'(by
          have : (enc12PairBytes f (m / 3)).length = 3 := rfl; omega) := by
      have hopt : (enc12Bytes f)[m]? = some ((enc12PairBytes f (m / 3))[m % 3]'(by
          have : (enc12PairBytes f (m / 3)).length = 3 := rfl; omega)) := by
        unfold enc12Bytes
        rw [flatten_const_len_getElem? _ 3 (by decide) hpairL m]
        have hk : m / 3 < 128 := by omega
        have hr : m % 3 < 3 := Nat.mod_lt _ (by decide)
        simp [hk, List.getElem?_eq_getElem (show m % 3 < (enc12PairBytes f (m / 3)).length by
          have : (enc12PairBytes f (m / 3)).length = 3 := rfl; omega)]
      rw [List.getElem?_eq_getElem (by rw [enc12Bytes_len]; exact hm)] at hopt
      exact Option.some.inj hopt
    rw [hgetR]
    let k := m / 3
    have hk : k < 128 := by omega
    have hn : mlkemN = 256 := rfl
    have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hcongr : ∀ (g : Nat → Nat),
        (∀ j < 8, rows.flatten.getD (8 * m + j) 0 = g j) →
        (List.range 8).foldl (fun acc j => acc + (rows.flatten.getD (8 * m + j) 0 % 2) * 2 ^ j) 0 =
        (List.range 8).foldl (fun acc j => acc + (g j % 2) * 2 ^ j) 0 := by
      intro g hg
      have hgo : ∀ (js : List Nat) (init : Nat), (∀ j ∈ js, j < 8) →
          js.foldl (fun acc j => acc + (rows.flatten.getD (8 * m + j) 0 % 2) * 2 ^ j) init =
          js.foldl (fun acc j => acc + (g j % 2) * 2 ^ j) init := by
        intro js; induction js with
        | nil => intro _ _; rfl
        | cons j rest ih =>
          intro init hall; simp only [List.foldl_cons]
          rw [hg j (hall j (List.mem_cons_self ..))]
          exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact hgo (List.range 8) 0 (fun j hj => by simpa [List.mem_range] using hj)
    rcases hrem with hr | hr | hr
    · simp only [hr]; dsimp only [enc12PairBytes]; congr 1
      rw [hcongr (fun j => (f.getD (2 * k) 0 / 2 ^ j) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega), show (8 * m + j) / 12 = 2 * k by omega,
          show (8 * m + j) % 12 = j by omega])]
      exact enc12_bytes_fold0 _
    · simp only [hr]; dsimp only [enc12PairBytes]; congr 1
      rw [hcongr (fun j => if j < 4 then (f.getD (2 * k) 0 / 2 ^ (8 + j)) % 2
          else (f.getD (2 * k + 1) 0 / 2 ^ (j - 4)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega)]
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte, show (8 * m + j) / 12 = 2 * k by omega,
            show (8 * m + j) % 12 = 8 + j by omega]
        · simp only [hj4, ↓reduceIte, show (8 * m + j) / 12 = 2 * k + 1 by omega,
            show (8 * m + j) % 12 = j - 4 by omega])]
      exact enc12_bytes_fold1 _ _ (hb.2 (2 * k) (by omega))
    · simp only [hr]; dsimp only [enc12PairBytes]; congr 1
      rw [hcongr (fun j => (f.getD (2 * k + 1) 0 / 2 ^ (4 + j)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega), show (8 * m + j) / 12 = 2 * k + 1 by omega,
          show (8 * m + j) % 12 = 4 + j by omega])]
      exact enc12_bytes_fold2 _ (hb.2 (2 * k + 1) (by omega))

private theorem bv32_zext16_sshiftRight (v : BitVec 16) (k : Nat) :
    (BitVec.setWidth 32 v).sshiftRight k = BitVec.setWidth 32 v >>> k := by
  have hmsb : (BitVec.setWidth 32 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hv := v.isLt
    have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]

private theorem enc12_bv_bytes (s0 s1 : Nat) (hs0 : s0 < 4096) (hs1 : s1 < 4096) :
    BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.ofNat 16 s0) &&& (255 : BitVec 32)) =
      (UInt8.ofNat (s0 % 256)).toBitVec ∧
    BitVec.setWidth 8
      ((BitVec.setWidth 32 (BitVec.ofNat 16 s0)).sshiftRight ((8 : BitVec 32).toNat % 32) |||
        ((BitVec.setWidth 32 (BitVec.ofNat 16 s1) &&& (15 : BitVec 32)) <<<
          ((4 : BitVec 32).toNat % 32))) =
      (UInt8.ofNat (s0 / 256 + 16 * (s1 % 16))).toBitVec ∧
    BitVec.setWidth 8
      ((BitVec.setWidth 32 (BitVec.ofNat 16 s1)).sshiftRight ((4 : BitVec 32).toNat % 32)) =
      (UInt8.ofNat (s1 / 16)).toBitVec := by
  have h255 : (255 : BitVec 32).toNat = 255 := rfl
  have h15 : (15 : BitVec 32).toNat = 15 := rfl
  have hsh8 : (8 : BitVec 32).toNat % 32 = 8 := by decide
  have hsh4 : (4 : BitVec 32).toNat % 32 = 4 := by decide
  rw [bv32_zext16_sshiftRight, bv32_zext16_sshiftRight, hsh8, hsh4]
  have hof : ∀ n, (UInt8.ofNat n).toBitVec = BitVec.ofNat 8 n := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h255,
      hof, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s0 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : s0 < 2 ^ 32),
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : s0 % 256 < 2 ^ 8)]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [hof, show (15 : BitVec 32) = BitVec.ofNat 32 15 from rfl]
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ofNat, show k < 32 by omega, show k - 4 < 16 by omega,
      show k - 4 < 32 by omega, Nat.testBit_eq_decide_div_mod_eq]
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp; constructor <;> omega)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      hof, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : s1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : s1 / 16 < 2 ^ 8)]

private theorem enc12Bytes_take_step (f : Poly) (k : Nat) (hk : k < 128) :
    (enc12Bytes f).take (3 * (k + 1)) = (enc12Bytes f).take (3 * k) ++ enc12PairBytes f k := by
  have hgo : ∀ (n : Nat), n ≤ 128 →
      (enc12Bytes f).take (3 * n) = ((List.range n).map (enc12PairBytes f)).flatten := by
    intro n hn
    unfold enc12Bytes
    have hsp : List.range 128 = List.range n ++ (List.range (128 - n)).map (· + n) := by
      have := List.range_add (n := n) (m := 128 - n)
      rw [Nat.add_sub_cancel' hn] at this
      simpa [Nat.add_comm] using this
    rw [hsp, List.map_append, List.flatten_append]
    have hl : (((List.range n).map (enc12PairBytes f)).flatten).length = 3 * n := by
      have hlen : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 3) →
          l.flatten.length = 3 * l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h
          rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
            ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
      rw [hlen _ (fun xs hxs =>
        by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl)]
      simp
    rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [hgo (k + 1) (by omega), hgo k (by omega), List.range_succ, List.map_append,
    List.flatten_append, List.map_singleton, List.flatten_singleton]

/-- WP soundness proof for `mlkem_scalar_encode_12` against `mlkemScalarEncode12Spec`. -/
public theorem mlkem_scalar_encode_12_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarEncode12Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_encode_12_body xs m Q X := by
  rintro ⟨outPtr, sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfB, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_encode_12_body
  dsimp only
  let outBs := enc12Bytes f
  have houtL : outBs.length = 384 := enc12Bytes_len f
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (off, i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 2 = 0 ∧ off.toNat = 3 * (i.toNat / 2) ∧
    (Eq ((outBs.take off.toNat).At outPtr) ⋆
      region (outPtr + off) (384 - off.toNat) ⋆ ScalarMem sPtr f ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (off, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl, rfl, ?_⟩
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
      list_At_nil_eq_empty, BitVec.add_zero, Nat.sub_zero]
    have hemp : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; exact hm0
  · rcases hI with ⟨hile, heven, hoffEq, hml⟩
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
      have hld0 := load_scalar_at ro i.toNat (by rw [hfB.1]; omega) (by fperm hml)
      have hld1 := load_scalar_at ro (i.toNat + 1) (by rw [hfB.1]; omega) (by fperm hml)
      have hregSp : region (outPtr + off) (384 - off.toNat) =
          (region (outPtr + off) 1 ⋆ region (outPtr + (off + 1#64)) 1 ⋆
            region (outPtr + (off + 2#64)) 1 ⋆
            region (outPtr + (off + 3#64)) (384 - (off.toNat + 3))) := by
        have h1 : 384 - off.toNat = 1 + (1 + (1 + (384 - (off.toNat + 3)))) := by omega
        calc region (outPtr + off) (384 - off.toNat)
            = region (outPtr + off) (1 + (1 + (1 + (384 - (off.toNat + 3))))) := by rw [h1]
          _ = (region (outPtr + off) 1 ⋆ region (outPtr + (off + 1#64)) 1 ⋆
                region (outPtr + (off + 2#64)) 1 ⋆
                region (outPtr + (off + 3#64)) (384 - (off.toNat + 3))) := by
              rw [region_split (by omega), region_split (by omega), region_split (by omega)]
              simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
                show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, sep_assoc]
      rw [hregSp] at hml
      obtain ⟨c0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + off) (b := 1) h) (by fperm hml))
      obtain ⟨c1, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 1#64)) (b := 1) h) (by fperm hm1))
      obtain ⟨c2, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 2#64)) (b := 1) h) (by fperm hm2))
      let s0 := f.getD i.toNat 0
      let s1 := f.getD (i.toNat + 1) 0
      let b0 := UInt8.ofNat (s0 % 256)
      let b1 := UInt8.ofNat (s0 / 256 + 16 * (s1 % 16))
      let b2 := UInt8.ofNat (s1 / 16)
      let RestB : Mem 64 → Prop :=
        Eq ((outBs.take off.toNat).At outPtr) ⋆
        region (outPtr + (off + 3#64)) (384 - (off.toNat + 3)) ⋆ ScalarMem sPtr f ⋆ R
      obtain ⟨hs0, hms0⟩ := store_cell (t := i8) (a := outPtr + off) b0.toBitVec (by decide)
        (by dsimp only [RestB]; fperm hm3 :
          (cell (t := i8) (outPtr + off) c0 ⋆ (cell (t := i8) (outPtr + (off + 1#64)) c1 ⋆
            cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ RestB)) ml)
      obtain ⟨hs1, hms1⟩ := store_cell (t := i8) (a := outPtr + (off + 1#64))
        b1.toBitVec (by decide)
        (by fperm hms0 :
          (cell (t := i8) (outPtr + (off + 1#64)) c1 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ RestB)) _)
      obtain ⟨hs2, hms2⟩ := store_cell (t := i8) (a := outPtr + (off + 2#64))
        b2.toBitVec (by decide)
        (by fperm hms1 :
          (cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 1#64)) b1.toBitVec ⋆ RestB)) _)
      have hbvs := enc12_bv_bytes s0 s1 (hfB.2 i.toNat hiLt) (hfB.2 (i.toNat + 1) (by omega))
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
      refine mlkem_wp_store hs0 ?_
      dsimp only [Arg.val]; rw [hbvs.1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hs1 ?_
      dsimp only [Arg.val]; rw [hbvs.2.1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hs2 ?_
      dsimp only [Arg.val]; rw [hbvs.2.2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hce0 : cell (t := i8) (outPtr + off) b0.toBitVec = Eq ([b0].At (outPtr + off)) :=
        (byte_At_eq_cell_i8 _ _).symm
      have hce1 : cell (t := i8) (outPtr + (off + 1#64)) b1.toBitVec =
          Eq ([b1].At (outPtr + (off + 1#64))) := (byte_At_eq_cell_i8 _ _).symm
      have hce2 : cell (t := i8) (outPtr + (off + 2#64)) b2.toBitVec =
          Eq ([b2].At (outPtr + (off + 2#64))) := (byte_At_eq_cell_i8 _ _).symm
      rw [hce0, hce1, hce2] at hms2
      have hpairEq : [b0, b1, b2] = enc12PairBytes f (i.toNat / 2) := by
        simp [enc12PairBytes, b0, b1, b2, s0, s1, h2k]
      have h3At : (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64))) ⋆
          Eq ([b2].At (outPtr + (off + 2#64)))) =
          Eq ((enc12PairBytes f (i.toNat / 2)).At (outPtr + off)) := by
        rw [← hpairEq]
        have h12 : Eq ([b0, b1].At (outPtr + off)) =
            (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0] [b1] (outPtr + off) (by simp)
        have h123 : Eq ([b0, b1, b2].At (outPtr + off)) =
            (Eq ([b0, b1].At (outPtr + off)) ⋆ Eq ([b2].At (outPtr + (off + 2#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0, b1] [b2] (outPtr + off) (by simp)
        rw [h123, h12, sep_assoc]
      have hat := Mem.At_append_sep (outBs.take off.toNat) (enc12PairBytes f (i.toNat / 2))
        outPtr (by simp [houtL, enc12PairBytes]; omega)
      rw [List.length_take, houtL, Nat.min_eq_left (by omega),
        show BitVec.ofNat 64 off.toNat = off by simp] at hat
      have htkNext : outBs.take (off.toNat + 3) =
          outBs.take off.toNat ++ enc12PairBytes f (i.toNat / 2) := by
        rw [hoffEq, show 3 * (i.toNat / 2) + 3 = 3 * (i.toNat / 2 + 1) by omega]
        exact enc12Bytes_take_step f (i.toNat / 2) hkLt
      let ml2 := storeMem (storeMem (storeMem ml i8 (outPtr + off) b0.toBitVec) i8
        (outPtr + (off + 1#64)) b1.toBitVec) i8 (outPtr + (off + 2#64)) b2.toBitVec
      have hms3 : ((Eq ((outBs.take off.toNat).At outPtr) ⋆
          (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64))) ⋆
            Eq ([b2].At (outPtr + (off + 2#64))))) ⋆
          (region (outPtr + (off + 3#64)) (384 - (off.toNat + 3)) ⋆ ScalarMem sPtr f ⋆ R)) ml2 := by
        dsimp only [RestB] at hms2; fperm hms2
      rw [h3At, ← hat, ← htkNext] at hms3
      have hi2ToNat : (i + (2 : BitVec 64)).toNat = i.toNat + 2 := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2n]; exact Nat.mod_eq_of_lt (by omega)
      have hoff3ToNat : (off + (3 : BitVec 64)).toNat = off.toNat + 3 := by
        have h3n : (3 : BitVec 64).toNat = 3 := rfl
        rw [BitVec.toNat_add, h3n]; exact Nat.mod_eq_of_lt (by omega)
      refine ih (off + (3 : BitVec 64), i + (2 : BitVec 64), ()) _
        (by dsimp only; rw [hi2ToNat]; omega)
        ⟨by rw [hi2ToNat]; omega, by rw [hi2ToNat]; omega,
          by rw [hoff3ToNat, hi2ToNat]; omega, ?_⟩
      rw [hoff3ToNat]; fperm hms3
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      have hoff384 : off.toNat = 384 := by omega
      rw [hoff384, Nat.sub_self, region_zero, ← houtL, List.take_length] at hml
      rw [show outBs = byteEncode 12 f from (byteEncode12_eq_enc12Bytes f hfB).symm] at hml
      exact hQ ml (by fperm hml)

#assert_std3 mlkem_scalar_encode_12_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
