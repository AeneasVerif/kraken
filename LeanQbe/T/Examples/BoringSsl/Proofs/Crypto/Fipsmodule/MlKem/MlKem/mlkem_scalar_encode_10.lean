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
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_encode_10`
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

private theorem enc10_fold0 (s0 : Nat) :
    (List.range 8).foldl (fun acc j => acc + (((s0 / 2 ^ j) % 2) % 2) * 2 ^ j) 0 = s0 % 256 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc10_fold1 (s0 s1 : Nat) (hs0 : s0 < 1024) :
    (List.range 8).foldl (fun acc j =>
      acc + ((if j < 2 then (s0 / 2 ^ (8 + j)) % 2 else (s1 / 2 ^ (j - 2)) % 2) % 2) * 2 ^ j) 0 =
      s0 / 256 + 4 * (s1 % 64) := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc10_fold2 (s1 s2 : Nat) (hs1 : s1 < 1024) :
    (List.range 8).foldl (fun acc j =>
      acc + ((if j < 4 then (s1 / 2 ^ (6 + j)) % 2 else (s2 / 2 ^ (j - 4)) % 2) % 2) * 2 ^ j) 0 =
      s1 / 64 + 16 * (s2 % 16) := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc10_fold3 (s2 s3 : Nat) (hs2 : s2 < 1024) :
    (List.range 8).foldl (fun acc j =>
      acc + ((if j < 6 then (s2 / 2 ^ (4 + j)) % 2 else (s3 / 2 ^ (j - 6)) % 2) % 2) * 2 ^ j) 0 =
      s2 / 16 + 64 * (s3 % 4) := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private theorem enc10_fold4 (s3 : Nat) (hs3 : s3 < 1024) :
    (List.range 8).foldl (fun acc j => acc + (((s3 / 2 ^ (2 + j)) % 2) % 2) * 2 ^ j) 0 =
      s3 / 4 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp; omega

private def enc10QuadBytes (f : Poly) (k : Nat) : List UInt8 :=
  let s0 := f.getD (4 * k) 0
  let s1 := f.getD (4 * k + 1) 0
  let s2 := f.getD (4 * k + 2) 0
  let s3 := f.getD (4 * k + 3) 0
  [ UInt8.ofNat (s0 % 256)
  , UInt8.ofNat (s0 / 256 + 4 * (s1 % 64))
  , UInt8.ofNat (s1 / 64 + 16 * (s2 % 16))
  , UInt8.ofNat (s2 / 16 + 64 * (s3 % 4))
  , UInt8.ofNat (s3 / 4) ]

private def enc10Bytes (f : Poly) : List UInt8 :=
  ((List.range 64).map (enc10QuadBytes f)).flatten

private theorem enc10Bytes_len (f : Poly) : (enc10Bytes f).length = 320 := by
  have hgo : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 5) →
      l.flatten.length = 5 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      rw [List.flatten_cons, List.length_append, hl x (List.mem_cons_self ..),
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
  unfold enc10Bytes
  rw [hgo _ (fun xs hxs => by
    simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl)]
  simp

private theorem byteEncode10_eq_enc10Bytes (f : Poly) (hb : polyBound 1024 f) :
    byteEncode 10 f = enc10Bytes f := by
  unfold byteEncode bitsToBytes
  let rows : List (List Nat) := (List.range mlkemN).map fun i =>
    (List.range 10).map fun j => (f.getD i 0 / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 10 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hflatL : rows.flatten.length = 2560 := by
    have hgo : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = 10) →
        l.flatten.length = 10 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        rw [List.flatten_cons, List.length_append, hl x (List.mem_cons_self ..),
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
    rw [hgo rows hrowsL]; simp [rows, mlkemN]
  have hbit : ∀ idx, idx < 2560 →
      rows.flatten.getD idx 0 = (f.getD (idx / 10) 0 / 2 ^ (idx % 10)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 10 (by decide) hrowsL]
    have hd : idx / 10 < mlkemN := by dsimp only [mlkemN]; omega
    have hm : idx % 10 < 10 := Nat.mod_lt _ (by decide)
    simp [rows, hd, hm]
  change (List.range (rows.flatten.length / 8)).map _ = enc10Bytes f
  rw [hflatL, show (2560 : Nat) / 8 = 320 from rfl]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, enc10Bytes_len]
  · intro m hm _
    rw [List.length_map, List.length_range] at hm
    simp only [List.getElem_map, List.getElem_range]
    have hquadL : ∀ xs ∈ (List.range 64).map (enc10QuadBytes f), xs.length = 5 := by
      intro xs hxs; simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl
    have hgetR : (enc10Bytes f)[m]'(by rw [enc10Bytes_len]; exact hm) =
        (enc10QuadBytes f (m / 5))[m % 5]'(by
          have : (enc10QuadBytes f (m / 5)).length = 5 := rfl; omega) := by
      have hopt : (enc10Bytes f)[m]? = some ((enc10QuadBytes f (m / 5))[m % 5]'(by
          have : (enc10QuadBytes f (m / 5)).length = 5 := rfl; omega)) := by
        unfold enc10Bytes
        rw [flatten_const_len_getElem? _ 5 (by decide) hquadL m]
        have hk : m / 5 < 64 := by omega
        simp [hk, List.getElem?_eq_getElem (show m % 5 < (enc10QuadBytes f (m / 5)).length by
          have : (enc10QuadBytes f (m / 5)).length = 5 := rfl; omega)]
      rw [List.getElem?_eq_getElem (by rw [enc10Bytes_len]; exact hm)] at hopt
      exact Option.some.inj hopt
    rw [hgetR]
    let k := m / 5
    have hk : k < 64 := by omega
    have hn : mlkemN = 256 := rfl
    have hrem : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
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
    rcases hrem with hr | hr | hr | hr | hr
    · simp only [hr]; dsimp only [enc10QuadBytes]; congr 1
      rw [hcongr (fun j => (f.getD (4 * k) 0 / 2 ^ j) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega), show (8 * m + j) / 10 = 4 * k by omega,
          show (8 * m + j) % 10 = j by omega])]
      exact enc10_fold0 _
    · simp only [hr]; dsimp only [enc10QuadBytes]; congr 1
      rw [hcongr (fun j => if j < 2 then (f.getD (4 * k) 0 / 2 ^ (8 + j)) % 2
          else (f.getD (4 * k + 1) 0 / 2 ^ (j - 2)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega)]
        by_cases hj2 : j < 2
        · simp only [hj2, ↓reduceIte, show (8 * m + j) / 10 = 4 * k by omega,
            show (8 * m + j) % 10 = 8 + j by omega]
        · simp only [hj2, ↓reduceIte, show (8 * m + j) / 10 = 4 * k + 1 by omega,
            show (8 * m + j) % 10 = j - 2 by omega])]
      exact enc10_fold1 _ _ (hb.2 (4 * k) (by omega))
    · simp only [hr]; dsimp only [enc10QuadBytes]; congr 1
      rw [hcongr (fun j => if j < 4 then (f.getD (4 * k + 1) 0 / 2 ^ (6 + j)) % 2
          else (f.getD (4 * k + 2) 0 / 2 ^ (j - 4)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega)]
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte, show (8 * m + j) / 10 = 4 * k + 1 by omega,
            show (8 * m + j) % 10 = 6 + j by omega]
        · simp only [hj4, ↓reduceIte, show (8 * m + j) / 10 = 4 * k + 2 by omega,
            show (8 * m + j) % 10 = j - 4 by omega])]
      exact enc10_fold2 _ _ (hb.2 (4 * k + 1) (by omega))
    · simp only [hr]; dsimp only [enc10QuadBytes]; congr 1
      rw [hcongr (fun j => if j < 6 then (f.getD (4 * k + 2) 0 / 2 ^ (4 + j)) % 2
          else (f.getD (4 * k + 3) 0 / 2 ^ (j - 6)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega)]
        by_cases hj6 : j < 6
        · simp only [hj6, ↓reduceIte, show (8 * m + j) / 10 = 4 * k + 2 by omega,
            show (8 * m + j) % 10 = 4 + j by omega]
        · simp only [hj6, ↓reduceIte, show (8 * m + j) / 10 = 4 * k + 3 by omega,
            show (8 * m + j) % 10 = j - 6 by omega])]
      exact enc10_fold3 _ _ (hb.2 (4 * k + 2) (by omega))
    · simp only [hr]; dsimp only [enc10QuadBytes]; congr 1
      rw [hcongr (fun j => (f.getD (4 * k + 3) 0 / 2 ^ (2 + j)) % 2) (fun j hj => by
        rw [hbit (8 * m + j) (by omega), show (8 * m + j) / 10 = 4 * k + 3 by omega,
          show (8 * m + j) % 10 = 2 + j by omega])]
      exact enc10_fold4 _ (hb.2 (4 * k + 3) (by omega))

private theorem bv32_zext16_sshiftRight (v : BitVec 16) (k : Nat) :
    (BitVec.setWidth 32 v).sshiftRight k = BitVec.setWidth 32 v >>> k := by
  have hmsb : (BitVec.setWidth 32 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hv := v.isLt
    have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]

private theorem enc10_bv_mix (a b : Nat) (ha : a < 1024) (_hb : b < 1024)
    (shR mask shL : Nat) (hcase : (shR = 8 ∧ mask = 63 ∧ shL = 2) ∨
      (shR = 6 ∧ mask = 15 ∧ shL = 4) ∨ (shR = 4 ∧ mask = 3 ∧ shL = 6)) :
    BitVec.setWidth 8
      ((BitVec.setWidth 32 (BitVec.ofNat 16 a)).sshiftRight ((BitVec.ofNat 32 shR).toNat % 32) |||
        ((BitVec.setWidth 32 (BitVec.ofNat 16 b) &&& BitVec.ofNat 32 mask) <<<
          ((BitVec.ofNat 32 shL).toNat % 32))) =
      (UInt8.ofNat (a / 2 ^ shR + 2 ^ shL * (b % (mask + 1)))).toBitVec := by
  have hof : ∀ n, (UInt8.ofNat n).toBitVec = BitVec.ofNat 8 n := fun _ => rfl
  rw [bv32_zext16_sshiftRight, hof]
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ofNat, show k < 32 by omega]
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_eq_decide_div_mod_eq]; constructor <;> omega))

private theorem enc10Bytes_take_step (f : Poly) (k : Nat) (hk : k < 64) :
    (enc10Bytes f).take (5 * (k + 1)) = (enc10Bytes f).take (5 * k) ++ enc10QuadBytes f k := by
  have hgo : ∀ (n : Nat), n ≤ 64 →
      (enc10Bytes f).take (5 * n) = ((List.range n).map (enc10QuadBytes f)).flatten := by
    intro n hn
    unfold enc10Bytes
    have hsp : List.range 64 = List.range n ++ (List.range (64 - n)).map (· + n) := by
      have := List.range_add (n := n) (m := 64 - n)
      rw [Nat.add_sub_cancel' hn] at this
      simpa [Nat.add_comm] using this
    rw [hsp, List.map_append, List.flatten_append]
    have hl : (((List.range n).map (enc10QuadBytes f)).flatten).length = 5 * n := by
      have hlen : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 5) →
          l.flatten.length = 5 * l.length := by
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

private theorem bv64_add_mul2 (i : BitVec 64) (d : Nat) (hi : i.toNat < 256) (hd : d ≤ 3) :
    (i + BitVec.ofNat 64 d) * (2 : BitVec 64) = BitVec.ofNat 64 (2 * (i.toNat + d)) := by
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2n,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i.toNat + d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (i.toNat + d) * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + d) < 2 ^ 64), Nat.mul_comm]

/-- WP soundness proof for `mlkem_scalar_encode_10` against `mlkemScalarEncode10Spec`. -/
public theorem mlkem_scalar_encode_10_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarEncode10Spec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_encode_10_body xs m Q X := by
  rintro ⟨outPtr, sPtr, ⟨⟩⟩ m Q X ⟨f, R, hfB, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_encode_10_body
  dsimp only
  let outBs := enc10Bytes f
  have houtL : outBs.length = 320 := enc10Bytes_len f
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (off, i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 4 = 0 ∧ off.toNat = 5 * (i.toNat / 4) ∧
    (Eq ((outBs.take off.toNat).At outPtr) ⋆
      region (outPtr + off) (320 - off.toNat) ⋆ ScalarMem sPtr f ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (off, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl, rfl, ?_⟩
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
      list_At_nil_eq_empty, BitVec.add_zero, Nat.sub_zero]
    have hemp : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; exact hm0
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
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        simpa [BitVec.add_zero] using bv64_add_mul2 i 0 hiLt (by decide)
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := bv64_add_mul2 i 1 hiLt (by decide)
      have hm2_2 : (i + (2 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 2)) := bv64_add_mul2 i 2 hiLt (by decide)
      have hm2_3 : (i + (3 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 3)) := bv64_add_mul2 i 3 hiLt (by decide)
      have hn : mlkemN = 256 := rfl
      have hld0 := load_scalar_at ro i.toNat (by rw [hfB.1]; omega) (by fperm hml)
      have hld1 := load_scalar_at ro (i.toNat + 1) (by rw [hfB.1]; omega) (by fperm hml)
      have hld2 := load_scalar_at ro (i.toNat + 2) (by rw [hfB.1]; omega) (by fperm hml)
      have hld3 := load_scalar_at ro (i.toNat + 3) (by rw [hfB.1]; omega) (by fperm hml)
      have hregSp : region (outPtr + off) (320 - off.toNat) =
          (region (outPtr + off) 1 ⋆ region (outPtr + (off + 1#64)) 1 ⋆
            region (outPtr + (off + 2#64)) 1 ⋆ region (outPtr + (off + 3#64)) 1 ⋆
            region (outPtr + (off + 4#64)) 1 ⋆
            region (outPtr + (off + 5#64)) (320 - (off.toNat + 5))) := by
        have h1 : 320 - off.toNat = 1 + (1 + (1 + (1 + (1 + (320 - (off.toNat + 5)))))) := by omega
        calc region (outPtr + off) (320 - off.toNat)
            = region (outPtr + off) (1 + (1 + (1 + (1 + (1 + (320 - (off.toNat + 5))))))) := by
              rw [h1]
          _ = (region (outPtr + off) 1 ⋆ region (outPtr + (off + 1#64)) 1 ⋆
                region (outPtr + (off + 2#64)) 1 ⋆ region (outPtr + (off + 3#64)) 1 ⋆
                region (outPtr + (off + 4#64)) 1 ⋆
                region (outPtr + (off + 5#64)) (320 - (off.toNat + 5))) := by
              rw [region_split (by omega), region_split (by omega), region_split (by omega),
                region_split (by omega), region_split (by omega)]
              simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
                show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
                show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
                show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl, sep_assoc]
      rw [hregSp] at hml
      obtain ⟨c0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + off) (b := 1) h) (by fperm hml))
      obtain ⟨c1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 1#64)) (b := 1) h) (by fperm h1))
      obtain ⟨c2, h3⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 2#64)) (b := 1) h) (by fperm h2))
      obtain ⟨c3, h4⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 3#64)) (b := 1) h) (by fperm h3))
      obtain ⟨c4, h5⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := outPtr + (off + 4#64)) (b := 1) h) (by fperm h4))
      let s0 := f.getD i.toNat 0; let s1 := f.getD (i.toNat + 1) 0
      let s2 := f.getD (i.toNat + 2) 0; let s3 := f.getD (i.toNat + 3) 0
      have hs0B := hfB.2 i.toNat hiLt; have hs1B := hfB.2 (i.toNat + 1) (by omega)
      have hs2B := hfB.2 (i.toNat + 2) (by omega); have hs3B := hfB.2 (i.toNat + 3) (by omega)
      let b0 := UInt8.ofNat (s0 % 256)
      let b1 := UInt8.ofNat (s0 / 256 + 4 * (s1 % 64))
      let b2 := UInt8.ofNat (s1 / 64 + 16 * (s2 % 16))
      let b3 := UInt8.ofNat (s2 / 16 + 64 * (s3 % 4))
      let b4 := UInt8.ofNat (s3 / 4)
      let RestB : Mem 64 → Prop :=
        Eq ((outBs.take off.toNat).At outPtr) ⋆
        region (outPtr + (off + 5#64)) (320 - (off.toNat + 5)) ⋆ ScalarMem sPtr f ⋆ R
      obtain ⟨hst0, hm0s⟩ := store_cell (t := i8) (a := outPtr + off) b0.toBitVec (by decide)
        (by dsimp only [RestB]; fperm h5 :
          (cell (t := i8) (outPtr + off) c0 ⋆ (cell (t := i8) (outPtr + (off + 1#64)) c1 ⋆
            cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ cell (t := i8) (outPtr + (off + 3#64)) c3 ⋆
            cell (t := i8) (outPtr + (off + 4#64)) c4 ⋆ RestB)) ml)
      obtain ⟨hst1, hm1s⟩ := store_cell (t := i8) (a := outPtr + (off + 1#64))
        b1.toBitVec (by decide)
        (by fperm hm0s :
          (cell (t := i8) (outPtr + (off + 1#64)) c1 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ cell (t := i8) (outPtr + (off + 3#64)) c3 ⋆
            cell (t := i8) (outPtr + (off + 4#64)) c4 ⋆ RestB)) _)
      obtain ⟨hst2, hm2s⟩ := store_cell (t := i8) (a := outPtr + (off + 2#64))
        b2.toBitVec (by decide)
        (by fperm hm1s :
          (cell (t := i8) (outPtr + (off + 2#64)) c2 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 1#64)) b1.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 3#64)) c3 ⋆
            cell (t := i8) (outPtr + (off + 4#64)) c4 ⋆ RestB)) _)
      obtain ⟨hst3, hm3s⟩ := store_cell (t := i8) (a := outPtr + (off + 3#64))
        b3.toBitVec (by decide)
        (by fperm hm2s :
          (cell (t := i8) (outPtr + (off + 3#64)) c3 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 1#64)) b1.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 2#64)) b2.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 4#64)) c4 ⋆ RestB)) _)
      obtain ⟨hst4, hm4s⟩ := store_cell (t := i8) (a := outPtr + (off + 4#64))
        b4.toBitVec (by decide)
        (by fperm hm3s :
          (cell (t := i8) (outPtr + (off + 4#64)) c4 ⋆ (cell (t := i8) (outPtr + off) b0.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 1#64)) b1.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 2#64)) b2.toBitVec ⋆
            cell (t := i8) (outPtr + (off + 3#64)) b3.toBitVec ⋆ RestB)) _)
      have hof : ∀ n, (UInt8.ofNat n).toBitVec = BitVec.ofNat 8 n := fun _ => rfl
      have hbv0 : BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.ofNat 16 s0) &&& (255 :
        BitVec 32)) =
          b0.toBitVec := by
        have h255 : (255 : BitVec 32).toNat = 255 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          h255, hof, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : s0 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : s0 < 2 ^ 32),
          show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : s0 % 256 < 2 ^ 8)]
      have hbv1 : BitVec.setWidth 8
          ((BitVec.setWidth 32 (BitVec.ofNat 16 s0)).sshiftRight ((8 : BitVec 32).toNat % 32) |||
            ((BitVec.setWidth 32 (BitVec.ofNat 16 s1) &&& (63 : BitVec 32)) <<<
              ((2 : BitVec 32).toNat % 32))) = b1.toBitVec :=
        enc10_bv_mix s0 s1 hs0B hs1B 8 63 2 (Or.inl ⟨rfl, rfl, rfl⟩)
      have hbv2 : BitVec.setWidth 8
          ((BitVec.setWidth 32 (BitVec.ofNat 16 s1)).sshiftRight ((6 : BitVec 32).toNat % 32) |||
            ((BitVec.setWidth 32 (BitVec.ofNat 16 s2) &&& (15 : BitVec 32)) <<<
              ((4 : BitVec 32).toNat % 32))) = b2.toBitVec :=
        enc10_bv_mix s1 s2 hs1B hs2B 6 15 4 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hbv3 : BitVec.setWidth 8
          ((BitVec.setWidth 32 (BitVec.ofNat 16 s2)).sshiftRight ((4 : BitVec 32).toNat % 32) |||
            ((BitVec.setWidth 32 (BitVec.ofNat 16 s3) &&& (3 : BitVec 32)) <<<
              ((6 : BitVec 32).toNat % 32))) = b3.toBitVec :=
        enc10_bv_mix s2 s3 hs2B hs3B 4 3 6 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      have hbv4 : BitVec.setWidth 8
          ((BitVec.setWidth 32 (BitVec.ofNat 16 s3)).sshiftRight ((2 : BitVec 32).toNat % 32)) =
          b4.toBitVec := by
        have hsh2 : (2 : BitVec 32).toNat % 32 = 2 := by decide
        rw [bv32_zext16_sshiftRight, hsh2]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, hof, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : s3 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : s3 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : s3 / 4 < 2 ^ 8)]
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
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_2]; exact hld2) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_3]; exact hld3) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst0 ?_
      dsimp only [Arg.val]; rw [hbv0]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst1 ?_
      dsimp only [Arg.val]; rw [hbv1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst2 ?_
      dsimp only [Arg.val]; rw [hbv2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst3 ?_
      dsimp only [Arg.val]; rw [hbv3]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store hst4 ?_
      dsimp only [Arg.val]; rw [hbv4]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      rw [← byte_At_eq_cell_i8 (outPtr + off) b0,
        ← byte_At_eq_cell_i8 (outPtr + (off + 1#64)) b1,
        ← byte_At_eq_cell_i8 (outPtr + (off + 2#64)) b2,
        ← byte_At_eq_cell_i8 (outPtr + (off + 3#64)) b3,
        ← byte_At_eq_cell_i8 (outPtr + (off + 4#64)) b4] at hm4s
      have hqEq : [b0, b1, b2, b3, b4] = enc10QuadBytes f (i.toNat / 4) := by
        simp [enc10QuadBytes, b0, b1, b2, b3, b4, s0, s1, s2, s3, h4k]
      have h5At : (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64))) ⋆
          Eq ([b2].At (outPtr + (off + 2#64))) ⋆ Eq ([b3].At (outPtr + (off + 3#64))) ⋆
          Eq ([b4].At (outPtr + (off + 4#64)))) =
          Eq ((enc10QuadBytes f (i.toNat / 4)).At (outPtr + off)) := by
        rw [← hqEq]
        have ha1 : Eq ([b0, b1].At (outPtr + off)) =
            (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0] [b1] (outPtr + off) (by simp)
        have ha2 : Eq ([b0, b1, b2].At (outPtr + off)) =
            (Eq ([b0, b1].At (outPtr + off)) ⋆ Eq ([b2].At (outPtr + (off + 2#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0, b1] [b2] (outPtr + off) (by simp)
        have ha3 : Eq ([b0, b1, b2, b3].At (outPtr + off)) =
            (Eq ([b0, b1, b2].At (outPtr + off)) ⋆ Eq ([b3].At (outPtr + (off + 3#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0, b1, b2] [b3] (outPtr + off)
            (by simp)
        have ha4 : Eq ([b0, b1, b2, b3, b4].At (outPtr + off)) =
            (Eq ([b0, b1, b2, b3].At (outPtr + off)) ⋆ Eq ([b4].At (outPtr + (off + 4#64)))) := by
          simpa [BitVec.add_assoc] using Mem.At_append_sep [b0, b1, b2, b3] [b4] (outPtr + off)
            (by simp)
        rw [ha4, ha3, ha2, ha1]
      have hat := Mem.At_append_sep (outBs.take off.toNat) (enc10QuadBytes f (i.toNat / 4))
        outPtr (by simp [houtL, enc10QuadBytes]; omega)
      rw [List.length_take, houtL, Nat.min_eq_left (by omega),
        show BitVec.ofNat 64 off.toNat = off by simp] at hat
      have htkNext : outBs.take (off.toNat + 5) =
          outBs.take off.toNat ++ enc10QuadBytes f (i.toNat / 4) := by
        rw [hoffEq, show 5 * (i.toNat / 4) + 5 = 5 * (i.toNat / 4 + 1) by omega]
        exact enc10Bytes_take_step f (i.toNat / 4) hkLt
      let ml4 := storeMem (storeMem (storeMem (storeMem (storeMem ml i8 (outPtr + off) b0.toBitVec)
        i8 (outPtr + (off + 1#64)) b1.toBitVec) i8 (outPtr + (off + 2#64)) b2.toBitVec)
        i8 (outPtr + (off + 3#64)) b3.toBitVec) i8 (outPtr + (off + 4#64)) b4.toBitVec
      have hms5 : ((Eq ((outBs.take off.toNat).At outPtr) ⋆
          (Eq ([b0].At (outPtr + off)) ⋆ Eq ([b1].At (outPtr + (off + 1#64))) ⋆
            Eq ([b2].At (outPtr + (off + 2#64))) ⋆ Eq ([b3].At (outPtr + (off + 3#64))) ⋆
            Eq ([b4].At (outPtr + (off + 4#64))))) ⋆
          (region (outPtr + (off + 5#64)) (320 - (off.toNat + 5)) ⋆ ScalarMem sPtr f ⋆ R)) ml4 := by
        dsimp only [RestB] at hm4s; fperm hm4s
      rw [h5At, ← hat, ← htkNext] at hms5
      have hi4ToNat : (i + (4 : BitVec 64)).toNat = i.toNat + 4 := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        rw [BitVec.toNat_add, h4n]; exact Nat.mod_eq_of_lt (by omega)
      have hoff5ToNat : (off + (5 : BitVec 64)).toNat = off.toNat + 5 := by
        have h5n : (5 : BitVec 64).toNat = 5 := rfl
        rw [BitVec.toNat_add, h5n]; exact Nat.mod_eq_of_lt (by omega)
      refine ih (off + (5 : BitVec 64), i + (4 : BitVec 64), ()) _
        (by dsimp only; rw [hi4ToNat]; omega)
        ⟨by rw [hi4ToNat]; omega, by rw [hi4ToNat]; omega,
          by rw [hoff5ToNat, hi4ToNat]; omega, ?_⟩
      rw [hoff5ToNat]; fperm hms5
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      have hoff320 : off.toNat = 320 := by omega
      rw [hoff320, Nat.sub_self, region_zero, ← houtL, List.take_length] at hml
      rw [show outBs = byteEncode 10 f from (byteEncode10_eq_enc10Bytes f hfB).symm] at hml
      exact hQ ml (by fperm hml)

#assert_std3 mlkem_scalar_encode_10_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
