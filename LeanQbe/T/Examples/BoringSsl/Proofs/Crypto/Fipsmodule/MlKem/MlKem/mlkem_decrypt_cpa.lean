/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kissat-Style Proof: `mlkem_decrypt_cpa`

Proves `mlkem_decrypt_cpa_wp` (`<= std3`, `0` `public section`, `framecalc.check true`) matching
`mlkemDecryptCpaSpec` (FIPS 203 Alg. 15 `K-PKE.Decrypt` with all `4` stack temporaries scrubbed).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

/-! ## 1. Pure `ByteDecode_12(ByteEncode_12(s)) = s` & Bounds Lemmas -/

private theorem flatten_const_getElem? {α : Type _} (w : Nat) (hw : 0 < w) :
    ∀ (l : List (List α)), (∀ xs ∈ l, xs.length = w) →
      ∀ (k : Nat), l.flatten[k]? = (l[k / w]?).bind (fun xs => xs[k % w]?)
  | [], _, _ => by simp
  | x :: xs, hlen, k => by
    have hxL : x.length = w := hlen x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y.length = w := fun y hy => hlen y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons]
    by_cases hk : k < w
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_append_right (by omega), hxL, flatten_const_getElem? w hw xs hrest (k - w)]
      have hdiv : k / w = (k - w) / w + 1 := by
        have := Nat.div_eq_sub_div hw (by omega : w ≤ k); omega
      have hmod : k % w = (k - w) % w := Nat.mod_eq_sub_mod (by omega : w ≤ k)
      rw [hdiv, hmod]; rfl

private theorem flatten_const_len {α : Type _} (w : Nat) :
    ∀ (l : List (List α)), (∀ xs ∈ l, xs.length = w) → l.flatten.length = w * l.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
      flatten_const_len w xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem byte8_bit_extract (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2)
    (h4 : b4 < 2) (h5 : b5 < 2) (h6 : b6 < 2) (h7 : b7 < 2) :
    let v := b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128
    v < 256 ∧
    (v / 1) % 2 = b0 ∧ (v / 2) % 2 = b1 ∧ (v / 4) % 2 = b2 ∧ (v / 8) % 2 = b3 ∧
    (v / 16) % 2 = b4 ∧ (v / 32) % 2 = b5 ∧ (v / 64) % 2 = b6 ∧ (v / 128) % 2 = b7 := by
  dsimp only; omega

private theorem bytesToBits_bitsToBytes (bits : List Nat) (hdiv : bits.length % 8 = 0) :
    bytesToBits (bitsToBytes bits) = bits.map (· % 2) := by
  unfold bytesToBits bitsToBytes
  apply List.ext_getElem
  · rw [flatten_const_len 8 _ (fun xs hxs => by
      simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
    simp only [List.length_map, List.length_range]; omega
  · intro k h1 h2
    have hkLt : k < bits.length := by simp at h2; exact h2
    have hqLt : k / 8 < bits.length / 8 := by omega
    have hrLt : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hfl := flatten_const_getElem? 8 (by decide)
      (((List.range (bits.length / 8)).map fun i =>
        UInt8.ofNat ((List.range 8).foldl
          (fun acc j => acc + (bits.getD (8 * i + j) 0 % 2) * 2 ^ j) 0)).map fun b =>
        (List.range 8).map fun j => (b.toNat / 2 ^ j) % 2)
      (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp) k
    rw [List.getElem?_eq_getElem h1] at hfl
    simp only [List.getElem?_map, List.getElem?_range hqLt, Option.map_some, Option.bind_some,
      List.getElem?_range hrLt, Option.some.injEq] at hfl
    dsimp only
    rw [hfl, List.getElem_map]
    let i := k / 8
    let r := k % 8
    have hsum : (List.range 8).foldl (fun acc j => acc + (bits.getD (8 * i + j) 0 % 2) * 2 ^ j) 0 =
        bits.getD (8 * i) 0 % 2 + (bits.getD (8 * i + 1) 0 % 2) * 2 +
        (bits.getD (8 * i + 2) 0 % 2) * 4 + (bits.getD (8 * i + 3) 0 % 2) * 8 +
        (bits.getD (8 * i + 4) 0 % 2) * 16 + (bits.getD (8 * i + 5) 0 % 2) * 32 +
        (bits.getD (8 * i + 6) 0 % 2) * 64 + (bits.getD (8 * i + 7) 0 % 2) * 128 := by
      rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp
    rw [hsum]
    have hex := byte8_bit_extract
      (bits.getD (8 * i) 0 % 2) (bits.getD (8 * i + 1) 0 % 2)
      (bits.getD (8 * i + 2) 0 % 2) (bits.getD (8 * i + 3) 0 % 2)
      (bits.getD (8 * i + 4) 0 % 2) (bits.getD (8 * i + 5) 0 % 2)
      (bits.getD (8 * i + 6) 0 % 2) (bits.getD (8 * i + 7) 0 % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have htoN : (UInt8.ofNat
        (bits.getD (8 * i) 0 % 2 + (bits.getD (8 * i + 1) 0 % 2) * 2 +
        (bits.getD (8 * i + 2) 0 % 2) * 4 + (bits.getD (8 * i + 3) 0 % 2) * 8 +
        (bits.getD (8 * i + 4) 0 % 2) * 16 + (bits.getD (8 * i + 5) 0 % 2) * 32 +
        (bits.getD (8 * i + 6) 0 % 2) * 64 + (bits.getD (8 * i + 7) 0 % 2) * 128)).toNat =
        bits.getD (8 * i) 0 % 2 + (bits.getD (8 * i + 1) 0 % 2) * 2 +
        (bits.getD (8 * i + 2) 0 % 2) * 4 + (bits.getD (8 * i + 3) 0 % 2) * 8 +
        (bits.getD (8 * i + 4) 0 % 2) * 16 + (bits.getD (8 * i + 5) 0 % 2) * 32 +
        (bits.getD (8 * i + 6) 0 % 2) * 64 + (bits.getD (8 * i + 7) 0 % 2) * 128 := by
      rw [show ∀ n, (UInt8.ofNat n).toNat = n % 256 from fun n => BitVec.toNat_ofNat n 8]
      exact Nat.mod_eq_of_lt hex.1
    rw [htoN]
    have hget : ∀ j : Nat, j < 8 → 8 * i + j = k → bits.getD (8 * i + j) 0 = bits[k] := by
      intro j _ heq; rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl
    have hr8 : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    rcases hr8 with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
    · rw [hr0, show 2 ^ 0 = 1 from rfl, hex.2.1, ← Nat.add_zero (8 * i), hget 0 (by decide)
        (by omega)]
    · rw [hr1, show 2 ^ 1 = 2 from rfl, hex.2.2.1, hget 1 (by decide) (by omega)]
    · rw [hr2, show 2 ^ 2 = 4 from rfl, hex.2.2.2.1, hget 2 (by decide) (by omega)]
    · rw [hr3, show 2 ^ 3 = 8 from rfl, hex.2.2.2.2.1, hget 3 (by decide) (by omega)]
    · rw [hr4, show 2 ^ 4 = 16 from rfl, hex.2.2.2.2.2.1, hget 4 (by decide) (by omega)]
    · rw [hr5, show 2 ^ 5 = 32 from rfl, hex.2.2.2.2.2.2.1, hget 5 (by decide) (by omega)]
    · rw [hr6, show 2 ^ 6 = 64 from rfl, hex.2.2.2.2.2.2.2.1, hget 6 (by decide) (by omega)]
    · rw [hr7, show 2 ^ 7 = 128 from rfl, hex.2.2.2.2.2.2.2.2, hget 7 (by decide) (by omega)]

private theorem bits12_reconstruct (x : Nat) (hx : x < 4096) :
    (List.range 12).foldl (fun acc j => acc + ((x / 2 ^ j) % 2) * 2 ^ j) 0 = x := by
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]; simp; omega

private theorem byteEncode12_length (f : Poly) : (byteEncode 12 f).length = 384 := by
  unfold byteEncode bitsToBytes
  rw [List.length_map, List.length_range,
    flatten_const_len 12 _ (fun xs hxs => by
      simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
  simp [mlkemN]

private theorem byteDecode12_byteEncode12 (f : Poly) (hf : polyCanonical f) :
    byteDecode 12 (byteEncode 12 f) = f := by
  unfold byteDecode byteEncode
  rw [show 32 * 12 = 384 from rfl]
  have hbitsL : (((List.range mlkemN).map fun i =>
      (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).length = 3072 := by
    rw [flatten_const_len 12 _ (fun xs hxs => by
      simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
    simp [mlkemN]
  have hbeL : (bitsToBytes (((List.range mlkemN).map fun i =>
      (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten)).length = 384 := by
    unfold bitsToBytes; rw [List.length_map, List.length_range, hbitsL]
  rw [← hbeL, List.take_length, bytesToBits_bitsToBytes _ (by rw [hbitsL])]
  apply List.ext_getElem
  · simp [hf.1]
  · intro i h1 h2
    have hi : i < mlkemN := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, beq_self_eq_true, ↓reduceIte]
    have hbit : ∀ j < 12,
        ((((List.range mlkemN).map fun i =>
            (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).map (· % 2)).getD
          (12 * i + j) 0 = (f.getD i 0 / 2 ^ j) % 2 := by
      intro j hj
      have hfl := flatten_const_getElem? 12 (by decide)
        ((List.range mlkemN).map fun i => (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2)
        (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)
        (12 * i + j)
      have hdiv : (12 * i + j) / 12 = i := by omega
      have hmod : (12 * i + j) % 12 = j := by omega
      rw [hdiv, hmod] at hfl
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.bind_some,
        List.getElem?_range hj] at hfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hfl, Option.map_some, Option.getD_some,
        Nat.mod_mod]
    have hfold : (List.range 12).foldl (fun acc j =>
        acc + ((((List.range mlkemN).map fun i =>
          (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).map (· % 2)).getD
            (12 * i + j) 0 * 2 ^ j) 0 =
        (List.range 12).foldl (fun acc j => acc + ((f.getD i 0 / 2 ^ j) % 2) * 2 ^ j) 0 := by
      have hgo : ∀ (js : List Nat) (a : Nat), (∀ j ∈ js, j < 12) →
          js.foldl (fun acc j =>
            acc + ((((List.range mlkemN).map fun i =>
              (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).map (· % 2)).getD
                (12 * i + j) 0 * 2 ^ j) a =
          js.foldl (fun acc j => acc + ((f.getD i 0 / 2 ^ j) % 2) * 2 ^ j) a := by
        intro js; induction js with
        | nil => intro _ _; rfl
        | cons j jt ihj =>
          intro a hmem
          rw [List.foldl_cons, List.foldl_cons, hbit j (hmem j (List.mem_cons_self ..))]
          exact ihj _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      exact hgo (List.range 12) 0 (fun j hj => List.mem_range.mp hj)
    have hfi := hf.2 i hi
    have hq : mlkemQ = 3329 := rfl
    rw [hfold, bits12_reconstruct (f.getD i 0) (by omega), Nat.mod_eq_of_lt hfi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

private theorem vecByteDecode12_vecByteEncode12 (s : PolyVec) (hs : vecCanonical s) :
    vecByteDecode 12 (vecByteEncode 12 s) = s := by
  have hsEq : s = [s.getD 0 polyZero, s.getD 1 polyZero, s.getD 2 polyZero] := by
    match s, hs.1 with
    | [a, b, c], _ => rfl
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [mlkemK] at h
  unfold vecByteDecode vecByteEncode
  simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, show 32 * 12 = 384 from rfl,
    Nat.zero_mul, show 2 * 384 = 768 from rfl, List.drop_zero]
  let e0 := byteEncode 12 (s.getD 0 polyZero)
  let e1 := byteEncode 12 (s.getD 1 polyZero)
  let e2 := byteEncode 12 (s.getD 2 polyZero)
  have hl0 : e0.length = 384 := byteEncode12_length _
  have hl1 : e1.length = 384 := byteEncode12_length _
  have hl2 : e2.length = 384 := byteEncode12_length _
  have ht0 : (e0 ++ (e1 ++ e2)).take 384 = e0 := by
    rw [List.take_append_of_le_length (by omega), ← hl0, List.take_length]
  have ht1 : ((e0 ++ (e1 ++ e2)).drop 384).take 384 = e1 := by
    rw [List.drop_append, hl0, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), ← hl1, List.take_length]
  have ht2 : ((e0 ++ (e1 ++ e2)).drop 768).take 384 = e2 := by
    rw [← List.append_assoc, List.drop_append, List.length_append, hl0, hl1, Nat.sub_self,
      List.drop_zero, List.drop_of_length_le (by rw [List.length_append]; omega), List.nil_append,
      ← hl2, List.take_length]
  rw [ht0, ht1, ht2, byteDecode12_byteEncode12 _ (hs.2 0 (by decide)),
    byteDecode12_byteEncode12 _ (hs.2 1 (by decide)),
    byteDecode12_byteEncode12 _ (hs.2 2 (by decide)), ← hsEq]

private theorem byteDecode_bound (d : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 10) (bs : List UInt8) :
    polyBound (2 ^ d) (byteDecode d bs) := by
  refine ⟨by simp [byteDecode], fun i hi => ?_⟩
  unfold byteDecode
  have hne : (d == 12) = false := by rcases hd with rfl | rfl | rfl <;> rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

private theorem ct_slice_split (p : BitVec 64) (ct : List UInt8) (hl : ct.length = 1088) :
    Eq (ct.At p) =
      (Eq ((ct.take 320).At p) ⋆
        Eq (((ct.drop 320).take 320).At (p + 320#64)) ⋆
        Eq (((ct.drop 640).take 320).At (p + 640#64)) ⋆
        Eq ((ct.drop 960).At (p + 960#64))) := by
  have h1 : ct = ct.take 320 ++ ((ct.drop 320).take 320 ++
      ((ct.drop 640).take 320 ++ ct.drop 960)) := by
    calc ct = ct.take 320 ++ ct.drop 320 := (List.take_append_drop 320 ct).symm
      _ = ct.take 320 ++ ((ct.drop 320).take 320 ++ (ct.drop 320).drop 320) :=
          congrArg (ct.take 320 ++ ·) (List.take_append_drop 320 (ct.drop 320)).symm
      _ = ct.take 320 ++ ((ct.drop 320).take 320 ++
            ((ct.drop 640).take 320 ++ (ct.drop 640).drop 320)) := by
          rw [List.drop_drop, show 320 + 320 = 640 from rfl]
          exact congrArg (fun x => ct.take 320 ++ ((ct.drop 320).take 320 ++ x))
            (List.take_append_drop 320 (ct.drop 640)).symm
      _ = ct.take 320 ++ ((ct.drop 320).take 320 ++
            ((ct.drop 640).take 320 ++ ct.drop 960)) := by rw [List.drop_drop]
  have hl0 : (ct.take 320).length = 320 := by rw [List.length_take, hl]; rfl
  have hl1 : ((ct.drop 320).take 320).length = 320 := by
    rw [List.length_take, List.length_drop, hl]; rfl
  have hl2 : ((ct.drop 640).take 320).length = 320 := by
    rw [List.length_take, List.length_drop, hl]; rfl
  have hl3 : (ct.drop 960).length = 128 := by rw [List.length_drop, hl]
  have ha1 := Mem.At_append_sep ((ct.drop 640).take 320) (ct.drop 960) (p + 640#64) (by omega)
  have ha2 := Mem.At_append_sep ((ct.drop 320).take 320)
    ((ct.drop 640).take 320 ++ ct.drop 960) (p + 320#64) (by rw [List.length_append]; omega)
  have ha3 := Mem.At_append_sep (ct.take 320)
    ((ct.drop 320).take 320 ++ ((ct.drop 640).take 320 ++ ct.drop 960)) p
    (by rw [List.length_append, List.length_append]; omega)
  rw [hl2] at ha1; rw [hl1] at ha2; rw [hl0] at ha3
  rw [BitVec.add_assoc, show (640#64 : BitVec 64) + 320#64 = 960#64 from rfl] at ha1
  rw [BitVec.add_assoc, show (320#64 : BitVec 64) + 320#64 = 640#64 from rfl] at ha2
  calc Eq (ct.At p)
      = Eq ((ct.take 320 ++ ((ct.drop 320).take 320 ++
          ((ct.drop 640).take 320 ++ ct.drop 960))).At p) :=
        congrArg (fun l => Eq (l.At p)) h1
    _ = _ := by rw [ha3, ha2, ha1]; simp only [sep_assoc]

/-! ## 2. Reusable In-Place `polyDecompress` / `polyCompress` Loop Helpers -/

private def mapPrefix (orig target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else orig.getD i 0

private theorem mapPrefix_zero (orig target : Poly) (hl : orig.length = mlkemN) :
    mapPrefix orig target 0 = orig := by
  unfold mapPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem mapPrefix_full (orig target : Poly) (hl : target.length = mlkemN) :
    mapPrefix orig target mlkemN = target := by
  unfold mapPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hi : i < mlkemN := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem mapPrefix_step (orig target : Poly) (k : Nat) (hk : k < mlkemN) :
    (mapPrefix orig target k).set k (target.getD k 0) = mapPrefix orig target (k + 1) := by
  unfold mapPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases hik : i = k
    · subst hik; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm hik)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

private theorem wpRoInd_scalar_map_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    {fnName : Sym} {S : Spec [i16, i32] [i16]} (hFn : Γ.Has fnName S)
    {slotPtr : BitVec 64} {dBv : BitVec 32} {f : Poly} {g : Nat → Nat}
    {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hfL : f.length = mlkemN)
    (hcall : ∀ (x : BitVec 16) (i : Nat) (ml : Mem 64) (Q' : Post [i16]) (X' : XPost),
      i < mlkemN → x = BitVec.ofNat 16 (f.getD i 0) →
      Q' (BitVec.ofNat 16 (g (f.getD i 0)), ()) ml → S (x, dBv, ()) ml Q' X')
    (hm0 : (ScalarMem slotPtr f ⋆ Rest) m0) (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ m', (ScalarMem slotPtr (f.map g) ⋆ Rest) m' → m'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (256 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm (2 : BitVec 64), ()) } fun off =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var slotPtr, .var off.1, ()) } fun a =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.1, .imm (2 : BitVec 64), ()) } fun off2 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var slotPtr, .var off2.1, ()) } fun a2 =>
                    .load i16 (.var a2.1) fun v =>
                      .call (as := [i16, i32]) (bs := [i16]) fnName
                        (Arg.var v, Arg.imm dBv, ()) fun r =>
                        .store (t := i16) (.var r.1) (.var a.1)
                          (.let_ { sig := [i32], code := .sext 32 64,
                                   args := (.imm (1 : BitVec 32), ()) } fun one =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var p.1, .var one.1, ()) } fun n =>
                              .jump Js.1 (.var n.1, ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  let target := f.map g
  have htargetL : target.length = mlkemN := by simp [target, hfL]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ ml.inter ro.mem = ∅ ∧
    (ScalarMem slotPtr (mapPrefix f target i.toNat) ⋆ Rest) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m0 ⟨Nat.zero_le _, hd0, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, mapPrefix_zero f target hfL]; exact hm0⟩
  · rcases hI with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt256 : i.toNat < 256 := hiLt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hm2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hcurL : (mapPrefix f target i.toNat).length = mlkemN := by simp [mapPrefix]
      have hcurGet : (mapPrefix f target i.toNat).getD i.toNat 0 = f.getD i.toNat 0 := by
        unfold mapPrefix
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by exact hiLt256 : i.toNat < mlkemN), Option.map_some,
          Option.getD_some, Nat.lt_irrefl, ↓reduceIte]
      have htargetGet : target.getD i.toNat 0 = g (f.getD i.toNat 0) := by
        dsimp only [target]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hfL]; exact hiLt256), Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hfL]; exact hiLt256),
          Option.getD_some]
      have hld := load_scalar_at ro i.toNat (by rw [hcurL]; exact hiLt256) hml
      rw [hcurGet] at hld
      obtain ⟨hst, hml'⟩ := store_scalar_at (f := mapPrefix f target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt256) hml
      rw [mapPrefix_step f target i.toNat hiLt256] at hml'
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2]; exact hld) ?_
      refine wpRoInd_call_m hFn (hcall _ i.toNat ml _ X hiLt256 rfl ?_)
      rw [← htargetGet]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ih (i + 1#64, ()) _ hdec
        ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdl hst, by rw [hi1Eq]; exact hml'⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, mapPrefix_full f target htargetL] at hml
      exact hk ml hml hdl

private theorem wpRoInd_decrypt_u_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hDec10 : Γ.Has "mlkem_scalar_decode_10" mlkemScalarDecode10Spec)
    (hDecomp : Γ.Has "mlkem_decompress" mlkemDecompressSpec)
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    {uPtr ctPtr : BitVec 64} {ct : List UInt8} {LoopRest : Mem 64 → Prop} {m0 : Mem 64}
    (hctL' : ct.length = 1088) (hro : MlKemFullRoMem ro)
    (hm0 : (region uPtr bsslMlKemVecBytes ⋆ Eq (ct.At ctPtr) ⋆ LoopRest) m0)
    (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ ml,
      (VecMem uPtr (vecNtt (vecDecompress mlkemDu
        (vecByteDecode mlkemDu (ct.take (32 * mlkemDu * mlkemK))))) ⋆
        Eq (ct.At ctPtr) ⋆ LoopRest) ml →
      ml.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (3 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o1 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var uPtr, .var o1.1, ()) } fun a1 =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.1, .imm (320 : BitVec 64), ()) } fun o2 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var ctPtr, .var o2.1, ()) } fun a2 =>
                    .call (as := [i64, i64]) (bs := []) "mlkem_scalar_decode_10"
                      (Arg.var a1.1, Arg.var a2.1, ()) fun _ =>
                      .group (sig := [[i64]])
                        (fun Jk => .cons (fun kp =>
                          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                  args := (.var kp.1, .imm (256 : BitVec 64), ()) } fun ck =>
                          .jnz (.var ck.1)
                            (.let_ { sig := [i64, i64], code := .mul i64,
                                     args := (.var p.1, .imm (512 : BitVec 64), ()) } fun lo1 =>
                              .let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var uPtr, .var lo1.1, ()) } fun lv1 =>
                                .let_ { sig := [i64, i64], code := .mul i64,
                                        args := (.var kp.1, .imm (2 : BitVec 64), ()) } fun lo2 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var lv1.1, .var lo2.1, ()) } fun la =>
                                    .let_ { sig := [i64, i64], code := .mul i64,
                                            args := (.var p.1, .imm (512 : BitVec 64), ()) }
                                      fun ro1 =>
                                      .let_ { sig := [i64, i64], code := .add i64,
                                              args := (.var uPtr, .var ro1.1, ()) } fun rv1 =>
                                        .let_ { sig := [i64, i64], code := .mul i64,
                                                args := (.var kp.1, .imm (2 : BitVec 64), ()) }
                                          fun ro2 =>
                                          .let_ { sig := [i64, i64], code := .add i64,
                                                  args := (.var rv1.1, .var ro2.1, ()) } fun ra =>
                                            .load i16 (.var ra.1) fun v =>
                                              .call (as := [i16, i32]) (bs := [i16])
                                                "mlkem_decompress"
                                                (Arg.var v, Arg.imm (10 : BitVec 32), ()) fun r =>
                                                .store (t := i16) (.var r.1) (.var la.1)
                                                  (.let_ { sig := [i32], code := .sext 32 64,
                                                           args := (.imm (1 : BitVec 32), ()) }
                                                    fun o =>
                                                    .let_ { sig := [i64, i64], code := .add i64,
                                                            args := (.var kp.1, .var o.1, ()) }
                                                      fun kn => .jump Jk.1 (.var kn.1, ())))
                            (.let_ { sig := [i64, i64], code := .mul i64,
                                     args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o3 =>
                              .let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var uPtr, .var o3.1, ()) } fun a3 =>
                                .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_ntt"
                                  (Arg.var a3.1, ()) fun _ =>
                                  .let_ { sig := [i32], code := .sext 32 64,
                                          args := (.imm (1 : BitVec 32), ()) } fun oi =>
                                    .let_ { sig := [i64, i64], code := .add i64,
                                            args := (.var p.1, .var oi.1, ()) } fun ni =>
                                      .jump Js.1 (.var ni.1, ()))) .nil)
                        (fun Jk => .jump Jk.1 (.imm (0 : BitVec 64), ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  let uSlice (r : Nat) : List UInt8 := (ct.drop (320 * r)).take 320
  have huSliceL : ∀ r < 3, (uSlice r).length = 320 := fun r hr => by
    dsimp only [uSlice]; rw [List.length_take, List.length_drop, hctL']; omega
  let uHatPoly (r : Nat) : Poly := ntt (polyDecompress 10 (byteDecode 10 (uSlice r)))
  let uHat : PolyVec := [uHatPoly 0, uHatPoly 1, uHatPoly 2]
  have huHatRef : uHat =
      vecNtt (vecDecompress mlkemDu
        (vecByteDecode mlkemDu (ct.take (32 * mlkemDu * mlkemK)))) := by
    unfold vecNtt vecDecompress vecByteDecode
    simp only [mlkemDu, mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
      List.map_nil, show 32 * 10 = 320 from rfl, show 32 * 10 * 3 = 960 from rfl,
      Nat.zero_mul, show 2 * 320 = 640 from rfl, List.drop_zero]
    have h0 : (ct.take 960).take 320 = uSlice 0 := by
      dsimp only [uSlice]; rw [List.take_take, Nat.mul_zero, List.drop_zero]; rfl
    have h1 : ((ct.take 960).drop 320).take 320 = uSlice 1 := by
      dsimp only [uSlice]; rw [List.drop_take, List.take_take]; rfl
    have h2 : ((ct.take 960).drop 640).take 320 = uSlice 2 := by
      dsimp only [uSlice]; rw [List.drop_take, List.take_take]; rfl
    rw [h0, h1, h2]
  rw [region_vec_split uPtr] at hm0
  let uSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (uPtr + BitVec.ofNat 64 (512 * r)) (uHatPoly r)
    else region (uPtr + BitVec.ofNat 64 (512 * r)) bsslMlKemScalarBytes
  let InvU : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 3 ∧ ml.inter ro.mem = ∅ ∧
    (uSlot 0 i.toNat ⋆ uSlot 1 i.toNat ⋆ uSlot 2 i.toNat ⋆ Eq (ct.At ctPtr) ⋆ LoopRest) ml
  refine wpRoInd_loop_inv InvU (fun (i, ()) _ => 3 - i.toNat) (fun JU hJU => ?_)
    (fun JU (i, ()) ml hIU ihU => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJU (0#64, ()) m0 ⟨Nat.zero_le _, hd0, ?_⟩
    dsimp only [uSlot]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
      BitVec.add_zero]
    fperm hm0
  · rcases hIU with ⟨hile, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 3#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt3 : i.toNat < 3 := hiLt
      have hci : BitVec.ult i (3 : BitVec 64) = true := by simp [BitVec.ult, hiLt3]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
      have h512 : i * (512 : BitVec 64) = BitVec.ofNat 64 (512 * i.toNat) := by
        have h5 : (512 : BitVec 64).toNat = 512 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 512 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 512 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have h320 : i * (320 : BitVec 64) = BitVec.ofNat 64 (320 * i.toNat) := by
        have h3 : (320 : BitVec 64).toNat = 320 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h3, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 320 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 320 * i.toNat < 2 ^ 64), Nat.mul_comm]
      let slotPtr := uPtr + BitVec.ofNat 64 (512 * i.toNat)
      let ctSlotPtr := ctPtr + BitVec.ofNat 64 (320 * i.toNat)
      have hfocus : ∃ (OtherU OtherCt : Mem 64 → Prop),
          (region slotPtr bsslMlKemScalarBytes ⋆ Eq ((uSlice i.toNat).At ctSlotPtr) ⋆
            OtherU ⋆ OtherCt ⋆ LoopRest) ml ∧
          (∀ m', (ScalarMem slotPtr (uHatPoly i.toNat) ⋆ Eq ((uSlice i.toNat).At ctSlotPtr) ⋆
            OtherU ⋆ OtherCt ⋆ LoopRest) m' →
            (uSlot 0 (i.toNat + 1) ⋆ uSlot 1 (i.toNat + 1) ⋆ uSlot 2 (i.toNat + 1) ⋆
              Eq (ct.At ctPtr) ⋆ LoopRest) m') := by
        rw [ct_slice_split ctPtr ct hctL'] at hml
        have h3 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases h3 with h | h | h
        · refine ⟨uSlot 1 0 ⋆ uSlot 2 0,
            Eq (((ct.drop 320).take 320).At (ctPtr + 320#64)) ⋆
              Eq (((ct.drop 640).take 320).At (ctPtr + 640#64)) ⋆
              Eq ((ct.drop 960).At (ctPtr + 960#64)), ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hml ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, List.drop_zero,
              Nat.lt_irrefl, ↓reduceIte] at hml ⊢; fperm hml
          · rw [ct_slice_split ctPtr ct hctL']
            dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, List.drop_zero,
              show 0 < 0 + 1 from by decide, show ¬ (1 < 0 + 1) from by decide,
              show ¬ (2 < 0 + 1) from by decide, Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨uSlot 0 1 ⋆ uSlot 2 1,
            Eq ((ct.take 320).At ctPtr) ⋆
              Eq (((ct.drop 640).take 320).At (ctPtr + 640#64)) ⋆
              Eq ((ct.drop 960).At (ctPtr + 960#64)), ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hml ⊢
            simp only [h, show 320 * 1 = 320 from rfl, show ¬ (1 < 1) from by decide,
              ↓reduceIte] at hml ⊢; fperm hml
          · rw [ct_slice_split ctPtr ct hctL']
            dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, show 320 * 1 = 320 from rfl, show 0 < 1 from by decide,
              show 0 < 1 + 1 from by decide, show 1 < 1 + 1 from by decide,
              show ¬ (2 < 1) from by decide, show ¬ (2 < 1 + 1) from by decide,
              ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨uSlot 0 2 ⋆ uSlot 1 2,
            Eq ((ct.take 320).At ctPtr) ⋆
              Eq (((ct.drop 320).take 320).At (ctPtr + 320#64)) ⋆
              Eq ((ct.drop 960).At (ctPtr + 960#64)), ?_, fun m' hm' => ?_⟩
          · dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hml ⊢
            simp only [h, show 320 * 2 = 640 from rfl, show ¬ (2 < 2) from by decide,
              ↓reduceIte] at hml ⊢; fperm hml
          · rw [ct_slice_split ctPtr ct hctL']
            dsimp only [uSlot, uSlice, slotPtr, ctSlotPtr] at hm' ⊢
            simp only [h, show 320 * 2 = 640 from rfl, show 0 < 2 from by decide,
              show 1 < 2 from by decide, show 0 < 2 + 1 from by decide,
              show 1 < 2 + 1 from by decide, show 2 < 2 + 1 from by decide,
              ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨OtherU, OtherCt, hmlF, hUnfocus⟩ := hfocus
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestD10 : Mem 64 → Prop :=
        Eq ((uSlice i.toNat).At ctSlotPtr) ⋆ OtherU ⋆ OtherCt ⋆ LoopRest
      let RestD10_2 : Mem 64 → Prop := OtherU ⋆ OtherCt ⋆ LoopRest
      have hml_d0 : (region slotPtr bsslMlKemScalarBytes ⋆ RestD10) ml := by
        dsimp only [RestD10]; fperm hmlF
      have hsd_ct : ((uSlice i.toNat).At ctSlotPtr).inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split (P := Eq ((uSlice i.toNat).At ctSlotPtr))
          (Q := region slotPtr bsslMlKemScalarBytes ⋆ RestD10_2)
          (by dsimp only [RestD10_2]; fperm hmlF) hdl
        rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
      have hml_d1 : (region slotPtr bsslMlKemScalarBytes ⋆ Eq ((uSlice i.toNat).At ctSlotPtr) ⋆
          (fun mf => RestD10_2 mf ∧ mf.inter ro.mem = ∅)) ml := by
        have h1 : ((region slotPtr bsslMlKemScalarBytes ⋆ Eq ((uSlice i.toNat).At ctSlotPtr)) ⋆
            RestD10_2) ml := by dsimp only [RestD10_2]; fperm hmlF
        have h2 := sep_inter_empty_split h1 hdl
        have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
      refine wpRoInd_call_m hDec10 ⟨uSlice i.toNat, fun mf => RestD10_2 mf ∧ mf.inter ro.mem = ∅,
        huSliceL i.toNat hiLt3, by dsimp only [Arg.val]; rw [h512, h320]; exact hml_d1,
        fun m1 hm1 => ?_⟩
      dsimp only [Arg.val] at hm1; rw [h512, h320] at hm1
      have hdecB : polyBound 1024 (byteDecode 10 (uSlice i.toNat)) :=
        byteDecode_bound 10 (Or.inr (Or.inr rfl)) (uSlice i.toNat)
      have hm1_join : (ScalarMem slotPtr (byteDecode 10 (uSlice i.toNat)) ⋆
          (fun mf => RestD10 mf ∧ mf.inter ro.mem = ∅)) m1 := by
        have h1 : ((Eq ((uSlice i.toNat).At ctSlotPtr) ⋆
            (fun mf => RestD10_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            ScalarMem slotPtr (byteDecode 10 (uSlice i.toNat))) m1 := by fperm hm1
        have hrep : ∀ mf, (Eq ((uSlice i.toNat).At ctSlotPtr) ⋆
            (fun mr => RestD10_2 mr ∧ mr.inter ro.mem = ∅)) mf →
            RestD10 mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_inter_empty_join
            (sep_mono (fun _ h => ⟨h, by subst h; exact hsd_ct⟩) hmf)
          exact ⟨by dsimp only [RestD10, RestD10_2] at h2 ⊢; fperm h2.1, h2.2⟩
        have h2 := sep_mono hrep h1; fperm h2
      obtain ⟨hm1_plain, hd1⟩ := mlkem_region_update_inter hml_d0 hdl
        (fun _ h => scalar_to_region512 hdecB.1 h) hm1_join
      let fDec := byteDecode 10 (uSlice i.toNat)
      let fDecomp := polyDecompress 10 fDec
      have hfDecompCan : polyCanonical fDecomp :=
        polyDecompress_canonical 10 (Or.inr (Or.inr rfl)) fDec hdecB
      let InvK : Tup Val [i64] → Mem 64 → Prop := fun (k, ()) mk =>
        k.toNat ≤ 256 ∧ mk.inter ro.mem = ∅ ∧
        (ScalarMem slotPtr (mapPrefix fDec fDecomp k.toNat) ⋆ RestD10) mk
      refine wpRoInd_loop_inv InvK (fun (k, ()) _ => 256 - k.toNat) (fun JK hJK => ?_)
        (fun JK (k, ()) mk hIK ihK => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJK (0#64, ()) m1 ⟨Nat.zero_le _, hd1, by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, mapPrefix_zero fDec fDecomp hdecB.1]
          exact hm1_plain⟩
      · rcases hIK with ⟨hkle, hdk, hmk⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hklt : k < 256#64
        · obtain ⟨hkLt, hk1Eq, hk1Le, hkDec⟩ := bv_step_lt hklt
          have hkLt256 : k.toNat < 256 := hkLt
          have hck : BitVec.ult k (256 : BitVec 64) = true := by simp [BitVec.ult, hkLt256]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hck] at hf; cases hf)
          have hkm2 : k * (2 : BitVec 64) = BitVec.ofNat 64 (2 * k.toNat) := by
            have h2n : (2 : BitVec 64).toNat = 2 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.toNat * 2 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * k.toNat < 2 ^ 64), Nat.mul_comm]
          have hcurL : (mapPrefix fDec fDecomp k.toNat).length = mlkemN := by simp [mapPrefix]
          have hcurGet : (mapPrefix fDec fDecomp k.toNat).getD k.toNat 0 = fDec.getD k.toNat 0 := by
            unfold mapPrefix
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range (by exact hkLt256 : k.toNat < mlkemN), Option.map_some,
              Option.getD_some, Nat.lt_irrefl, ↓reduceIte]
          have hdecGet : fDecomp.getD k.toNat 0 = decompress 10 (fDec.getD k.toNat 0) := by
            dsimp only [fDecomp, polyDecompress]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by rw [hdecB.1]; exact hkLt256), Option.map_some,
              Option.getD_some, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hdecB.1]; exact hkLt256), Option.getD_some]
          have hld := load_scalar_at ro k.toNat (by rw [hcurL]; exact hkLt256) hmk
          rw [hcurGet] at hld
          obtain ⟨hst, hmk'⟩ := store_scalar_at (f := mapPrefix fDec fDecomp k.toNat) k.toNat
            (fDecomp.getD k.toNat 0) (by rw [hcurL]; exact hkLt256) hmk
          rw [mapPrefix_step fDec fDecomp k.toNat hkLt256] at hmk'
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [h512, hkm2]; exact hld) ?_
          refine wpRoInd_call_m hDecomp ?_
          dsimp only [mlkemDecompressSpec, vals, Arg.val]
          have h10n : (10 : BitVec 32).toNat = 10 := rfl
          have hfkB : fDec.getD k.toNat 0 < 1024 := hdecB.2 k.toNat hkLt256
          have hfkToN : (BitVec.ofNat 16 (fDec.getD k.toNat 0)).toNat = fDec.getD k.toNat 0 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine ⟨Or.inr (Or.inr h10n), by rw [hfkToN, h10n]; exact hfkB, ?_⟩
          rw [h10n, hfkToN, ← hdecGet]
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [h512, hkm2]; exact hst) ?_
          dsimp only [Arg.val]; rw [h512, hkm2]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hk1_eq : k + BitVec.signExtend 64 (1 : BitVec 32) = k + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hk1_eq]
          exact ihK (k + 1#64, ()) _ hkDec
            ⟨hk1Le, storeMem_inter_eq_empty_of_disjoint hdk hst, by rw [hk1Eq]; exact hmk'⟩
        · have hkEq : k.toNat = 256 := bv_eq_of_le_not_lt hkle hklt
          have hck : BitVec.ult k (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hck] at ht; cases ht)
            (fun _ => ?_)
          rw [hkEq, show (256 : Nat) = mlkemN from rfl,
            mapPrefix_full fDec fDecomp hfDecompCan.1] at hmk
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hNtt ⟨fDecomp, RestD10, hfDecompCan, hro.1, hdk,
            by dsimp only [Arg.val]; rw [h512]; exact hmk, fun m2 hm2 hd2 => ?_⟩
          dsimp only [Arg.val] at hm2; rw [h512] at hm2
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          exact ihU (i + 1#64, ()) m2 hdec
            ⟨hi1Le, hd2, by
              rw [hi1Eq]
              exact hUnfocus m2 (by dsimp only [RestD10] at hm2; fperm hm2)⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hlt
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      have hmVecU : (VecMem uPtr uHat ⋆ Eq (ct.At ctPtr) ⋆ LoopRest) ml := by
        rw [hiEq] at hml
        dsimp only [uSlot, VecMem, uHat] at hml ⊢
        simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
          BitVec.add_zero, show 0 < 3 from by decide, show 1 < 3 from by decide,
          show 2 < 3 from by decide, ↓reduceIte] at hml
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        fperm hml
      rw [huHatRef] at hmVecU
      exact hk ml hmVecU hdl

/-! ## 3. Main Proof: `mlkem_decrypt_cpa_wp` -/

/-- WP soundness proof for `mlkem_decrypt_cpa` against `mlkemDecryptCpaSpec`. -/
public theorem mlkem_decrypt_cpa_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec10 : Γ.Has "mlkem_scalar_decode_10" mlkemScalarDecode10Spec)
    (hDecomp : Γ.Has "mlkem_decompress" mlkemDecompressSpec)
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    (hMc : Γ.Has "mlkem_vec_mulcache_compute" (mlkemVecMulcacheComputeSpec ro))
    (hDec4 : Γ.Has "mlkem_scalar_decode_4" mlkemScalarDecode4Spec)
    (hInner : Γ.Has "mlkem_scalar_inner_product" mlkemScalarInnerProductSpec)
    (hInvNtt : Γ.Has "bssl_mlkem_scalar_inverse_ntt" (bsslMlkemScalarInverseNttSpec ro))
    (hSub : Γ.Has "mlkem_scalar_sub" mlkemScalarSubSpec)
    (hComp : Γ.Has "mlkem_compress" mlkemCompressSpec)
    (hEnc1 : Γ.Has "mlkem_scalar_encode_1" mlkemScalarEncode1Spec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, mlkemDecryptCpaSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_decrypt_cpa_body xs m Q X := by
  rintro ⟨outPtr, privPtr, ctPtr, ⟨⟩⟩ m Q X
    ⟨dk, ct, pt, t, rho, pkHash, mat, s, fo, R, hPriv, hctL, hdecRef, hro, hd0, hm0, hQ⟩
  -- Unpack kpkeDecrypt
  have hctL' : ct.length = 1088 := hctL
  have hdkPkeL : (dk.take mlkem768DkPkeBytes).length = mlkem768DkPkeBytes := by
    rw [List.length_take, hPriv.1]; rfl
  unfold kpkeDecrypt at hdecRef
  simp only [hdkPkeL, hctL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at hdecRef
  -- Rewrite sHat = vecByteDecode 12 (dk.take 1152) = s
  have hsHatEq : vecByteDecode 12 (dk.take mlkem768DkPkeBytes) = s := by
    rw [← hPriv.2.2.1]; exact vecByteDecode12_vecByteEncode12 s hPriv.2.1
  rw [hsHatEq] at hdecRef
  subst hdecRef
  unfold Func.wpRoInd mlkem_decrypt_cpa_body
  dsimp only
  -- 4 stackallocs (> 256 B -> each zero-inits via wpRoInd_zero_mem_loop!)
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun uPtr bsU _ hbsUL
    hbsUDisj m_u hm_u doneU hDoneU => ?_
  obtain ⟨hm_u0, hd_u0⟩ := stackalloc_region_disj hbsUL hd0 hbsUDisj hm_u
  refine wpRoInd_zero_mem_loop 1536 (by decide) hm_u0 hd_u0 fun m_u1 hm_u1 hd_u1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun ucPtr bsUc _ hbsUcL
    hbsUcDisj m_uc hm_uc doneUc hDoneUc => ?_
  obtain ⟨hm_uc0, hd_uc0⟩ := stackalloc_region_disj hbsUcL hd_u1 hbsUcDisj hm_uc
  refine wpRoInd_zero_mem_loop 768 (by decide) hm_uc0 hd_uc0 fun m_uc1 hm_uc1 hd_uc1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun vPtr bsV _ hbsVL
    hbsVDisj m_v hm_v doneV hDoneV => ?_
  obtain ⟨hm_v0, hd_v0⟩ := stackalloc_region_disj hbsVL hd_uc1 hbsVDisj hm_v
  refine wpRoInd_zero_mem_loop 512 (by decide) hm_v0 hd_v0 fun m_v1 hm_v1 hd_v1 => ?_
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun mkPtr bsMk _ hbsMkL
    hbsMkDisj m_mk hm_mk doneMk hDoneMk => ?_
  obtain ⟨hm_mk0, hd_mk0⟩ := stackalloc_region_disj hbsMkL hd_v1 hbsMkDisj hm_mk
  refine wpRoInd_zero_mem_loop 512 (by decide) hm_mk0 hd_mk0 fun m0 hm0_mk hd0_mk => ?_
  have hm0_all : (region uPtr bsslMlKemVecBytes ⋆ region ucPtr bsslMlKemMulcacheBytes ⋆
      region vPtr bsslMlKemScalarBytes ⋆ region mkPtr bsslMlKemScalarBytes ⋆
      region outPtr 32 ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆ R) m0 := by
    rw [sep_iff] at hm0_mk; obtain ⟨mmk, mv1, rfl, hdj4, hrmk, rfl⟩ := hm0_mk
    rw [sep_iff] at hm_v1; obtain ⟨mv, muc1, rfl, hdj3, hrv, rfl⟩ := hm_v1
    rw [sep_iff] at hm_uc1; obtain ⟨muc, mu1, rfl, hdj2, hruc, rfl⟩ := hm_uc1
    rw [sep_iff] at hm_u1; obtain ⟨mu, mm, rfl, hdj1, hru, rfl⟩ := hm_u1
    have h1 := sep_iff.mpr ⟨mu, m, rfl, hdj1, hru, hm0⟩
    have h2 := sep_iff.mpr ⟨muc, mu.union m, rfl, hdj2, hruc, h1⟩
    have h3 := sep_iff.mpr ⟨mv, muc.union (mu.union m), rfl, hdj3, hrv, h2⟩
    have h4 := sep_iff.mpr ⟨mmk, mv.union (muc.union (mu.union m)), rfl, hdj4, hrmk, h3⟩
    fperm h4
  -- Loop 1: for i = 0..3: decode_10 -> decompress 10 -> ntt
  let uHat : PolyVec :=
    vecNtt (vecDecompress mlkemDu (vecByteDecode mlkemDu (ct.take (32 * mlkemDu * mlkemK))))
  have hvec3 : ∀ (a b c : Poly), polyCanonical a → polyCanonical b → polyCanonical c →
      vecCanonical [a, b, c] := fun a b c ha hb hc => by
    refine ⟨rfl, fun r hr => ?_⟩
    have hk : mlkemK = 3 := rfl
    have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have huHatCan : vecCanonical uHat := by
    dsimp only [uHat, vecNtt, vecDecompress, vecByteDecode]
    simp only [mlkemDu, mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil]
    exact hvec3 _ _ _ (ntt_canonical _) (ntt_canonical _) (ntt_canonical _)
  let LoopRest : Mem 64 → Prop :=
    region ucPtr bsslMlKemMulcacheBytes ⋆ region vPtr bsslMlKemScalarBytes ⋆
    region mkPtr bsslMlKemScalarBytes ⋆ region outPtr 32 ⋆
    MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
  refine wpRoInd_decrypt_u_loop (LoopRest := LoopRest) hDec10 hDecomp hNtt hctL' hro
    (by dsimp only [LoopRest]; fperm hm0_all) hd0_mk fun ml hmVecU hdl => ?_
  -- Step 2: mlkem_vec_mulcache_compute(&ucache, &u)
  refine wpRoInd_call_m hMc ⟨uHat,
    region vPtr bsslMlKemScalarBytes ⋆ region mkPtr bsslMlKemScalarBytes ⋆ region outPtr 32 ⋆
      MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆ R,
    huHatCan, hro.1, hdl, by dsimp only [LoopRest] at hmVecU; fperm hmVecU,
    fun m1 hm1 hd1 => ?_⟩
  -- Step 3: mlkem_scalar_decode_4(&v, ct + 960)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  have hct960 : ct = ct.take 960 ++ ct.drop 960 := (List.take_append_drop 960 ct).symm
  have hct960L : (ct.drop 960).length = 128 := by rw [List.length_drop, hctL']
  have hctAt960 := Mem.At_append_sep (ct.take 960) (ct.drop 960) ctPtr
    (by rw [List.length_take, hctL']; omega)
  rw [List.length_take, hctL', show min 960 1088 = 960 from rfl, ← hct960] at hctAt960
  rw [hctAt960] at hm1
  let RestD4 : Mem 64 → Prop :=
    Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆ Eq ((ct.take 960).At ctPtr) ⋆
    MulcacheMem ucPtr (vecMulcache uHat) ⋆ VecMem uPtr uHat ⋆
    region mkPtr bsslMlKemScalarBytes ⋆ region outPtr 32 ⋆
    MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
  let RestD4_2 : Mem 64 → Prop :=
    Eq ((ct.take 960).At ctPtr) ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆ VecMem uPtr uHat ⋆
    region mkPtr bsslMlKemScalarBytes ⋆ region outPtr 32 ⋆
    MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
  have hm1_d0 : (region vPtr bsslMlKemScalarBytes ⋆ RestD4) m1 := by
    dsimp only [RestD4]; fperm hm1
  have hsd_c2 : ((ct.drop 960).At (ctPtr + 960#64)).inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := Eq ((ct.drop 960).At (ctPtr + 960#64)))
      (Q := region vPtr bsslMlKemScalarBytes ⋆ RestD4_2) (by dsimp only [RestD4_2]; fperm hm1) hd1
    rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
  have hm1_d1 : (region vPtr bsslMlKemScalarBytes ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
      (fun mf => RestD4_2 mf ∧ mf.inter ro.mem = ∅)) m1 := by
    have h1 : ((region vPtr bsslMlKemScalarBytes ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64))) ⋆
        RestD4_2) m1 := by dsimp only [RestD4_2]; fperm hm1
    have h2 := sep_inter_empty_split h1 hd1
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hDec4 ⟨ct.drop 960, fun mf => RestD4_2 mf ∧ mf.inter ro.mem = ∅,
    hct960L, by dsimp only [Arg.val]; rw [show (960 : BitVec 64) = 960#64 from rfl]; exact hm1_d1,
    fun m2 hm2 => ?_⟩
  dsimp only [Arg.val] at hm2; rw [show (960 : BitVec 64) = 960#64 from rfl] at hm2
  have hvDecB : polyBound 16 (byteDecode 4 (ct.drop 960)) :=
    byteDecode_bound 4 (Or.inr (Or.inl rfl)) (ct.drop 960)
  have hm2_join : (ScalarMem vPtr (byteDecode 4 (ct.drop 960)) ⋆
      (fun mf => RestD4 mf ∧ mf.inter ro.mem = ∅)) m2 := by
    have h1 : ((Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
        (fun mf => RestD4_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem vPtr (byteDecode 4 (ct.drop 960))) m2 := by fperm hm2
    have hrep : ∀ mf, (Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
        (fun mr => RestD4_2 mr ∧ mr.inter ro.mem = ∅)) mf →
        RestD4 mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join
        (sep_mono (fun _ h => ⟨h, by subst h; exact hsd_c2⟩) hmf)
      exact ⟨by dsimp only [RestD4, RestD4_2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm2_plain, hd2⟩ := mlkem_region_update_inter hm1_d0 hd1
    (fun _ h => scalar_to_region512 hvDecB.1 h) hm2_join
  -- Step 4: v.c[k] = mlkem_decompress(v.c[k], 4u)
  refine wpRoInd_scalar_map_loop (g := decompress 4) hDecomp hvDecB.1
    (fun x idx ml' Q' X' hi hx hq => by
      dsimp only [mlkemDecompressSpec]
      have h4n : (4 : BitVec 32).toNat = 4 := rfl
      have hb := hvDecB.2 idx hi
      have hxN : x.toNat = (byteDecode 4 (ct.drop 960)).getD idx 0 := by
        rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨Or.inr (Or.inl h4n), by rw [hxN, h4n]; exact hb, ?_⟩
      rwa [h4n, hxN]) hm2_plain hd2 fun m3 hm3 hd3 => ?_
  let vPoly := polyDecompress 4 (byteDecode 4 (ct.drop 960))
  have hvCan : polyCanonical vPoly :=
    polyDecompress_canonical 4 (Or.inr (Or.inl rfl)) _ hvDecB
  -- Step 5: mlkem_scalar_inner_product(&mask, &priv->s, &u, &ucache)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestInn : Mem 64 → Prop :=
    VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆
    ScalarMem vPtr vPoly ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
    Eq ((ct.take 960).At ctPtr) ⋆ region outPtr 32 ⋆
    MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ R
  let RestInn2 : Mem 64 → Prop :=
    ScalarMem vPtr vPoly ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
    Eq ((ct.take 960).At ctPtr) ⋆ region outPtr 32 ⋆
    MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ R
  have hm3_i0 : (region mkPtr bsslMlKemScalarBytes ⋆ RestInn) m3 := by
    dsimp only [RestD4, RestInn, MlKemPrivMem] at hm3 ⊢; fperm hm3
  have hm3_i1 : (region mkPtr bsslMlKemScalarBytes ⋆ VecMem (privPtr + 6208#64) s ⋆
      VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆
      (fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅)) m3 := by
    have h1 : ((region mkPtr bsslMlKemScalarBytes ⋆ VecMem (privPtr + 6208#64) s ⋆
        VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat)) ⋆ RestInn2) m3 := by
      dsimp only [RestInn, RestInn2] at hm3_i0 ⊢; fperm hm3_i0
    have h2 := sep_inter_empty_split h1 hd3
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  have hdisj_vum : ∀ mx, (VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
      MulcacheMem ucPtr (vecMulcache uHat)) mx → mx.inter ro.mem = ∅ :=
    disj_ro_of_regions3 (p1 := privPtr + 6208#64) (p2 := uPtr) (p3 := ucPtr)
      (n1 := bsslMlKemVecBytes) (n2 := bsslMlKemVecBytes) (n3 := bsslMlKemMulcacheBytes)
      (by dsimp only [RestInn, RestInn2] at hm3_i0 ⊢; fperm hm3_i0 :
        ((VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
          MulcacheMem ucPtr (vecMulcache uHat)) ⋆
          (region mkPtr bsslMlKemScalarBytes ⋆ RestInn2)) m3) hd3 fun my hmy => by
      have h1 := sep_mono (fun _ h => vec_to_region1536 (hPriv.2.1.2 0 (by decide)).1
        (hPriv.2.1.2 1 (by decide)).1 (hPriv.2.1.2 2 (by decide)).1 h) (by fperm hmy)
      have h2 := sep_mono (fun _ h => vec_to_region1536 (huHatCan.2 0 (by decide)).1
        (huHatCan.2 1 (by decide)).1 (huHatCan.2 2 (by decide)).1 h) (by fperm h1)
      have h3 := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm h2)
      fperm h3
  refine wpRoInd_call_m hInner ⟨s, uHat, fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅,
    hPriv.2.1, huHatCan,
    by dsimp only [Arg.val]; rw [show (6208 : BitVec 64) = 6208#64 from rfl]; exact hm3_i1,
    fun m4 hm4 => ?_⟩
  dsimp only [Arg.val] at hm4; rw [show (6208 : BitVec 64) = 6208#64 from rfl] at hm4
  let prodPoly := vecInnerProdNTT s uHat
  have hprodCan : polyCanonical prodPoly := by
    dsimp only [prodPoly, vecInnerProdNTT]
    simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
    exact polyAdd_canonical _ _
  have hm4_join : (ScalarMem mkPtr prodPoly ⋆
      (fun mf => RestInn mf ∧ mf.inter ro.mem = ∅)) m4 := by
    have h1 : (((VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
        MulcacheMem ucPtr (vecMulcache uHat)) ⋆
        (fun mf => RestInn2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem mkPtr prodPoly) m4 := by fperm hm4
    have hrep : ∀ mf, ((VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
        MulcacheMem ucPtr (vecMulcache uHat)) ⋆
        (fun mr => RestInn2 mr ∧ mr.inter ro.mem = ∅)) mf →
        RestInn mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hdisj_vum mx h⟩) hmf)
      exact ⟨by dsimp only [RestInn, RestInn2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm4_plain, hd4⟩ := mlkem_region_update_inter hm3_i0 hd3
    (fun _ h => scalar_to_region512 hprodCan.1 h) hm4_join
  -- Step 6: bssl_mlkem_scalar_inverse_ntt(&mask)
  refine wpRoInd_call_m hInvNtt ⟨prodPoly, RestInn, hprodCan, hro.1, hd4, hm4_plain,
    fun m5 hm5 hd5 => ?_⟩
  -- Step 7: mlkem_scalar_sub(&v, &mask)
  let maskPoly := invNtt prodPoly
  have hmaskCan : polyCanonical maskPoly := invNtt_canonical prodPoly
  let RestSub : Mem 64 → Prop :=
    ScalarMem mkPtr maskPoly ⋆ VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
    MulcacheMem ucPtr (vecMulcache uHat) ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
    Eq ((ct.take 960).At ctPtr) ⋆ region outPtr 32 ⋆
    MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ R
  let RestSub2 : Mem 64 → Prop :=
    VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆
    Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆ Eq ((ct.take 960).At ctPtr) ⋆ region outPtr 32 ⋆
    MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ R
  have hm5_s0 : (region vPtr bsslMlKemScalarBytes ⋆ RestSub) m5 := by
    have h1 : (ScalarMem vPtr vPoly ⋆ RestSub) m5 := by
      dsimp only [RestInn, RestSub] at hm5 ⊢; fperm hm5
    exact sep_mono (fun _ h => scalar_to_region512 hvCan.1 h) h1
  have hsd_mk : ∀ mx, ScalarMem mkPtr maskPoly mx → mx.inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := ScalarMem mkPtr maskPoly) (Q := RestInn) hm5 hd5
    rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
    intro mx hmx
    obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 hmaskCan.1 hmx0
    obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 hmaskCan.1 hmx
    exact At_inter_empty_of_len hdx0 (by omega)
  have hm5_s1 : (ScalarMem vPtr vPoly ⋆ ScalarMem mkPtr maskPoly ⋆
      (fun mf => RestSub2 mf ∧ mf.inter ro.mem = ∅)) m5 := by
    have h1 : ((ScalarMem vPtr vPoly ⋆ ScalarMem mkPtr maskPoly) ⋆ RestSub2) m5 := by
      dsimp only [RestInn, RestSub2] at hm5 ⊢; fperm hm5
    have h2 := sep_inter_empty_split h1 hd5
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hSub ⟨vPoly, maskPoly, fun mf => RestSub2 mf ∧ mf.inter ro.mem = ∅,
    hvCan, hmaskCan, hm5_s1, fun m6 hm6 => ?_⟩
  let wPoly := polySub vPoly maskPoly
  have hwCan : polyCanonical wPoly := polySub_canonical vPoly maskPoly
  have hm6_join : (ScalarMem vPtr wPoly ⋆
      (fun mf => RestSub mf ∧ mf.inter ro.mem = ∅)) m6 := by
    have h1 : ((ScalarMem mkPtr maskPoly ⋆ (fun mf => RestSub2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        ScalarMem vPtr wPoly) m6 := by fperm hm6
    have hrep : ∀ mf, (ScalarMem mkPtr maskPoly ⋆
        (fun mr => RestSub2 mr ∧ mr.inter ro.mem = ∅)) mf →
        RestSub mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_mk mx h⟩) hmf)
      exact ⟨by dsimp only [RestSub, RestSub2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm6_plain, hd6⟩ := mlkem_region_update_inter hm5_s0 hd5
    (fun _ h => scalar_to_region512 hwCan.1 h) hm6_join
  -- Step 8: v.c[k] = mlkem_compress(v.c[k], 1u)
  refine wpRoInd_scalar_map_loop (g := compress 1) hComp hwCan.1
    (fun x idx ml' Q' X' hi hx hq => by
      dsimp only [mlkemCompressSpec]
      have h1n : (1 : BitVec 32).toNat = 1 := rfl
      have hb := hwCan.2 idx hi
      have hxN : x.toNat = wPoly.getD idx 0 := by
        rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : mlkemQ = 3329 := rfl; omega)]
      refine ⟨Or.inl h1n, by rw [hxN]; exact hb, ?_⟩
      rwa [h1n, hxN]) hm6_plain hd6 fun m7 hm7 hd7 => ?_
  let wComp := polyCompress 1 wPoly
  have hwCompB : polyBound 2 wComp := polyCompress_bound 1 wPoly hwCan.1
  -- Step 9: mlkem_scalar_encode_1(out32, &v)
  let RestE1 : Mem 64 → Prop :=
    ScalarMem vPtr wComp ⋆ ScalarMem mkPtr maskPoly ⋆ VecMem (privPtr + 6208#64) s ⋆
    VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆
    Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆ Eq ((ct.take 960).At ctPtr) ⋆
    MlKemPubMem privPtr t rho pkHash mat ⋆ Eq (fo.At (privPtr + 7744#64)) ⋆ R
  let RestE1_2 : Mem 64 → Prop :=
    ScalarMem mkPtr maskPoly ⋆ VecMem (privPtr + 6208#64) s ⋆ VecMem uPtr uHat ⋆
    MulcacheMem ucPtr (vecMulcache uHat) ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64)) ⋆
    Eq ((ct.take 960).At ctPtr) ⋆ MlKemPubMem privPtr t rho pkHash mat ⋆
    Eq (fo.At (privPtr + 7744#64)) ⋆ R
  have hm7_e0 : (region outPtr 32 ⋆ RestE1) m7 := by
    dsimp only [RestSub, RestE1] at hm7 ⊢; fperm hm7
  have hsd_v : ∀ mx, ScalarMem vPtr wComp mx → mx.inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := ScalarMem vPtr wComp) (Q := RestSub) hm7 hd7
    rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
    intro mx hmx
    obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 hwCompB.1 hmx0
    obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 hwCompB.1 hmx
    exact At_inter_empty_of_len hdx0 (by omega)
  have hm7_e1 : (region outPtr 32 ⋆ ScalarMem vPtr wComp ⋆
      (fun mf => RestE1_2 mf ∧ mf.inter ro.mem = ∅)) m7 := by
    have h1 : ((region outPtr 32 ⋆ ScalarMem vPtr wComp) ⋆ RestE1_2) m7 := by
      dsimp only [RestE1, RestE1_2] at hm7_e0 ⊢; fperm hm7_e0
    have h2 := sep_inter_empty_split h1 hd7
    have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
  refine wpRoInd_call_m hEnc1 ⟨wComp, fun mf => RestE1_2 mf ∧ mf.inter ro.mem = ∅,
    hwCompB, hm7_e1, fun m8 hm8 => ?_⟩
  have hbe1L : (byteEncode 1 wComp).length = 32 := by
    unfold byteEncode bitsToBytes
    rw [List.length_map, List.length_range,
      flatten_const_len 1 _ (fun xs hxs => by
        simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
    simp [mlkemN]
  have hm8_join : (Eq ((byteEncode 1 wComp).At outPtr) ⋆
      (fun mf => RestE1 mf ∧ mf.inter ro.mem = ∅)) m8 := by
    have h1 : ((ScalarMem vPtr wComp ⋆ (fun mf => RestE1_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        Eq ((byteEncode 1 wComp).At outPtr)) m8 := by fperm hm8
    have hrep : ∀ mf, (ScalarMem vPtr wComp ⋆
        (fun mr => RestE1_2 mr ∧ mr.inter ro.mem = ∅)) mf →
        RestE1 mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_v mx h⟩) hmf)
      exact ⟨by dsimp only [RestE1, RestE1_2] at h2 ⊢; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  obtain ⟨hm8_plain, hd8⟩ := mlkem_region_update_inter hm7_e0 hd7
    (fun _ (h : Eq ((byteEncode 1 wComp).At outPtr) _) => ⟨_, hbe1L, h.symm⟩) hm8_join
  -- Convert 4 stack temporaries to regions and scrub via 4× bssl_memzero_u8
  let OutFinal : Mem 64 → Prop :=
    Eq ((byteEncode 1 wComp).At outPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆
    Eq (ct.At ctPtr) ⋆ R
  have hm8_regs : (region uPtr 1536 ⋆ region ucPtr 768 ⋆ region vPtr 512 ⋆
      region mkPtr 512 ⋆ OutFinal) m8 := by
    have h1 : (VecMem uPtr uHat ⋆ MulcacheMem ucPtr (vecMulcache uHat) ⋆
        ScalarMem vPtr wComp ⋆ ScalarMem mkPtr maskPoly ⋆
        (Eq ((ct.take 960).At ctPtr) ⋆ Eq ((ct.drop 960).At (ctPtr + 960#64))) ⋆
        (MlKemPubMem privPtr t rho pkHash mat ⋆ VecMem (privPtr + 6208#64) s ⋆
          Eq (fo.At (privPtr + 7744#64))) ⋆
        Eq ((byteEncode 1 wComp).At outPtr) ⋆ R) m8 := by
      dsimp only [RestE1] at hm8_plain; fperm hm8_plain
    rw [← hctAt960] at h1
    have ha := sep_mono (fun _ h => vec_to_region1536 (huHatCan.2 0 (by decide)).1
      (huHatCan.2 1 (by decide)).1 (huHatCan.2 2 (by decide)).1 h) (by fperm h1)
    have hb := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm ha)
    have hc := sep_mono (fun _ h => scalar_to_region512 hwCompB.1 h) (by fperm hb)
    have hd := sep_mono (fun _ h => scalar_to_region512 hmaskCan.1 h) (by fperm hc)
    dsimp only [OutFinal, MlKemPrivMem, bsslMlKemVecBytes, bsslMlKemMulcacheBytes,
      bsslMlKemScalarBytes] at hd ⊢
    fperm hd
  refine wpRoInd_memzero_region hZero 1536 (by decide)
    (by fperm hm8_regs : (region uPtr 1536 ⋆ (region ucPtr 768 ⋆ region vPtr 512 ⋆
      region mkPtr 512 ⋆ OutFinal)) m8) hd8 fun m9 hm9 hd9 => ?_
  refine wpRoInd_memzero_region hZero 768 (by decide)
    (by fperm hm9 : (region ucPtr 768 ⋆ (region uPtr 1536 ⋆ region vPtr 512 ⋆
      region mkPtr 512 ⋆ OutFinal)) m9) hd9 fun m10 hm10 hd10 => ?_
  refine wpRoInd_memzero_region hZero 512 (by decide)
    (by fperm hm10 : (region vPtr 512 ⋆ (region uPtr 1536 ⋆ region ucPtr 768 ⋆
      region mkPtr 512 ⋆ OutFinal)) m10) hd10 fun m11 hm11 hd11 => ?_
  refine wpRoInd_memzero_region hZero 512 (by decide)
    (by fperm hm11 : (region mkPtr 512 ⋆ (region uPtr 1536 ⋆ region ucPtr 768 ⋆
      region vPtr 512 ⋆ OutFinal)) m11) hd11 fun m12 hm12 hd12 => ?_
  -- Deallocate 4 stack frames in reverse order: mask, v, ucache, u
  dsimp only [wpRoInd, vals, Arg.val]
  have hsMk := sep_inter_empty_split
    (P := OutFinal ⋆ region uPtr 1536 ⋆ region ucPtr 768 ⋆ region vPtr 512)
    (Q := region mkPtr 512) (by fperm hm12) hd12
  rw [sep_iff] at hsMk
  obtain ⟨m_noMk, m_mk', rfl, hdjMk, ⟨hm_noMk, hd_noMk⟩, ⟨hregMk, _⟩⟩ := hsMk
  refine hDoneMk () (m_noMk.union m_mk') ⟨m_noMk,
    sep_iff.mpr ⟨m_noMk, m_mk', rfl, hdjMk, rfl, hregMk⟩, ?_⟩
  have hsV := sep_inter_empty_split
    (P := OutFinal ⋆ region uPtr 1536 ⋆ region ucPtr 768)
    (Q := region vPtr 512) (by fperm hm_noMk) hd_noMk
  rw [sep_iff] at hsV
  obtain ⟨m_noV, m_v', rfl, hdjV, ⟨hm_noV, hd_noV⟩, ⟨hregV, _⟩⟩ := hsV
  refine hDoneV () (m_noV.union m_v') ⟨m_noV,
    sep_iff.mpr ⟨m_noV, m_v', rfl, hdjV, rfl, hregV⟩, ?_⟩
  have hsUc := sep_inter_empty_split
    (P := OutFinal ⋆ region uPtr 1536) (Q := region ucPtr 768) (by fperm hm_noV) hd_noV
  rw [sep_iff] at hsUc
  obtain ⟨m_noUc, m_uc', rfl, hdjUc, ⟨hm_noUc, hd_noUc⟩, ⟨hregUc, _⟩⟩ := hsUc
  refine hDoneUc () (m_noUc.union m_uc') ⟨m_noUc,
    sep_iff.mpr ⟨m_noUc, m_uc', rfl, hdjUc, rfl, hregUc⟩, ?_⟩
  have hsU := sep_inter_empty_split
    (P := OutFinal) (Q := region uPtr 1536) (by fperm hm_noUc) hd_noUc
  rw [sep_iff] at hsU
  obtain ⟨m_out, m_u', rfl, hdjU, ⟨hm_out, hd_out⟩, ⟨hregU, _⟩⟩ := hsU
  refine hDoneU () (m_out.union m_u') ⟨m_out,
    sep_iff.mpr ⟨m_out, m_u', rfl, hdjU, rfl, hregU⟩, ?_⟩
  have hptEq : byteEncode 1 wComp =
      byteEncode 1 (polyCompress 1 (polySub
        (polyDecompress mlkemDv (byteDecode mlkemDv (ct.drop (32 * mlkemDu * mlkemK))))
        (invNtt (vecInnerProdNTT s
          (vecNtt (vecDecompress mlkemDu
            (vecByteDecode mlkemDu (ct.take (32 * mlkemDu * mlkemK))))))))) := rfl
  dsimp only [OutFinal] at hm_out
  rw [hptEq] at hm_out
  exact hQ m_out hm_out hd_out

#assert_std3 mlkem_decrypt_cpa_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
