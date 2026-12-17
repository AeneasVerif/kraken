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
# Kissat-Style Proof: `bssl_mlkem768_generate_key_seed`

Proves `bssl_mlkem768_generate_key_seed_wp` (`<= std3`, `0` `public section`,
`framecalc.check true`) matching `bsslMlkem768GenerateKeySeedSpec` (FIPS 203 Alg. 16
`ML-KEM.KeyGen_internal` with all `4` stack temporaries scrubbed).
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

/-! ## 1. Pure `ByteDecode_12Checked(ByteEncode_12(v)) = some v` & Layout Helpers -/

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

private theorem byteDecode12Checked_byteEncode12 (f : Poly) (hf : polyCanonical f) :
    byteDecode12Checked (byteEncode 12 f) = some f := by
  unfold byteDecode12Checked
  rw [byteEncode12_length]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hraw : (List.range mlkemN).map (fun i =>
      (List.range 12).foldl (fun acc j =>
        acc + (bytesToBits (byteEncode 12 f)).getD (12 * i + j) 0 * 2 ^ j) 0) = f := by
    unfold byteEncode
    have hbitsL : (((List.range mlkemN).map fun i =>
        (List.range 12).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).length = 3072 := by
      rw [flatten_const_len 12 _ (fun xs hxs => by
        simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
      simp [mlkemN]
    rw [bytesToBits_bitsToBytes _ (by rw [hbitsL])]
    apply List.ext_getElem
    · simp [hf.1]
    · intro i h1 h2
      have hi : i < mlkemN := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range]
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
      rw [hfold, bits12_reconstruct (f.getD i 0) (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  have hall : f.all (· < mlkemQ) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hlt := hf.2 idx (by rw [← hf.1]; exact hidx)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hlt
    exact decide_eq_true hlt
  rw [hraw, hall]; rfl

private theorem vecByteDecode12Checked_vecByteEncode12 (v : PolyVec) (hv : vecCanonical v) :
    vecByteDecode12Checked (vecByteEncode 12 v) = some v := by
  have hvEq : v = [v.getD 0 polyZero, v.getD 1 polyZero, v.getD 2 polyZero] := by
    match v, hv.1 with
    | [a, b, c], _ => rfl
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [mlkemK] at h
  unfold vecByteDecode12Checked vecByteEncode
  simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  let e0 := byteEncode 12 (v.getD 0 polyZero)
  let e1 := byteEncode 12 (v.getD 1 polyZero)
  let e2 := byteEncode 12 (v.getD 2 polyZero)
  have hl0 : e0.length = 384 := byteEncode12_length _
  have hl1 : e1.length = 384 := byteEncode12_length _
  have hl2 : e2.length = 384 := byteEncode12_length _
  have hlen : (e0 ++ (e1 ++ e2)).length = 3 * 384 := by
    rw [List.length_append, List.length_append, hl0, hl1, hl2]
  change (if ((e0 ++ (e1 ++ e2)).length != 3 * 384) = true then none
    else match byteDecode12Checked ((e0 ++ (e1 ++ e2)).take 384),
               byteDecode12Checked (((e0 ++ (e1 ++ e2)).drop 384).take 384),
               byteDecode12Checked (((e0 ++ (e1 ++ e2)).drop 768).take 384) with
      | some v0, some v1, some v2 => some [v0, v1, v2]
      | _, _, _ => none) = some v
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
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
  rw [ht0, ht1, ht2, byteDecode12Checked_byteEncode12 _ (hv.2 0 (by decide)),
    byteDecode12Checked_byteEncode12 _ (hv.2 1 (by decide)),
    byteDecode12Checked_byteEncode12 _ (hv.2 2 (by decide))]
  dsimp only; rw [← hvEq]

private theorem sha3_512_len (msg : List UInt8) : (sha3_512 msg).length = 64 := by
  unfold sha3_512 keccakSponge; rw [List.length_take]
  have h1 : (64 + 72 - 1) / 72 = 1 := rfl
  rw [h1]
  simp [keccakSqueezeAux, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, storeU64LE]

private theorem sha3_256_len (msg : List UInt8) : (sha3_256 msg).length = 32 := by
  unfold sha3_256 keccakSponge; rw [List.length_take]
  have h1 : (32 + 136 - 1) / 136 = 1 := rfl
  rw [h1]
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    flatten_const_len 8 _ (fun xs hxs => by
      simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]
  rfl

private theorem region_priv_split (p : BitVec 64) :
    region p bsslMlKemPrivBytes =
      (region p bsslMlKemVecBytes ⋆ region (p + 1536#64) 32 ⋆ region (p + 1568#64) 32 ⋆
        region (p + 1600#64) bsslMlKemMatBytes ⋆ region (p + 6208#64) bsslMlKemVecBytes ⋆
        region (p + 7744#64) 32) := by
  dsimp only [bsslMlKemPrivBytes, bsslMlKemVecBytes, bsslMlKemMatBytes]
  rw [show (7776 : Nat) = 1536 + (32 + (32 + (4608 + (1536 + 32)))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (1536#64 : BitVec 64) + 32#64 = 1568#64 from rfl,
    show (1568#64 : BitVec 64) + 32#64 = 1600#64 from rfl,
    show (1600#64 : BitVec 64) + 4608#64 = 6208#64 from rfl,
    show (6208#64 : BitVec 64) + 1536#64 = 7744#64 from rfl, sep_assoc]

private theorem region_ek_split (p : BitVec 64) :
    region p mlkem768EkBytes =
      (region p 384 ⋆ region (p + 384#64) 384 ⋆ region (p + 768#64) 384 ⋆
        region (p + 1152#64) 32) := by
  dsimp only [mlkem768EkBytes]
  rw [show (1184 : Nat) = 384 + (384 + (384 + 32)) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (384#64 : BitVec 64) + 384#64 = 768#64 from rfl,
    show (768#64 : BitVec 64) + 384#64 = 1152#64 from rfl, sep_assoc]

private theorem ptr0_u8 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem ptr32_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (32 : BitVec 32) = p + 32#64 := by
  have h : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
  rw [h]

private theorem keygen_priv_matches_dk (sHat tHat : PolyVec) (rho z : List UInt8)
    (_matA matB : PolyMat)
    (hsCan : vecCanonical sHat) (htCan : vecCanonical tHat)
    (hrhoL : rho.length = 32) (hzL : z.length = 32)
    (hexpB : expandMatrixABssl rho = some matB) :
    let ek := vecByteEncode 12 tHat ++ rho
    let dk := vecByteEncode 12 sHat ++ ek ++ sha3_256 ek ++ z
    MlKemPrivMatchesDk dk tHat rho (sha3_256 ek) matB sHat z := by
  dsimp only
  have hvLen : ∀ v : PolyVec, (vecByteEncode 12 v).length = 1152 := fun v => by
    unfold vecByteEncode
    simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      byteEncode12_length]
  let sEnc := vecByteEncode 12 sHat
  let ek := vecByteEncode 12 tHat ++ rho
  let pkh := sha3_256 ek
  have hsEncL : sEnc.length = 1152 := hvLen sHat
  have htEncL : (vecByteEncode 12 tHat).length = 1152 := hvLen tHat
  have hekL : ek.length = 1184 := by dsimp only [ek]; rw [List.length_append, htEncL, hrhoL]
  have hpkHL : pkh.length = 32 := sha3_256_len _
  have hdkL : (sEnc ++ ek ++ pkh ++ z).length = mlkem768DkBytes := by
    simp only [List.length_append, hsEncL, hekL, hpkHL, hzL]; rfl
  have hdkTk : (sEnc ++ ek ++ pkh ++ z).take mlkem768DkPkeBytes = sEnc := by
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [hsEncL]; decide),
      show mlkem768DkPkeBytes = sEnc.length from hsEncL.symm, List.take_length]
  have hekEx : ((sEnc ++ ek ++ pkh ++ z).drop mlkem768DkPkeBytes).take mlkem768EkBytes = ek := by
    rw [List.append_assoc, List.append_assoc, List.drop_append, hsEncL,
      show mlkem768DkPkeBytes - 1152 = 0 from rfl, List.drop_zero,
      List.drop_of_length_le (by rw [hsEncL]; decide), List.nil_append,
      List.take_append_of_le_length (by rw [hekL]; decide),
      show mlkem768EkBytes = ek.length from hekL.symm, List.take_length]
  have hpkhEx : ((sEnc ++ ek ++ pkh ++ z).drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32 =
    pkh := by
    have hpreL : (sEnc ++ ek).length = mlkem768DkPkeBytes + mlkem768EkBytes := by
      rw [List.length_append, hsEncL, hekL]; rfl
    rw [List.append_assoc (sEnc ++ ek) pkh z, List.drop_append, hpreL, Nat.sub_self,
      List.drop_zero, List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by rw [hpkHL]; decide),
      show (32 : Nat) = pkh.length from hpkHL.symm, List.take_length]
  have hfoEx : (sEnc ++ ek ++ pkh ++ z).drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32) = z := by
    have hpreL : (sEnc ++ ek ++ pkh).length = mlkem768DkPkeBytes + mlkem768EkBytes + 32 := by
      simp only [List.length_append, hsEncL, hekL, hpkHL]; rfl
    rw [List.drop_append, hpreL, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append]
  refine ⟨hdkL, hsCan, hdkTk.symm, ?_, hpkhEx.symm, hfoEx.symm⟩
  rw [hekEx]
  refine ⟨hekL, ?_, ?_, rfl, hexpB⟩
  · have htk : ek.take mlkem768DkPkeBytes = vecByteEncode 12 tHat := by
      dsimp only [ek]
      rw [List.take_append_of_le_length (by rw [htEncL]; decide),
        show mlkem768DkPkeBytes = (vecByteEncode 12 tHat).length from htEncL.symm, List.take_length]
    rw [htk]; exact vecByteDecode12Checked_vecByteEncode12 tHat htCan
  · dsimp only [ek]
    rw [List.drop_append, htEncL, show mlkem768DkPkeBytes - 1152 = 0 from rfl, List.drop_zero,
      List.drop_of_length_le (by rw [htEncL]; decide), List.nil_append]

private theorem wpRoInd_keygen_s_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    {privPtr hshPtr : BitVec 64} {sigma : List UInt8} {RestNoSig : Mem 64 → Prop} {m0 : Mem 64}
    (hsigL : sigma.length = 32) (hro : MlKemFullRoMem ro)
    (hm0 : (region (privPtr + 6208#64) bsslMlKemVecBytes ⋆
      Eq (sigma.At (hshPtr + 32#64)) ⋆ RestNoSig) m0)
    (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ ml,
      (VecMem (privPtr + 6208#64)
        (vecNtt ((List.range mlkemK).map fun i =>
          samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i)))) ⋆
        Eq (sigma.At (hshPtr + 32#64)) ⋆ RestNoSig) ml →
      ml.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (3 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var privPtr, .imm (6208 : BitVec 64), ()) } fun p1 =>
              .let_ { sig := [i64, i64], code := .mul i64,
                      args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o1 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var p1.1, .var o1.1, ()) } fun a1 =>
                  .let_ { sig := [i32], code := .sext 32 64,
                          args := (.imm (32 : BitVec 32), ()) } fun z32 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var hshPtr, .var z32.1, ()) } fun a2 =>
                      .let_ { sig := [i64], code := .trunc 64 8,
                              args := (.var p.1, ()) } fun b =>
                        .call (as := [i64, i64, i8]) (bs := []) "mlkem_cbd_eta2_prf"
                          (Arg.var a1.1, Arg.var a2.1, Arg.var b.1, ()) fun _ =>
                          .let_ { sig := [i64, i64], code := .add i64,
                                  args := (.var privPtr, .imm (6208 : BitVec 64), ()) } fun p2 =>
                            .let_ { sig := [i64, i64], code := .mul i64,
                                    args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o2 =>
                              .let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var p2.1, .var o2.1, ()) } fun a3 =>
                                .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_ntt"
                                  (Arg.var a3.1, ()) fun _ =>
                                  .let_ { sig := [i32], code := .sext 32 64,
                                          args := (.imm (1 : BitVec 32), ()) } fun oi =>
                                    .let_ { sig := [i64, i64], code := .add i64,
                                            args := (.var p.1, .var oi.1, ()) } fun ni =>
                                      .jump Js.1 (.var ni.1, ()))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  let sHatPoly (r : Nat) : Poly := ntt (samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat r)))
  let sHat : PolyVec :=
    vecNtt ((List.range mlkemK).map fun i => samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i)))
  have hsHatEq : sHat = [sHatPoly 0, sHatPoly 1, sHatPoly 2] := by
    dsimp only [sHat, sHatPoly, vecNtt, mlkemK]; rw [show List.range 3 = [0, 1, 2] from rfl]; rfl
  rw [region_vec_split (privPtr + 6208#64)] at hm0
  let sSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (privPtr + 6208#64 + BitVec.ofNat 64 (512 * r)) (sHatPoly r)
    else region (privPtr + 6208#64 + BitVec.ofNat 64 (512 * r)) bsslMlKemScalarBytes
  let SLoopRest : Mem 64 → Prop := Eq (sigma.At (hshPtr + 32#64)) ⋆ RestNoSig
  let InvS : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 3 ∧ ml.inter ro.mem = ∅ ∧
    (sSlot 0 i.toNat ⋆ sSlot 1 i.toNat ⋆ sSlot 2 i.toNat ⋆ SLoopRest) ml
  refine wpRoInd_loop_inv InvS (fun (i, ()) _ => 3 - i.toNat) (fun JS hJS => ?_)
    (fun JS (i, ()) ml hIS ihS => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJS (0#64, ()) m0 ⟨Nat.zero_le _, hd0, ?_⟩
    dsimp only [sSlot, SLoopRest]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
      BitVec.add_zero]
    fperm hm0
  · rcases hIS with ⟨hile, hdl, hml⟩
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
      let sSlotPtr := privPtr + 6208#64 + BitVec.ofNat 64 (512 * i.toNat)
      have hfocusS : ∃ OtherS : Mem 64 → Prop,
          (region sSlotPtr bsslMlKemScalarBytes ⋆ OtherS ⋆ SLoopRest) ml ∧
          (∀ m', (ScalarMem sSlotPtr (sHatPoly i.toNat) ⋆ OtherS ⋆ SLoopRest) m' →
            (sSlot 0 (i.toNat + 1) ⋆ sSlot 1 (i.toNat + 1) ⋆ sSlot 2 (i.toNat + 1) ⋆
              SLoopRest) m') := by
        have h3 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases h3 with h | h | h
        · refine ⟨sSlot 1 0 ⋆ sSlot 2 0, ?_, fun m' hm' => ?_⟩
          · dsimp only [sSlot, sSlotPtr] at hml ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, Nat.lt_irrefl, ↓reduceIte] at hml ⊢
            fperm hml
          · dsimp only [sSlot, sSlotPtr] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, show 0 < 0 + 1 from by decide,
              show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
              Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨sSlot 0 1 ⋆ sSlot 2 1, ?_, fun m' hm' => ?_⟩
          · dsimp only [sSlot, sSlotPtr] at hml ⊢
            simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hml ⊢; fperm hml
          · dsimp only [sSlot, sSlotPtr] at hm' ⊢
            simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
              show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
              show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨sSlot 0 2 ⋆ sSlot 1 2, ?_, fun m' hm' => ?_⟩
          · dsimp only [sSlot, sSlotPtr] at hml ⊢
            simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hml ⊢; fperm hml
          · dsimp only [sSlot, sSlotPtr] at hm' ⊢
            simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
              show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
              show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨OtherS, hmlF, hUnfocusS⟩ := hfocusS
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      have hiU8 : UInt8.ofBitVec (BitVec.setWidth 8 i) = UInt8.ofNat i.toNat := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      refine wpRoInd_call_m hCbd ⟨sigma, OtherS ⋆ RestNoSig, hsigL, hro.2, hdl,
        by dsimp only [Arg.val, SLoopRest] at hmlF ⊢
           rw [show (6208 : BitVec 64) = 6208#64 from rfl, h512, ptr32_u8]; fperm hmlF,
        fun m6 hm6 hd6 => ?_⟩
      dsimp only [Arg.val] at hm6
      rw [show (6208 : BitVec 64) = 6208#64 from rfl, h512, ptr32_u8, hiU8] at hm6
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hNtt ⟨samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i.toNat)),
        Eq (sigma.At (hshPtr + 32#64)) ⋆ OtherS ⋆ RestNoSig,
        samplePolyCBD2_canonical _, hro.1, hd6,
        by dsimp only [Arg.val]; rw [show (6208 : BitVec 64) = 6208#64 from rfl, h512]; fperm hm6,
        fun m7 hm7 hd7 => ?_⟩
      dsimp only [Arg.val] at hm7
      rw [show (6208 : BitVec 64) = 6208#64 from rfl, h512] at hm7
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ihS (i + 1#64, ()) m7 hdec ⟨hi1Le, hd7,
        by rw [hi1Eq]; exact hUnfocusS m7 (by dsimp only [SLoopRest] at hm7 ⊢; fperm hm7)⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hlt
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      have hmVecS : (VecMem (privPtr + 6208#64) sHat ⋆ SLoopRest) ml := by
        rw [hiEq] at hml
        dsimp only [sSlot, VecMem] at hml ⊢
        rw [hsHatEq]
        simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
          BitVec.add_zero, show 0 < 3 from by decide, show 1 < 3 from by decide,
          show 2 < 3 from by decide, ↓reduceIte] at hml
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        fperm hml
      exact hk ml (by dsimp only [SLoopRest] at hmVecS; fperm hmVecS) hdl

private theorem wpRoInd_keygen_t_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    (hAdd : Γ.Has "mlkem_scalar_add" mlkemScalarAddSpec)
    (hEnc12 : Γ.Has "mlkem_scalar_encode_12" mlkemScalarEncode12Spec)
    {privPtr outPkPtr errPtr hshPtr : BitVec 64}
    {asVec : PolyVec} {sigma : List UInt8} {RestBase : Mem 64 → Prop} {m0 : Mem 64}
    (hasVecCan : vecCanonical asVec) (hsigL : sigma.length = 32) (hro : MlKemFullRoMem ro)
    (hm0 : (VecMem privPtr asVec ⋆ region outPkPtr 384 ⋆ region (outPkPtr + 384#64) 384 ⋆
      region (outPkPtr + 768#64) 384 ⋆ region errPtr bsslMlKemScalarBytes ⋆
      Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase) m0)
    (hd0 : m0.inter ro.mem = ∅)
    (hk : ∀ mt,
      let tHat := vecAdd asVec (vecNtt ((List.range mlkemK).map fun i =>
        samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (mlkemK + i)))))
      (VecMem privPtr tHat ⋆
        Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
        Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
        Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
        region errPtr bsslMlKemScalarBytes ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase) mt →
      mt.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k mt) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (3 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i32], code := .sext 32 64,
                     args := (.imm (32 : BitVec 32), ()) } fun z32 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var hshPtr, .var z32.1, ()) } fun aSig =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.imm (3 : BitVec 64), .var p.1, ()) } fun p3 =>
                  .let_ { sig := [i64], code := .trunc 64 8,
                          args := (.var p3.1, ()) } fun b =>
                    .call (as := [i64, i64, i8]) (bs := []) "mlkem_cbd_eta2_prf"
                      (Arg.var errPtr, Arg.var aSig.1, Arg.var b.1, ()) fun _ =>
                      .call (as := [i64]) (bs := []) "bssl_mlkem_scalar_ntt"
                        (Arg.var errPtr, ()) fun _ =>
                        .let_ { sig := [i64, i64], code := .mul i64,
                                args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o1 =>
                          .let_ { sig := [i64, i64], code := .add i64,
                                  args := (.var privPtr, .var o1.1, ()) } fun at1 =>
                            .call (as := [i64, i64]) (bs := []) "mlkem_scalar_add"
                              (Arg.var at1.1, Arg.var errPtr, ()) fun _ =>
                              .let_ { sig := [i64, i64], code := .mul i64,
                                      args := (.var p.1, .imm (384 : BitVec 64), ()) } fun o2 =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var outPkPtr, .var o2.1, ()) } fun apk =>
                                  .let_ { sig := [i64, i64], code := .mul i64,
                                          args := (.var p.1, .imm (512 : BitVec 64), ()) } fun o3 =>
                                    .let_ { sig := [i64, i64], code := .add i64,
                                            args := (.var privPtr, .var o3.1, ()) } fun at2 =>
                                      .call (as := [i64, i64]) (bs := []) "mlkem_scalar_encode_12"
                                        (Arg.var apk.1, Arg.var at2.1, ()) fun _ =>
                                        .let_ { sig := [i32], code := .sext 32 64,
                                                args := (.imm (1 : BitVec 32), ()) } fun oi =>
                                          .let_ { sig := [i64, i64], code := .add i64,
                                                  args := (.var p.1, .var oi.1, ()) } fun ni =>
                                            .jump Js.1 (.var ni.1, ()))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  let eHat := vecNtt ((List.range mlkemK).map fun i =>
    samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (mlkemK + i))))
  let tHat := vecAdd asVec eHat
  have htHatCan : vecCanonical tHat := by
    refine ⟨by simp [tHat, vecAdd, mlkemK], fun r hr => ?_⟩
    dsimp only [tHat, vecAdd]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.getD_some]
    exact polyAdd_canonical _ _
  have htHatEntry : ∀ r < 3, tHat.getD r polyZero =
      polyAdd (asVec.getD r polyZero)
        (ntt (samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (3 + r))))) := fun r hr => by
    dsimp only [tHat, vecAdd, eHat, vecNtt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.getD_some]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
      List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.map_some,
      Option.getD_some]; rfl
  let tSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (privPtr + BitVec.ofNat 64 (512 * r)) (tHat.getD r polyZero)
    else ScalarMem (privPtr + BitVec.ofNat 64 (512 * r)) (asVec.getD r polyZero)
  let pkSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then Eq ((byteEncode 12 (tHat.getD r polyZero)).At
      (outPkPtr + BitVec.ofNat 64 (384 * r)))
    else region (outPkPtr + BitVec.ofNat 64 (384 * r)) 384
  let TLoopRest : Mem 64 → Prop :=
    region errPtr bsslMlKemScalarBytes ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase
  let InvT : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) mt =>
    i.toNat ≤ 3 ∧ mt.inter ro.mem = ∅ ∧
    (tSlot 0 i.toNat ⋆ tSlot 1 i.toNat ⋆ tSlot 2 i.toNat ⋆
      pkSlot 0 i.toNat ⋆ pkSlot 1 i.toNat ⋆ pkSlot 2 i.toNat ⋆ TLoopRest) mt
  refine wpRoInd_loop_inv InvT (fun (i, ()) _ => 3 - i.toNat) (fun JT hJT => ?_)
    (fun JT (i, ()) mt hIT ihT => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJT (0#64, ()) m0 ⟨Nat.zero_le _, hd0, ?_⟩
    dsimp only [tSlot, pkSlot, TLoopRest]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
      show 384 * 1 = 384 from rfl, show 384 * 2 = 768 from rfl, BitVec.add_zero]
    fperm [VecMem] hm0
  · rcases hIT with ⟨hileT, hdt, hmt⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hltT : i < 3#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdecT⟩ := bv_step_lt hltT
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
      have h384 : i * (384 : BitVec 64) = BitVec.ofNat 64 (384 * i.toNat) := by
        have h3 : (384 : BitVec 64).toNat = 384 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h3, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 384 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 384 * i.toNat < 2 ^ 64), Nat.mul_comm]
      let tSlotPtr := privPtr + BitVec.ofNat 64 (512 * i.toNat)
      let pkSlotPtr := outPkPtr + BitVec.ofNat 64 (384 * i.toNat)
      have hfocusT : ∃ OtherT : Mem 64 → Prop,
          (ScalarMem tSlotPtr (asVec.getD i.toNat polyZero) ⋆ region pkSlotPtr 384 ⋆
            OtherT ⋆ TLoopRest) mt ∧
          (∀ m', (ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
            Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr) ⋆
            OtherT ⋆ TLoopRest) m' →
            (tSlot 0 (i.toNat + 1) ⋆ tSlot 1 (i.toNat + 1) ⋆ tSlot 2 (i.toNat + 1) ⋆
              pkSlot 0 (i.toNat + 1) ⋆ pkSlot 1 (i.toNat + 1) ⋆ pkSlot 2 (i.toNat + 1) ⋆
              TLoopRest) m') := by
        have h3 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases h3 with h | h | h
        · refine ⟨tSlot 1 0 ⋆ tSlot 2 0 ⋆ pkSlot 1 0 ⋆ pkSlot 2 0, ?_, fun m' hm' => ?_⟩
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hmt ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, Nat.lt_irrefl, ↓reduceIte] at hmt ⊢
            fperm hmt
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero, show 0 < 0 + 1 from by decide,
              show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
              Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨tSlot 0 1 ⋆ tSlot 2 1 ⋆ pkSlot 0 1 ⋆ pkSlot 2 1, ?_, fun m' hm' => ?_⟩
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hmt ⊢
            simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hmt ⊢; fperm hmt
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hm' ⊢
            simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
              show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
              show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨tSlot 0 2 ⋆ tSlot 1 2 ⋆ pkSlot 0 2 ⋆ pkSlot 1 2, ?_, fun m' hm' => ?_⟩
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hmt ⊢
            simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hmt ⊢; fperm hmt
          · dsimp only [tSlot, pkSlot, tSlotPtr, pkSlotPtr] at hm' ⊢
            simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
              show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
              show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨OtherT, hmtF, hUnfocusT⟩ := hfocusT
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        exact hp) ?_)
      have h3iU8 : UInt8.ofBitVec (BitVec.setWidth 8 ((3 : BitVec 64) + i)) =
          UInt8.ofNat (3 + i.toNat) := by
        have h3n : (3 : BitVec 64).toNat = 3 := rfl
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [show (UInt8.ofNat (3 + i.toNat)).toBitVec = BitVec.ofNat 8 (3 + i.toNat) from rfl,
          UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_add, h3n,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3 + i.toNat < 2 ^ 64)]
      let TRestNoErrSig : Mem 64 → Prop :=
        ScalarMem tSlotPtr (asVec.getD i.toNat polyZero) ⋆ region pkSlotPtr 384 ⋆
        OtherT ⋆ RestBase
      refine wpRoInd_call_m hCbd ⟨sigma, TRestNoErrSig, hsigL, hro.2, hdt,
        by dsimp only [Arg.val, TLoopRest, TRestNoErrSig] at hmtF ⊢
           rw [ptr32_u8]; fperm hmtF,
        fun m9 hm9 hd9 => ?_⟩
      dsimp only [Arg.val] at hm9; rw [ptr32_u8, h3iU8] at hm9
      refine wpRoInd_call_m hNtt ⟨samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (3 + i.toNat))),
        Eq (sigma.At (hshPtr + 32#64)) ⋆ TRestNoErrSig,
        samplePolyCBD2_canonical _, hro.1, hd9, by fperm hm9, fun m10 hm10 hd10 => ?_⟩
      let ePoly := ntt (samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (3 + i.toNat))))
      have heCan : polyCanonical ePoly := ntt_canonical _
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestAdd : Mem 64 → Prop :=
        ScalarMem errPtr ePoly ⋆ region pkSlotPtr 384 ⋆ OtherT ⋆
        Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase
      let RestAdd2 : Mem 64 → Prop :=
        region pkSlotPtr 384 ⋆ OtherT ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase
      have hm10_a0 : (region tSlotPtr bsslMlKemScalarBytes ⋆ RestAdd) m10 := by
        have h1 : (ScalarMem tSlotPtr (asVec.getD i.toNat polyZero) ⋆ RestAdd) m10 := by
          dsimp only [TRestNoErrSig, RestAdd] at hm10 ⊢; fperm hm10
        exact sep_mono (fun _ h => scalar_to_region512 (hasVecCan.2 i.toNat hiLt3).1 h) h1
      have hsd_err : ∀ mx, ScalarMem errPtr ePoly mx → mx.inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split (P := ScalarMem errPtr ePoly)
          (Q := Eq (sigma.At (hshPtr + 32#64)) ⋆ TRestNoErrSig) hm10 hd10
        rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
        intro mx hmx
        obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 heCan.1 hmx0
        obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 heCan.1 hmx
        exact At_inter_empty_of_len hdx0 (by omega)
      have hm10_a1 : (ScalarMem tSlotPtr (asVec.getD i.toNat polyZero) ⋆
          ScalarMem errPtr ePoly ⋆ (fun mf => RestAdd2 mf ∧ mf.inter ro.mem = ∅)) m10 := by
        have h1 : ((ScalarMem tSlotPtr (asVec.getD i.toNat polyZero) ⋆
            ScalarMem errPtr ePoly) ⋆ RestAdd2) m10 := by
          dsimp only [TRestNoErrSig, RestAdd2] at hm10 ⊢; fperm hm10
        have h2 := sep_inter_empty_split h1 hd10
        have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
      refine wpRoInd_call_m hAdd ⟨asVec.getD i.toNat polyZero, ePoly,
        fun mf => RestAdd2 mf ∧ mf.inter ro.mem = ∅,
        hasVecCan.2 i.toNat hiLt3, heCan,
        by dsimp only [Arg.val]; rw [h512]; exact hm10_a1, fun m11 hm11 => ?_⟩
      dsimp only [Arg.val] at hm11; rw [h512] at hm11
      rw [← htHatEntry i.toNat hiLt3] at hm11
      have hm11_join : (ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
          (fun mf => RestAdd mf ∧ mf.inter ro.mem = ∅)) m11 := by
        have h1 : ((ScalarMem errPtr ePoly ⋆ (fun mf => RestAdd2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            ScalarMem tSlotPtr (tHat.getD i.toNat polyZero)) m11 := by fperm hm11
        have hrep : ∀ mf, (ScalarMem errPtr ePoly ⋆
            (fun mr => RestAdd2 mr ∧ mr.inter ro.mem = ∅)) mf →
            RestAdd mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_err mx h⟩) hmf)
          exact ⟨by dsimp only [RestAdd, RestAdd2] at h2 ⊢; fperm h2.1, h2.2⟩
        have h2 := sep_mono hrep h1; fperm h2
      obtain ⟨hm11_p, hd11⟩ := mlkem_region_update_inter hm10_a0 hd10
        (fun _ h => scalar_to_region512 (htHatCan.2 i.toNat hiLt3).1 h) hm11_join
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestE12 : Mem 64 → Prop :=
        ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆ ScalarMem errPtr ePoly ⋆
        OtherT ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase
      let RestE12_2 : Mem 64 → Prop :=
        ScalarMem errPtr ePoly ⋆ OtherT ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase
      have hm11_e0 : (region pkSlotPtr 384 ⋆ RestE12) m11 := by
        dsimp only [RestAdd, RestE12] at hm11_p ⊢; fperm hm11_p
      have hsd_t : ∀ mx, ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) mx →
          mx.inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split
          (P := ScalarMem tSlotPtr (tHat.getD i.toNat polyZero)) (Q := RestAdd) hm11_p hd11
        rw [sep_iff] at h1; obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := h1
        intro mx hmx
        obtain ⟨bs0, hl0, rfl⟩ := scalar_to_region512 (htHatCan.2 i.toNat hiLt3).1 hmx0
        obtain ⟨bs1, hl1, rfl⟩ := scalar_to_region512 (htHatCan.2 i.toNat hiLt3).1 hmx
        exact At_inter_empty_of_len hdx0 (by omega)
      have hm11_e1 : (region pkSlotPtr 384 ⋆
          ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
          (fun mf => RestE12_2 mf ∧ mf.inter ro.mem = ∅)) m11 := by
        have h1 : ((region pkSlotPtr 384 ⋆
            ScalarMem tSlotPtr (tHat.getD i.toNat polyZero)) ⋆ RestE12_2) m11 := by
          dsimp only [RestE12, RestE12_2] at hm11_e0 ⊢; fperm hm11_e0
        have h2 := sep_inter_empty_split h1 hd11
        have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
      have htB4096 : polyBound 4096 (tHat.getD i.toNat polyZero) :=
        ⟨(htHatCan.2 i.toNat hiLt3).1, fun idx hidx => by
          have := (htHatCan.2 i.toNat hiLt3).2 idx hidx
          have : mlkemQ = 3329 := rfl; omega⟩
      refine wpRoInd_call_m hEnc12 ⟨tHat.getD i.toNat polyZero,
        fun mf => RestE12_2 mf ∧ mf.inter ro.mem = ∅,
        htB4096, by dsimp only [Arg.val]; rw [h384, h512]; exact hm11_e1,
        fun m12 hm12 => ?_⟩
      dsimp only [Arg.val] at hm12; rw [h384, h512] at hm12
      have hm12_join : (Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr) ⋆
          (fun mf => RestE12 mf ∧ mf.inter ro.mem = ∅)) m12 := by
        have h1 : ((ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
            (fun mf => RestE12_2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr)) m12 := by
          fperm hm12
        have hrep : ∀ mf, (ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
            (fun mr => RestE12_2 mr ∧ mr.inter ro.mem = ∅)) mf →
            RestE12 mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_inter_empty_join (sep_mono (fun mx h => ⟨h, hsd_t mx h⟩) hmf)
          exact ⟨by dsimp only [RestE12, RestE12_2] at h2 ⊢; fperm h2.1, h2.2⟩
        have h2 := sep_mono hrep h1; fperm h2
      obtain ⟨hm12_p, hd12⟩ := mlkem_region_update_inter hm11_e0 hd11
        (fun _ (h : Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr) _) =>
          ⟨_, byteEncode12_length _, h.symm⟩) hm12_join
      have hm12_back : (ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
          Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr) ⋆
          OtherT ⋆ TLoopRest) m12 := by
        have h1 : (ScalarMem errPtr ePoly ⋆
            (ScalarMem tSlotPtr (tHat.getD i.toNat polyZero) ⋆
              Eq ((byteEncode 12 (tHat.getD i.toNat polyZero)).At pkSlotPtr) ⋆
              OtherT ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ RestBase)) m12 := by
          dsimp only [RestE12] at hm12_p; fperm hm12_p
        have h2 := sep_mono (fun _ h => scalar_to_region512 heCan.1 h) h1
        dsimp only [TLoopRest]; fperm h2
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ihT (i + 1#64, ()) m12 hdecT
        ⟨hi1Le, hd12, by rw [hi1Eq]; exact hUnfocusT m12 hm12_back⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hileT hltT
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq] at hmt
      dsimp only [tSlot, pkSlot, TLoopRest] at hmt
      simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
        show 384 * 1 = 384 from rfl, show 384 * 2 = 768 from rfl, BitVec.add_zero,
        show 0 < 3 from by decide, show 1 < 3 from by decide, show 2 < 3 from by decide,
        ↓reduceIte] at hmt
      exact hk mt (by fperm [VecMem] hmt) hdt

private theorem wpRoInd_keygen_tail {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {outPkPtr privPtr seedPtr augPtr hshPtr scPtr errPtr : BitVec 64}
    {tHat sHat : PolyVec} {matB : PolyMat}
    {rho sigma augBs seed64 : List UInt8} {R : Mem 64 → Prop} {mt : Mem 64}
    (hrhoL : rho.length = 32) (hsigL : sigma.length = 32)
    (haugL : augBs.length = 33) (hseedL : seed64.length = 64)
    (hro : KeccakRoMem ro)
    (hmt : (VecMem privPtr tHat ⋆
      Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
      Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
      Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
      region (outPkPtr + 1152#64) 32 ⋆ region errPtr bsslMlKemScalarBytes ⋆
      Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
      MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
      MulcacheMem scPtr (vecMulcache sHat) ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
      region (privPtr + 1568#64) 32 ⋆ region (privPtr + 7744#64) 32 ⋆
      Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R) mt)
    (hdt : mt.inter ro.mem = ∅)
    (hk : ∀ m19,
      let ekOut := vecByteEncode 12 tHat ++ rho
      ((Eq (ekOut.At outPkPtr) ⋆
        MlKemPrivMem privPtr tHat rho (sha3_256 ekOut) matB sHat (seed64.drop 32) ⋆
        Eq (seed64.At seedPtr) ⋆ R) ⋆
        region augPtr 33 ⋆ region hshPtr 64 ⋆ region scPtr 768 ⋆ region errPtr 512) m19 →
      m19.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m19) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var outPkPtr, .imm (1152 : BitVec 64), ()) } fun aPkR =>
        .let_ { sig := [i64, i64], code := .add i64,
                args := (.var privPtr, .imm (1536 : BitVec 64), ()) } fun pR =>
          .let_ { sig := [i32], code := .sext 32 64, args := (.imm (0 : BitVec 32), ()) } fun z0 =>
            .let_ { sig := [i64, i64], code := .add i64, args :=
              (.var pR.1, .var z0.1, ()) } fun aR =>
              .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                (Arg.var aPkR.1, Arg.var aR.1, Arg.imm (32 : BitVec 64), ()) fun _ =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var privPtr, .imm (1568 : BitVec 64), ()) } fun pH =>
                  .let_ { sig := [i32], code := .sext 32 64,
                          args := (.imm (0 : BitVec 32), ()) } fun z1 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var pH.1, .var z1.1, ()) } fun aH =>
                      .call (as := [i64, i64, i64, i64, i32]) (bs := [i32]) "bssl_keccak_oneshot"
                        (Arg.var aH.1, Arg.imm (32 : BitVec 64), Arg.var outPkPtr,
                          Arg.imm (1184 : BitVec 64), Arg.imm (0 : BitVec 32), ()) fun _ =>
                        .let_ { sig := [i64, i64], code := .add i64,
                                args := (.var privPtr, .imm (7744 : BitVec 64), ()) } fun pF =>
                          .let_ { sig := [i32], code := .sext 32 64,
                                  args := (.imm (0 : BitVec 32), ()) } fun z2 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var pF.1, .var z2.1, ()) } fun aF =>
                              .let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var seedPtr, .imm (32 : BitVec 64), ()) } fun aS =>
                                .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                                  (Arg.var aF.1, Arg.var aS.1, Arg.imm (32 : BitVec 64), ())
                                  fun _ =>
                                  .let_ { sig := [i32], code := .sext 32 64,
                                          args := (.imm (0 : BitVec 32), ()) } fun za =>
                                    .let_ { sig := [i64, i64], code := .add i64,
                                            args := (.var augPtr, .var za.1, ()) } fun aa =>
                                      .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                                        (Arg.var aa.1, Arg.imm (33 : BitVec 64), ()) fun _ =>
                                        .let_ { sig := [i32], code := .sext 32 64,
                                                args := (.imm (0 : BitVec 32), ()) } fun zh =>
                                          .let_ { sig := [i64, i64], code := .add i64,
                                                  args := (.var hshPtr, .var zh.1, ()) } fun ah =>
                                            .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                                              (Arg.var ah.1, Arg.imm (64 : BitVec 64), ()) fun _ =>
                                              .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                                                (Arg.var scPtr, Arg.imm (768 : BitVec 64), ())
                                                fun _ =>
                                                .call (as := [i64, i64]) (bs := [])
                                                  "bssl_memzero_u8"
                                                  (Arg.var errPtr, Arg.imm (512 : BitVec 64), ())
                                                  fun _ => k) mt := by
  have hd32L : (seed64.take 32).length = 32 := by rw [List.length_take, hseedL]; rfl
  have hz32L : (seed64.drop 32).length = 32 := by rw [List.length_drop, hseedL]
  have hrhoOff : privPtr + (1536 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
      privPtr + 1536#64 := by
    have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    rw [h0, BitVec.add_zero]; rfl
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestC3 : Mem 64 → Prop :=
    VecMem privPtr tHat ⋆ Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
    Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
    Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
    region errPtr bsslMlKemScalarBytes ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆
    Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ MatMem (privPtr + 1600#64) matB ⋆
    VecMem (privPtr + 6208#64) sHat ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
    Eq (rho.At (privPtr + 1536#64)) ⋆ region (privPtr + 1568#64) 32 ⋆
    region (privPtr + 7744#64) 32 ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
    Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
  have hmt_c3 : (region (outPkPtr + 1152#64) 32 ⋆ RestC3) mt := by
    dsimp only [RestC3]; fperm hmt
  refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨rho,
    fun mf => RestC3 mf ∧ mf.inter ro.mem = ∅,
    by simpa using hrhoL,
    by dsimp only [vals, Arg.val]
       rw [show (1152 : BitVec 64) = 1152#64 from rfl]
       exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hmt_c3 hdt),
    Or.inl fun mr hmr => ⟨VecMem privPtr tHat ⋆
      Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
      Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
      Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
      region errPtr bsslMlKemScalarBytes ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆
      Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ MatMem (privPtr + 1600#64) matB ⋆
      VecMem (privPtr + 6208#64) sHat ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
      region (privPtr + 1568#64) 32 ⋆ region (privPtr + 7744#64) 32 ⋆
      Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
      by dsimp only [RestC3] at hmr; rw [hrhoOff]; fperm hmr.1⟩,
    fun m13 hm13 => ?_⟩))
  dsimp only [vals, Arg.val] at hm13
  rw [show (1152 : BitVec 64) = 1152#64 from rfl] at hm13
  obtain ⟨hm13_p, hd13⟩ := mlkem_region_update_inter hmt_c3 hdt
    (fun _ (h : Eq (rho.At (outPkPtr + 1152#64)) _) => ⟨_, hrhoL, h.symm⟩) hm13
  let ekOut := vecByteEncode 12 tHat ++ rho
  have hekOutAt : Eq (ekOut.At outPkPtr) =
      (Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
        Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
        Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
        Eq (rho.At (outPkPtr + 1152#64))) := by
    let e0 := byteEncode 12 (tHat.getD 0 polyZero)
    let e1 := byteEncode 12 (tHat.getD 1 polyZero)
    let e2 := byteEncode 12 (tHat.getD 2 polyZero)
    have hl0 : e0.length = 384 := byteEncode12_length _
    have hl1 : e1.length = 384 := byteEncode12_length _
    have hl2 : e2.length = 384 := byteEncode12_length _
    have hekDef : ekOut = e0 ++ (e1 ++ (e2 ++ rho)) := by
      dsimp only [ekOut, vecByteEncode, mlkemK]
      rw [show List.range 3 = [0, 1, 2] from rfl]; simp [e0, e1, e2, List.append_assoc]
    have ha1 := Mem.At_append_sep e2 rho (outPkPtr + 768#64) (by omega)
    have ha2 := Mem.At_append_sep e1 (e2 ++ rho) (outPkPtr + 384#64)
      (by rw [List.length_append]; omega)
    have ha3 := Mem.At_append_sep e0 (e1 ++ (e2 ++ rho)) outPkPtr
      (by rw [List.length_append, List.length_append]; omega)
    rw [hl2, BitVec.add_assoc, show (768#64 : BitVec 64) + 384#64 = 1152#64 from rfl] at ha1
    rw [hl1, BitVec.add_assoc, show (384#64 : BitVec 64) + 384#64 = 768#64 from rfl] at ha2
    rw [hl0] at ha3
    rw [hekDef, ha3, ha2, ha1]; simp only [sep_assoc]; rfl
  have hekOutL : ekOut.length = 1184 := by
    dsimp only [ekOut, vecByteEncode, mlkemK]
    rw [show List.range 3 = [0, 1, 2] from rfl]; simp [byteEncode12_length, hrhoL]
  have hm13_ek : (region (privPtr + 1568#64) 32 ⋆ Eq (ekOut.At outPkPtr) ⋆
      VecMem privPtr tHat ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
      MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
      region (privPtr + 7744#64) 32 ⋆ region errPtr bsslMlKemScalarBytes ⋆
      MulcacheMem scPtr (vecMulcache sHat) ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆
      Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
      Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R) m13 := by
    have h1 : ((Eq ((byteEncode 12 (tHat.getD 0 polyZero)).At outPkPtr) ⋆
        Eq ((byteEncode 12 (tHat.getD 1 polyZero)).At (outPkPtr + 384#64)) ⋆
        Eq ((byteEncode 12 (tHat.getD 2 polyZero)).At (outPkPtr + 768#64)) ⋆
        Eq (rho.At (outPkPtr + 1152#64))) ⋆ region (privPtr + 1568#64) 32 ⋆
        VecMem privPtr tHat ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
        MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
        region (privPtr + 7744#64) 32 ⋆ region errPtr bsslMlKemScalarBytes ⋆
        MulcacheMem scPtr (vecMulcache sHat) ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆
        Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
        Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R) m13 := by
      dsimp only [RestC3] at hm13_p; fperm hm13_p
    rw [← hekOutAt] at h1; fperm h1
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  have hpkhOff : privPtr + (1568 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
      privPtr + 1568#64 := by
    have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    rw [h0, BitVec.add_zero]; rfl
  refine wpRoInd_call_m hHash ?_
  dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
  have hcfg0 : ¬ (¬ keccakConfigValid (0 : BitVec 32).toNat = true ∨
      (keccakReqOutLen (0 : BitVec 32).toNat ≠ 0 ∧
        (32 : BitVec 64).toNat ≠ keccakReqOutLen (0 : BitVec 32).toNat)) := by decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg0)]
  refine ⟨ekOut, Eq (ekOut.At outPkPtr) ⋆ VecMem privPtr tHat ⋆
      Eq (rho.At (privPtr + 1536#64)) ⋆ MatMem (privPtr + 1600#64) matB ⋆
      VecMem (privPtr + 6208#64) sHat ⋆ region (privPtr + 7744#64) 32 ⋆
      region errPtr bsslMlKemScalarBytes ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
      Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
      Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
    hro, hd13, by simpa using hekOutL, by rw [hpkhOff]; fperm hm13_ek,
    Or.inr (Or.inl fun mr hmr => ⟨VecMem privPtr tHat ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
      MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
      region (privPtr + 7744#64) 32 ⋆ region errPtr bsslMlKemScalarBytes ⋆
      MulcacheMem scPtr (vecMulcache sHat) ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆
      Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
      Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R, by fperm hmr⟩),
    fun m14 hm14 hd14 => ?_⟩
  rw [hpkhOff] at hm14
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  have hfoOff : privPtr + (7744 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
      privPtr + 7744#64 := by
    have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    rw [h0, BitVec.add_zero]; rfl
  let RestC4 : Mem 64 → Prop :=
    Eq ((sha3_256 ekOut).At (privPtr + 1568#64)) ⋆ Eq (ekOut.At outPkPtr) ⋆
    VecMem privPtr tHat ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
    MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
    region errPtr bsslMlKemScalarBytes ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
    Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
    Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
  have hm14_c4 : (region (privPtr + 7744#64) 32 ⋆ RestC4) m14 := by
    dsimp only [RestC4, sha3_256]; fperm hm14
  refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨seed64.drop 32,
    fun mf => RestC4 mf ∧ mf.inter ro.mem = ∅,
    by simpa using hz32L,
    by dsimp only [vals, Arg.val]; rw [hfoOff]
       exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm14_c4 hd14),
    Or.inl fun mr hmr => ⟨Eq ((sha3_256 ekOut).At (privPtr + 1568#64)) ⋆
      Eq (ekOut.At outPkPtr) ⋆ VecMem privPtr tHat ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
      MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
      region errPtr bsslMlKemScalarBytes ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
      Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
      Eq ((seed64.take 32).At seedPtr) ⋆ R,
      by dsimp only [RestC4] at hmr
         rw [show (32 : BitVec 64) = 32#64 from rfl]; fperm hmr.1⟩,
    fun m15 hm15 => ?_⟩))
  dsimp only [vals, Arg.val] at hm15; rw [hfoOff] at hm15
  obtain ⟨hm15_p, hd15⟩ := mlkem_region_update_inter hm14_c4 hd14
    (fun _ (h : Eq ((seed64.drop 32).At (privPtr + 7744#64)) _) => ⟨_, hz32L, h.symm⟩) hm15
  let FinalOut : Mem 64 → Prop :=
    Eq (ekOut.At outPkPtr) ⋆
    MlKemPrivMem privPtr tHat rho (sha3_256 ekOut) matB sHat (seed64.drop 32) ⋆
    Eq (seed64.At seedPtr) ⋆ R
  have hseedAt := Mem.At_append_sep (seed64.take 32) (seed64.drop 32) seedPtr
    (by rw [hd32L, hz32L]; decide)
  rw [hd32L, List.take_append_drop] at hseedAt
  have hhgAt := Mem.At_append_sep rho sigma hshPtr (by rw [hrhoL, hsigL]; decide)
  rw [hrhoL] at hhgAt
  have hm15_regs : (region augPtr 33 ⋆ region hshPtr 64 ⋆ region scPtr 768 ⋆
      region errPtr 512 ⋆ FinalOut) m15 := by
    have h1 : (Eq (augBs.At augPtr) ⋆ (Eq (rho.At hshPtr) ⋆ Eq (sigma.At (hshPtr + 32#64))) ⋆
        MulcacheMem scPtr (vecMulcache sHat) ⋆ region errPtr bsslMlKemScalarBytes ⋆
        (Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64))) ⋆
        Eq (ekOut.At outPkPtr) ⋆
        MlKemPrivMem privPtr tHat rho (sha3_256 ekOut) matB sHat (seed64.drop 32) ⋆ R) m15 := by
      dsimp only [RestC4, MlKemPrivMem, MlKemPubMem] at hm15_p ⊢; fperm hm15_p
    rw [← hhgAt, ← hseedAt] at h1
    have ha := sep_mono (fun _ (h : Eq (augBs.At augPtr) _) =>
      show region augPtr 33 _ from ⟨augBs, haugL, h.symm⟩) (by fperm h1)
    have hb := sep_mono (fun _ (h : Eq ((rho ++ sigma).At hshPtr) _) =>
      show region hshPtr 64 _ from
        ⟨rho ++ sigma, by rw [List.length_append, hrhoL, hsigL], h.symm⟩) (by fperm ha)
    have hc := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm hb)
    dsimp only [FinalOut, bsslMlKemMulcacheBytes, bsslMlKemScalarBytes] at hc ⊢
    fperm hc
  refine wpRoInd_memzero_u8_arr hZero 33 (by decide)
    (by fperm hm15_regs : (region augPtr 33 ⋆ (region hshPtr 64 ⋆ region scPtr 768 ⋆
      region errPtr 512 ⋆ FinalOut)) m15) hd15 fun m16 hm16 hd16 => ?_
  refine wpRoInd_memzero_u8_arr hZero 64 (by decide)
    (by fperm hm16 : (region hshPtr 64 ⋆ (region augPtr 33 ⋆ region scPtr 768 ⋆
      region errPtr 512 ⋆ FinalOut)) m16) hd16 fun m17 hm17 hd17 => ?_
  refine wpRoInd_memzero_region hZero 768 (by decide)
    (by fperm hm17 : (region scPtr 768 ⋆ (region augPtr 33 ⋆ region hshPtr 64 ⋆
      region errPtr 512 ⋆ FinalOut)) m17) hd17 fun m18 hm18 hd18 => ?_
  refine wpRoInd_memzero_region hZero 512 (by decide)
    (by fperm hm18 : (region errPtr 512 ⋆ (region augPtr 33 ⋆ region hshPtr 64 ⋆
      region scPtr 768 ⋆ FinalOut)) m18) hd18 fun m19 hm19 hd19 => ?_
  exact hk m19 (by dsimp only [FinalOut] at hm19 ⊢; fperm hm19) hd19

private theorem sep_dealloc_ro {ro : RoState} {P : Mem 64 → Prop} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hm : (P ⋆ region p n) m) (hd : m.inter ro.mem = ∅) :
    ∃ m', (Eq m' ⋆ region p n) m ∧ P m' ∧ m'.inter ro.mem = ∅ := by
  have hs := sep_inter_empty_split hm hd
  rw [sep_iff] at hs
  obtain ⟨m', mr, rfl, hdj, ⟨hP, hd'⟩, ⟨hreg, _⟩⟩ := hs
  exact ⟨m', sep_iff.mpr ⟨m', mr, rfl, hdj, rfl, hreg⟩, hP, hd'⟩

private theorem vecAdd_canonical (a b : PolyVec) : vecCanonical (vecAdd a b) := by
  refine ⟨by simp [vecAdd, mlkemK], fun r hr => ?_⟩
  dsimp only [vecAdd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.getD_some]
  exact polyAdd_canonical _ _

private theorem matVecMulNTT_canonical (matA : PolyMat) (v : PolyVec) :
    vecCanonical (matVecMulNTT matA v) := by
  refine ⟨by simp [matVecMulNTT, mlkemK], fun r hr => ?_⟩
  dsimp only [matVecMulNTT, vecInnerProdNTT]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by exact hr : r < mlkemK), Option.map_some, Option.getD_some]
  simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
  exact polyAdd_canonical _ _

private theorem vecNtt3_canonical (f : Nat → Poly) :
    vecCanonical (vecNtt ((List.range mlkemK).map f)) := by
  have hvec3 : ∀ (a b c : Poly), polyCanonical a → polyCanonical b → polyCanonical c →
      vecCanonical [a, b, c] := fun a b c ha hb hc => by
    refine ⟨rfl, fun r hr => ?_⟩
    have hk : mlkemK = 3 := rfl
    have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  dsimp only [vecNtt]
  simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil]
  exact hvec3 _ _ _ (ntt_canonical _) (ntt_canonical _) (ntt_canonical _)

/-! ## 2. Main Proof: `bssl_mlkem768_generate_key_seed_wp` -/

/-- WP soundness proof for `bssl_mlkem768_generate_key_seed` against
`bsslMlkem768GenerateKeySeedSpec`. -/
public theorem bssl_mlkem768_generate_key_seed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hExp : Γ.Has "mlkem_matrix_expand" (mlkemMatrixExpandSpec ro))
    (hCbd : Γ.Has "mlkem_cbd_eta2_prf" (mlkemCbdEta2PrfSpec ro))
    (hNtt : Γ.Has "bssl_mlkem_scalar_ntt" (bsslMlkemScalarNttSpec ro))
    (hMc : Γ.Has "mlkem_vec_mulcache_compute" (mlkemVecMulcacheComputeSpec ro))
    (hMatMul : Γ.Has "mlkem_matrix_mult" mlkemMatrixMultSpec)
    (hAdd : Γ.Has "mlkem_scalar_add" mlkemScalarAddSpec)
    (hEnc12 : Γ.Has "mlkem_scalar_encode_12" mlkemScalarEncode12Spec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMlkem768GenerateKeySeedSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem768_generate_key_seed_body xs m Q X := by
  rintro ⟨outPkPtr, privPtr, seedPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslMlkem768GenerateKeySeedSpec at hpre
  unfold Func.wpRoInd bssl_mlkem768_generate_key_seed_body
  dsimp only at hpre ⊢
  by_cases hnull : outPkPtr = 0#64 ∨ privPtr = 0#64 ∨ seedPtr = 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnull)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : outPkPtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : privPtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        have h3 : seedPtr = 0#64 := by
          rcases hnull with h | h | h <;> first | exact h | contradiction
        refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h3] at hf; cases hf)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnull)] at hpre
    have hne1 : outPkPtr ≠ 0#64 := fun h => hnull (Or.inl h)
    have hne2 : privPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inl h))
    have hne3 : seedPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr h))
    rcases hpre with ⟨seed64, ek, dk, R, hseedL, hkgRef, hro, hd0, hm0, hQ⟩
    have hseedL' : seed64.length = 64 := hseedL
    have hd32L : (seed64.take 32).length = 32 := by rw [List.length_take, hseedL']; rfl
    have hz32L : (seed64.drop 32).length = 32 := by rw [List.length_drop, hseedL']
    -- Unpack mlkem768KeyGenInternal + kpkeKeyGen
    unfold mlkem768KeyGenInternal at hkgRef
    simp only [hd32L, hz32L, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at hkgRef
    cases hkp : kpkeKeyGen (seed64.take 32) with
    | none => rw [hkp] at hkgRef; cases hkgRef
    | some p =>
      rcases p with ⟨ek', dkPke'⟩
      rw [hkp] at hkgRef; simp only [Option.some.injEq, Prod.mk.injEq] at hkgRef
      rcases hkgRef with ⟨rfl, rfl⟩
      unfold kpkeKeyGen at hkp
      simp only [hd32L, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkp
      let g := sha3_512 (seed64.take 32 ++ [UInt8.ofNat mlkemK])
      have hgL : g.length = 64 := sha3_512_len _
      let rho := g.take 32
      let sigma := g.drop 32
      have hrhoL : rho.length = 32 := by dsimp only [rho]; rw [List.length_take, hgL]; rfl
      have hsigL : sigma.length = 32 := by dsimp only [sigma]; rw [List.length_drop, hgL]
      cases hexpA : expandMatrixA rho with
      | none => change (match expandMatrixA rho with | none => none | some _ => _) = _ at hkp
                rw [hexpA] at hkp; cases hkp
      | some matA =>
        change (match expandMatrixA rho with
          | none => none
          | some matA => some (vecByteEncode 12 (vecAdd (matVecMulNTT matA (vecNtt
              ((List.range mlkemK).map fun i => samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i)))))
              (vecNtt ((List.range mlkemK).map fun i =>
                samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (mlkemK + i)))))) ++ rho,
            vecByteEncode 12 (vecNtt ((List.range mlkemK).map fun i =>
              samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i)))))) = some (ek', dkPke') at hkp
        rw [hexpA] at hkp; simp only [Option.some.injEq, Prod.mk.injEq] at hkp
        rcases hkp with ⟨rfl, rfl⟩
        obtain ⟨matB, hexpB, hmatTransEq, _⟩ :=
          (expandMatrixA_iff_expandMatrixABssl rho).1 matA hexpA
        -- Pass 3 null checks
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        refine mlkem_wp_jnz (fun ht => False.elim (hne1 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        refine mlkem_wp_jnz (fun ht => False.elim (hne2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        refine mlkem_wp_jnz (fun ht => False.elim (hne3 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        -- Stackalloc 1: u8 aug[33] (4*8 + 1 zero-init)
        refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun augPtr bsAug _
          hbsAugL hbsAugDisj m_aug hm_aug doneAug hDoneAug => ?_
        obtain ⟨hm_aug0, hd_aug0⟩ := stackalloc_region_disj hbsAugL hd0 hbsAugDisj hm_aug
        have hsp33 : region augPtr 33 = (region augPtr 32 ⋆ region (augPtr + 32#64) 1) := by
          rw [show (33 : Nat) = 32 + 1 from rfl, region_split (by decide)]
        rw [hsp33] at hm_aug0
        refine wpRoInd_zero_slots64 4 (by decide) (by decide)
          (by fperm hm_aug0 :
            (region augPtr (8 * 4) ⋆ (region (augPtr + 32#64) 1 ⋆ Eq m)) m_aug)
          hd_aug0 fun m_aug1 hm_aug1 hd_aug1 => ?_
        refine wpRoInd_zero_tail1 32 (by fperm hm_aug1) hd_aug1 fun m_aug2 hm_aug2 hd_aug2 => ?_
        -- Stackalloc 2: u8 hashed[64] (8*8 zero-init)
        refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun hshPtr bsHsh _
          hbsHshL hbsHshDisj m_hsh hm_hsh doneHsh hDoneHsh => ?_
        obtain ⟨hm_hsh0, hd_hsh0⟩ := stackalloc_region_disj hbsHshL hd_aug2 hbsHshDisj hm_hsh
        refine wpRoInd_zero_slots64 8 (by decide) (by decide) hm_hsh0 hd_hsh0
          fun m0 hm0_h hd0_h => ?_
        have hseedSp : seed64 = seed64.take 32 ++ seed64.drop 32 :=
          (List.take_append_drop 32 seed64).symm
        have hseedAt := Mem.At_append_sep (seed64.take 32) (seed64.drop 32) seedPtr
          (by rw [hd32L, hz32L]; decide)
        rw [hd32L, ← hseedSp] at hseedAt
        have hm0_all : (region augPtr 32 ⋆ region (augPtr + 32#64) 1 ⋆ region hshPtr 64 ⋆
            region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemPrivBytes ⋆
            Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R)
            m0 := by
          have hh : (region hshPtr 64 ⋆ Eq m_aug2) m0 := hm0_h
          rw [sep_iff] at hh; obtain ⟨mh, ma, rfl, hdj1, hrh, rfl⟩ := hh
          have hma' : (Eq m ⋆ (region augPtr 32 ⋆ region (augPtr + 32#64) 1)) m_aug2 := by
            fperm hm_aug2
          rw [sep_iff] at hma'; obtain ⟨mm, mau, rfl, hdj2, rfl, hmau⟩ := hma'
          have hm0' := hm0; rw [hseedAt] at hm0'
          have h1 := sep_iff.mpr ⟨m, mau, rfl, hdj2, hm0', hmau⟩
          have h2 := sep_iff.mpr ⟨mh, m.union mau, rfl, hdj1, hrh, h1⟩
          fperm h2
        -- Step 1: bssl_memcpy_u8(&aug[0], seed64, 32)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        let RestC1 : Mem 64 → Prop :=
          region (augPtr + 32#64) 1 ⋆ region hshPtr 64 ⋆ region outPkPtr mlkem768EkBytes ⋆
          region privPtr bsslMlKemPrivBytes ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
          Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        have hm0_c1 : (region augPtr 32 ⋆ RestC1) m0 := by dsimp only [RestC1]; fperm hm0_all
        refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨seed64.take 32,
          fun mf => RestC1 mf ∧ mf.inter ro.mem = ∅,
          by simpa using hd32L,
          by dsimp only [vals, Arg.val];
             rw [ptr0_u8]; exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm0_c1 hd0_h),
          Or.inl fun mr hmr => ⟨region (augPtr + 32#64) 1 ⋆ region hshPtr 64 ⋆
            region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemPrivBytes ⋆
            Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
            by dsimp only [RestC1] at hmr; fperm hmr.1⟩,
          fun m1 hm1 => ?_⟩))
        dsimp only [vals, Arg.val] at hm1; rw [ptr0_u8] at hm1
        obtain ⟨hm1_p, hd1⟩ := mlkem_region_update_inter hm0_c1 hd0_h
          (fun _ (h : Eq ((seed64.take 32).At augPtr) _) => ⟨_, hd32L, h.symm⟩) hm1
        -- Step 2: aug[32] = 3u
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
          exact hp) ?_)
        obtain ⟨b32, hm1_c⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
          region_to_cell_bits (a := augPtr + 32#64) (b := 1) h)
          (by dsimp only [RestC1] at hm1_p; fperm hm1_p))
        obtain ⟨hst32, hm2⟩ := store_cell (t := i8) (3 : BitVec 8) (by decide) hm1_c
        refine mlkem_wp_store (by dsimp only [Arg.val]; rw [ptr32_u8]; exact hst32) ?_
        dsimp only [Arg.val]; rw [ptr32_u8]
        have hd2 : (storeMem m1 i8 (augPtr + 32#64) (3 : BitVec 8)).inter ro.mem = ∅ :=
          storeMem_inter_eq_empty_of_disjoint hd1 hst32
        let augBs := seed64.take 32 ++ [UInt8.ofNat mlkemK]
        have haugL : augBs.length = 33 := by simp [augBs, hd32L]
        have hcell3 : cell (t := i8) (augPtr + 32#64) (3 : BitVec 8) =
            Eq ([UInt8.ofNat mlkemK].At (augPtr + 32#64)) :=
          (byte_At_eq_cell_i8 (augPtr + 32#64) (UInt8.ofNat mlkemK)).symm
        rw [hcell3] at hm2
        have haugAt :=
          Mem.At_append_sep (seed64.take 32) [UInt8.ofNat mlkemK] augPtr (by simp [hd32L])
        rw [hd32L] at haugAt
        have hm2_aug : (region hshPtr 64 ⋆ (Eq (augBs.At augPtr) ⋆
            region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemPrivBytes ⋆
            Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R))
            (storeMem m1 i8 (augPtr + 32#64) (3 : BitVec 8)) := by
          have h1 : ((Eq ((seed64.take 32).At augPtr) ⋆
            Eq ([UInt8.ofNat mlkemK].At (augPtr + 32#64))) ⋆
              region hshPtr 64 ⋆ region outPkPtr mlkem768EkBytes ⋆
                region privPtr bsslMlKemPrivBytes ⋆
              Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R)
              (storeMem m1 i8 (augPtr + 32#64) (3 : BitVec 8)) := by
            fperm hm2
          rw [← haugAt] at h1; fperm h1
        -- Step 3: bssl_keccak_oneshot(&hashed[0], 64, &aug[0], 33, BSSL_KECCAK_SHA3_512 = 2)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hHash ?_
        dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
        have hcfg2 : ¬ (¬ keccakConfigValid (2 : BitVec 32).toNat = true ∨
            (keccakReqOutLen (2 : BitVec 32).toNat ≠ 0 ∧
              (64 : BitVec 64).toNat ≠ keccakReqOutLen (2 : BitVec 32).toNat)) := by decide
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg2)]
        refine ⟨augBs, Eq (augBs.At augPtr) ⋆ region outPkPtr mlkem768EkBytes ⋆
            region privPtr bsslMlKemPrivBytes ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
            Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
          hro.2, hd2, by simpa using haugL, by rw [ptr0_u8]; exact hm2_aug,
          Or.inr (Or.inl fun mr hmr => ⟨region outPkPtr mlkem768EkBytes ⋆
            region privPtr bsslMlKemPrivBytes ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
            Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R, by rw [ptr0_u8]; fperm hmr⟩),
          fun m3 hm3 hd3 => ?_⟩
        rw [ptr0_u8] at hm3
        have hgEq : keccakSponge (keccakRateBytes (2 : BitVec 32).toNat)
            (keccakDomainSep (2 : BitVec 32).toNat) (64 : BitVec 64).toNat augBs = g := rfl
        rw [hgEq] at hm3
        -- Split hashed (rho || sigma) and priv (6 parts)
        have hgSp : g = rho ++ sigma := (List.take_append_drop 32 g).symm
        have hgAt := Mem.At_append_sep rho sigma hshPtr (by rw [hrhoL, hsigL]; decide)
        rw [hrhoL, ← hgSp] at hgAt
        rw [hgAt, region_priv_split privPtr] at hm3
        -- Step 4: bssl_memcpy_u8(&priv->pub.rho[0], &hashed[0], 32)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        have hrhoOff : privPtr + (1536 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
            privPtr + 1536#64 := by
          have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
          rw [h0, BitVec.add_zero]; rfl
        let RestC2 : Mem 64 → Prop :=
          Eq (rho.At hshPtr) ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (augBs.At augPtr) ⋆
          region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemVecBytes ⋆
          region (privPtr + 1568#64) 32 ⋆ region (privPtr + 1600#64) bsslMlKemMatBytes ⋆
          region (privPtr + 6208#64) bsslMlKemVecBytes ⋆ region (privPtr + 7744#64) 32 ⋆
          Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        have hm3_c2 : (region (privPtr + 1536#64) 32 ⋆ RestC2) m3 := by
          dsimp only [RestC2]; fperm hm3
        refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨rho,
          fun mf => RestC2 mf ∧ mf.inter ro.mem = ∅,
          by simpa using hrhoL,
          by dsimp only [vals, Arg.val];
             rw [hrhoOff]; exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm3_c2 hd3),
          Or.inl fun mr hmr => ⟨Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (augBs.At augPtr) ⋆
            region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemVecBytes ⋆
            region (privPtr + 1568#64) 32 ⋆ region (privPtr + 1600#64) bsslMlKemMatBytes ⋆
            region (privPtr + 6208#64) bsslMlKemVecBytes ⋆ region (privPtr + 7744#64) 32 ⋆
            Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
            by dsimp only [RestC2] at hmr; rw [ptr0_u8]; fperm hmr.1⟩,
          fun m4 hm4 => ?_⟩))
        dsimp only [vals, Arg.val] at hm4; rw [hrhoOff] at hm4
        obtain ⟨hm4_p, hd4⟩ := mlkem_region_update_inter hm3_c2 hd3
          (fun _ (h : Eq (rho.At (privPtr + 1536#64)) _) => ⟨_, hrhoL, h.symm⟩) hm4
        -- Step 5: mlkem_matrix_expand(&priv->pub.m, &priv->pub.rho[0])
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hExp ⟨rho, matB,
          Eq (rho.At hshPtr) ⋆ Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (augBs.At augPtr) ⋆
            region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemVecBytes ⋆
            region (privPtr + 1568#64) 32 ⋆ region (privPtr + 6208#64) bsslMlKemVecBytes ⋆
            region (privPtr + 7744#64) 32 ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
            Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R,
          hrhoL, hexpB, hro.2, hd4,
          by dsimp only [Arg.val, RestC2] at hm4_p ⊢
             rw [hrhoOff, show (1600 : BitVec 64) = 1600#64 from rfl]; fperm hm4_p,
          fun m5 hm5 hd5 => ?_⟩
        dsimp only [Arg.val] at hm5
        rw [hrhoOff, show (1600 : BitVec 64) = 1600#64 from rfl] at hm5
        -- Step 6: Loop 1 (i = 0..3): cbd_eta2_prf + ntt into priv->s.v[i]
        let sHat : PolyVec :=
          vecNtt ((List.range mlkemK).map fun i => samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i)))
        have hsHatCan : vecCanonical sHat := vecNtt3_canonical _
        let SRestNoSig : Mem 64 → Prop :=
          Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆ MatMem (privPtr + 1600#64) matB ⋆
          Eq (rho.At (privPtr + 1536#64)) ⋆ region outPkPtr mlkem768EkBytes ⋆
          region privPtr bsslMlKemVecBytes ⋆ region (privPtr + 1568#64) 32 ⋆
          region (privPtr + 7744#64) 32 ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
          Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        refine wpRoInd_keygen_s_loop (RestNoSig := SRestNoSig) hCbd hNtt hsigL hro
          (by dsimp only [SRestNoSig]; fperm hm5) hd5 fun ml hmVecS hdl => ?_
        -- Stackalloc 3: BSSL_MLKEM768_MULCACHE scache (768 B -> wpRoInd_zero_mem_loop)
        refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun scPtr bsSc _
          hbsScL hbsScDisj m_sc hm_sc doneSc hDoneSc => ?_
        obtain ⟨hm_sc0, hd_sc0⟩ := stackalloc_region_disj hbsScL hdl hbsScDisj hm_sc
        refine wpRoInd_zero_mem_loop 768 (by decide) hm_sc0 hd_sc0 fun m_sc1 hm_sc1 hd_sc1 => ?_
        let SLoopRest : Mem 64 → Prop := Eq (sigma.At (hshPtr + 32#64)) ⋆ SRestNoSig
        have hm_sc_all : (region scPtr bsslMlKemMulcacheBytes ⋆
            VecMem (privPtr + 6208#64) sHat ⋆ SLoopRest) m_sc1 := by
          rw [sep_iff] at hm_sc1; obtain ⟨msc, mml, rfl, hdj, hrsc, rfl⟩ := hm_sc1
          have hmVecS' : (VecMem (privPtr + 6208#64) sHat ⋆ SLoopRest) ml := by
            dsimp only [SLoopRest]; fperm hmVecS
          have h1 := sep_iff.mpr ⟨msc, ml, rfl, hdj, hrsc, hmVecS'⟩
          fperm h1
        -- mlkem_vec_mulcache_compute(&scache, &priv->s)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        refine wpRoInd_call_m hMc ⟨sHat, SLoopRest, hsHatCan, hro.1, hd_sc1,
          by dsimp only [Arg.val]; rw [show (6208 : BitVec 64) = 6208#64 from rfl]; exact hm_sc_all,
          fun m6 hm6 hd6 => ?_⟩
        dsimp only [Arg.val] at hm6; rw [show (6208 : BitVec 64) = 6208#64 from rfl] at hm6
        -- mlkem_matrix_mult(&priv->pub.t, &priv->pub.m, &priv->s, &scache, 1u)
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        have hmatBCan : matCanonical matB := expandMatrixABssl_canonical hexpB
        let RestMM : Mem 64 → Prop :=
          MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
          MulcacheMem scPtr (vecMulcache sHat) ⋆
          Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
          Eq (rho.At (privPtr + 1536#64)) ⋆ region outPkPtr mlkem768EkBytes ⋆
          region (privPtr + 1568#64) 32 ⋆ region (privPtr + 7744#64) 32 ⋆
          Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        let RestMM2 : Mem 64 → Prop :=
          Eq (sigma.At (hshPtr + 32#64)) ⋆ Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
          Eq (rho.At (privPtr + 1536#64)) ⋆ region outPkPtr mlkem768EkBytes ⋆
          region (privPtr + 1568#64) 32 ⋆ region (privPtr + 7744#64) 32 ⋆
          Eq ((seed64.take 32).At seedPtr) ⋆ Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        have hm6_mm0 : (region privPtr bsslMlKemVecBytes ⋆ RestMM) m6 := by
          dsimp only [SLoopRest, SRestNoSig, RestMM] at hm6 ⊢; fperm hm6
        have hdisj_mm : ∀ mx, (MatMem (privPtr + 1600#64) matB ⋆
            VecMem (privPtr + 6208#64) sHat ⋆ MulcacheMem scPtr (vecMulcache sHat)) mx →
            mx.inter ro.mem = ∅ :=
          disj_ro_of_regions3 (p1 := privPtr + 1600#64) (p2 := privPtr + 6208#64) (p3 := scPtr)
            (n1 := bsslMlKemMatBytes) (n2 := bsslMlKemVecBytes) (n3 := bsslMlKemMulcacheBytes)
            (by dsimp only [RestMM, RestMM2] at hm6_mm0 ⊢; fperm hm6_mm0 :
              ((MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
                MulcacheMem scPtr (vecMulcache sHat)) ⋆
                (region privPtr bsslMlKemVecBytes ⋆ RestMM2)) m6) hd6 fun my hmy => by
            have h1 := sep_mono (fun _ h => mat_to_region4608 hmatBCan h) (by fperm hmy)
            have h2 := sep_mono (fun _ h => vec_to_region1536 (hsHatCan.2 0 (by decide)).1
              (hsHatCan.2 1 (by decide)).1 (hsHatCan.2 2 (by decide)).1 h) (by fperm h1)
            have h3 := sep_mono (fun _ h => vecMulcache_to_region768 h) (by fperm h2)
            fperm h3
        have hm6_mm1 : (region privPtr bsslMlKemVecBytes ⋆ MatMem (privPtr + 1600#64) matB ⋆
            VecMem (privPtr + 6208#64) sHat ⋆ MulcacheMem scPtr (vecMulcache sHat) ⋆
            (fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅)) m6 := by
          have h1 : ((region privPtr bsslMlKemVecBytes ⋆ MatMem (privPtr + 1600#64) matB ⋆
              VecMem (privPtr + 6208#64) sHat ⋆ MulcacheMem scPtr (vecMulcache sHat)) ⋆
              RestMM2) m6 := by dsimp only [RestMM, RestMM2] at hm6_mm0 ⊢; fperm hm6_mm0
          have h2 := sep_inter_empty_split h1 hd6
          have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
        refine wpRoInd_call_m hMatMul ⟨matB, sHat, fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅,
          hmatBCan, hsHatCan,
          by dsimp only [Arg.val]
             rw [show (1600 : BitVec 64) = 1600#64 from rfl,
               show (6208 : BitVec 64) = 6208#64 from rfl]
             exact hm6_mm1,
          fun m7 hm7 => ?_⟩
        dsimp only [Arg.val] at hm7
        rw [show (1600 : BitVec 64) = 1600#64 from rfl,
          show (6208 : BitVec 64) = 6208#64 from rfl] at hm7
        have htr1 : (BitVec.setWidth 8 (1 : BitVec 32) = 0#8) = False := by decide
        simp only [htr1, ↓reduceIte] at hm7
        rw [← hmatTransEq] at hm7
        let asVec := matVecMulNTT matA sHat
        have hasVecCan : vecCanonical asVec := matVecMulNTT_canonical matA sHat
        have hm7_join : (VecMem privPtr asVec ⋆
            (fun mf => RestMM mf ∧ mf.inter ro.mem = ∅)) m7 := by
          have h1 : (((MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
              MulcacheMem scPtr (vecMulcache sHat)) ⋆
              (fun mf => RestMM2 mf ∧ mf.inter ro.mem = ∅)) ⋆ VecMem privPtr asVec) m7 := by
            fperm hm7
          have hrep : ∀ mf, ((MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
              MulcacheMem scPtr (vecMulcache sHat)) ⋆
              (fun mr => RestMM2 mr ∧ mr.inter ro.mem = ∅)) mf →
              RestMM mf ∧ mf.inter ro.mem = ∅ := by
            intro mf hmf
            have h2 := sep_inter_empty_join
              (sep_mono (fun mx h => ⟨h, hdisj_mm mx h⟩) hmf)
            exact ⟨by dsimp only [RestMM, RestMM2] at h2 ⊢; fperm h2.1, h2.2⟩
          have h2 := sep_mono hrep h1; fperm h2
        obtain ⟨hm7_p, hd7⟩ := mlkem_region_update_inter hm6_mm0 hd6
          (fun _ h => vec_to_region1536 (hasVecCan.2 0 (by decide)).1
            (hasVecCan.2 1 (by decide)).1 (hasVecCan.2 2 (by decide)).1 h) hm7_join
        -- Stackalloc 4: BSSL_MLKEM_SCALAR err_i (512 B -> wpRoInd_zero_mem_loop)
        refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun errPtr bsErr _
          hbsErrL hbsErrDisj m_err hm_err doneErr hDoneErr => ?_
        obtain ⟨hm_err0, hd_err0⟩ := stackalloc_region_disj hbsErrL hd7 hbsErrDisj hm_err
        refine wpRoInd_zero_mem_loop 512 (by decide) hm_err0 hd_err0 fun m8 hm8_e hd8 => ?_
        have hm8_all : (region errPtr bsslMlKemScalarBytes ⋆ VecMem privPtr asVec ⋆ RestMM) m8 := by
          rw [sep_iff] at hm8_e; obtain ⟨me, m7', rfl, hdj, hre, rfl⟩ := hm8_e
          have h1 := sep_iff.mpr ⟨me, m7, rfl, hdj, hre, hm7_p⟩; fperm h1
        -- Loop 2: i = 0..3: cbd(3+i) -> ntt -> add -> encode_12
        let tHat := vecAdd asVec (vecNtt ((List.range mlkemK).map fun i =>
          samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (mlkemK + i)))))
        have htHatCan : vecCanonical tHat := vecAdd_canonical _ _
        dsimp only [RestMM] at hm8_all
        rw [region_ek_split outPkPtr] at hm8_all
        let TRestBase : Mem 64 → Prop :=
          Eq (rho.At hshPtr) ⋆ Eq (augBs.At augPtr) ⋆
          MatMem (privPtr + 1600#64) matB ⋆ VecMem (privPtr + 6208#64) sHat ⋆
          MulcacheMem scPtr (vecMulcache sHat) ⋆ Eq (rho.At (privPtr + 1536#64)) ⋆
          region (outPkPtr + 1152#64) 32 ⋆ region (privPtr + 1568#64) 32 ⋆
          region (privPtr + 7744#64) 32 ⋆ Eq ((seed64.take 32).At seedPtr) ⋆
          Eq ((seed64.drop 32).At (seedPtr + 32#64)) ⋆ R
        refine wpRoInd_keygen_t_loop (RestBase := TRestBase) hCbd hNtt hAdd hEnc12 hasVecCan
          hsigL hro (by dsimp only [TRestBase]; fperm hm8_all) hd8 fun mt hmt hdt => ?_
        -- Steps 7-9 + 4× memzero via wpRoInd_keygen_tail
        refine wpRoInd_keygen_tail (R := R) hCpy hHash hZero hrhoL hsigL haugL hseedL' hro.2
          (by dsimp only [TRestBase] at hmt; fperm hmt) hdt fun m19 hm19_r hd19 => ?_
        let ekOut := vecByteEncode 12 tHat ++ rho
        let FinalOut : Mem 64 → Prop :=
          Eq (ekOut.At outPkPtr) ⋆
          MlKemPrivMem privPtr tHat rho (sha3_256 ekOut) matB sHat (seed64.drop 32) ⋆
          Eq (seed64.At seedPtr) ⋆ R
        -- Deallocate 4 stack frames: err_i, scache, hashed, aug
        dsimp only [wpRoInd, vals, Arg.val]
        obtain ⟨m_noE, heE, hm_noE, hd_noE⟩ := sep_dealloc_ro
          (P := FinalOut ⋆ region augPtr 33 ⋆ region hshPtr 64 ⋆ region scPtr 768)
          (by dsimp only [FinalOut, ekOut]; fperm hm19_r) hd19
        refine hDoneErr (1#32, ()) m19 ⟨m_noE, heE, ?_⟩
        obtain ⟨m_noSc, heSc, hm_noSc, hd_noSc⟩ := sep_dealloc_ro
          (P := FinalOut ⋆ region augPtr 33 ⋆ region hshPtr 64) (by fperm hm_noE) hd_noE
        refine hDoneSc (1#32, ()) m_noE ⟨m_noSc, heSc, ?_⟩
        obtain ⟨m_noH, heH, hm_noH, hd_noH⟩ := sep_dealloc_ro
          (P := FinalOut ⋆ region augPtr 33) (by fperm hm_noSc) hd_noSc
        refine hDoneHsh (1#32, ()) m_noSc ⟨m_noH, heH, ?_⟩
        obtain ⟨m_out, heA, hm_out, hd_out⟩ := sep_dealloc_ro
          (P := FinalOut) (by fperm hm_noH) hd_noH
        refine hDoneAug (1#32, ()) m_noH ⟨m_out, heA, ?_⟩
        exact hQ tHat rho (sha3_256 ekOut) matB sHat (seed64.drop 32) m_out
          (keygen_priv_matches_dk sHat tHat rho (seed64.drop 32) matA matB
            hsHatCan htHatCan hrhoL hz32L hexpB) hm_out hd_out

#assert_std3 bssl_mlkem768_generate_key_seed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
