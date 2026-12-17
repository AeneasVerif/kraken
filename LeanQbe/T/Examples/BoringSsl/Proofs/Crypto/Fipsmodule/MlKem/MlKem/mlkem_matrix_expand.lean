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
# Kissat-Style Proof: `mlkem_matrix_expand`

Proves `mlkem_matrix_expand_wp` (`<= std3`, `0` `public section`, `framecalc.check true`) matching
`mlkemMatrixExpandSpec` (FIPS 203 Alg. 7 `SampleNTT` streaming over `SHAKE128` 168-byte blocks for
all `3 × 3` matrix entries `m[r][c]`).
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

/-! ## 1. Pure `sampleNTTScan` ↔ `sampleNTTBlockStep` & SHAKE128 Streaming Lemmas -/

private def sampleScanTriple (b0 b1 b2 : UInt8) (acc : List Nat) : List Nat :=
  if acc.length >= mlkemN then acc
  else
    let d1 := b0.toNat + 256 * (b1.toNat % 16)
    let d2 := b1.toNat / 16 + 16 * b2.toNat
    let acc1 := if d1 < mlkemQ then d1 :: acc else acc
    if acc1.length >= mlkemN then acc1
    else if d2 < mlkemQ then d2 :: acc1 else acc1

private def sampleScanBlk (blk : List UInt8) (acc : List Nat) : List Nat :=
  (List.range 56).foldl (fun a j =>
    sampleScanTriple (blk.getD (3 * j) 0) (blk.getD (3 * j + 1) 0) (blk.getD (3 * j + 2) 0) a) acc

private theorem sampleNTTScan_of_ge (xs : List UInt8) (acc : List Nat) (hge : acc.length ≥ mlkemN) :
    sampleNTTScan xs acc = some (acc.take mlkemN).reverse := by
  cases xs with
  | nil => simp [sampleNTTScan, hge]
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [sampleNTTScan, hge]
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [sampleNTTScan, hge]
      | cons b2 rest => simp [sampleNTTScan, hge]

private theorem sampleScanTriple_len_le (b0 b1 b2 : UInt8) (acc : List Nat)
    (hle : acc.length ≤ mlkemN) : (sampleScanTriple b0 b1 b2 acc).length ≤ mlkemN := by
  unfold sampleScanTriple
  by_cases h0 : acc.length ≥ mlkemN
  · simp only [h0, ↓reduceIte]; exact hle
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ then
        (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc).length ≥ mlkemN
    · simp only [h1, ↓reduceIte]
      split <;> first | exact hle | (simp only [List.length_cons]; omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b1.toNat / 16 + 16 * b2.toNat < mlkemQ
      · simp only [h2, ↓reduceIte, List.length_cons]; omega
      · simp only [h2, ↓reduceIte]; omega

private theorem sampleNTTScan_triple_step (b0 b1 b2 : UInt8) (rest : List UInt8) (acc : List Nat) :
    sampleNTTScan (b0 :: b1 :: b2 :: rest) acc =
      sampleNTTScan rest (sampleScanTriple b0 b1 b2 acc) := by
  unfold sampleScanTriple
  by_cases h0 : acc.length ≥ mlkemN
  · simp only [sampleNTTScan, h0, ↓reduceIte]
    exact (sampleNTTScan_of_ge rest acc h0).symm
  · simp only [sampleNTTScan, h0, ↓reduceIte]
    by_cases h1 : (if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ then
        (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc).length ≥ mlkemN
    · simp only [h1, ↓reduceIte]
      exact (sampleNTTScan_of_ge rest _ h1).symm
    · simp only [h1, ↓reduceIte]

private theorem sampleNTTScan_append_block (blk rest : List UInt8) (acc : List Nat)
    (hblk : blk.length = 168) (hle : acc.length ≤ mlkemN) :
    (sampleScanBlk blk acc).length ≤ mlkemN ∧
    sampleNTTScan (blk ++ rest) acc = sampleNTTScan rest (sampleScanBlk blk acc) := by
  have hgo : ∀ (k : Nat) (bs : List UInt8) (a : List Nat),
      bs.length = 3 * k → a.length ≤ mlkemN →
      let a' := (List.range k).foldl (fun x j =>
        sampleScanTriple (bs.getD (3 * j) 0) (bs.getD (3 * j + 1) 0) (bs.getD (3 * j + 2) 0) x) a
      a'.length ≤ mlkemN ∧ sampleNTTScan (bs ++ rest) a = sampleNTTScan rest a' := by
    intro k; induction k with
    | zero =>
      intro bs a hbs ha
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero hbs
      subst hnil; exact ⟨ha, rfl⟩
    | succ k ih =>
      intro bs a hbs ha
      match bs, hbs with
      | b0 :: b1 :: b2 :: tl, hbs =>
        have htl : tl.length = 3 * k := by simp at hbs; omega
        have hstep := sampleScanTriple_len_le b0 b1 b2 a ha
        have hfold : (List.range (k + 1)).foldl (fun x j =>
            sampleScanTriple ((b0 :: b1 :: b2 :: tl).getD (3 * j) 0)
              ((b0 :: b1 :: b2 :: tl).getD (3 * j + 1) 0)
              ((b0 :: b1 :: b2 :: tl).getD (3 * j + 2) 0) x) a =
            (List.range k).foldl (fun x j =>
              sampleScanTriple (tl.getD (3 * j) 0) (tl.getD (3 * j + 1) 0)
                (tl.getD (3 * j + 2) 0) x) (sampleScanTriple b0 b1 b2 a) := by
          rw [show List.range (k + 1) = 0 :: (List.range k).map (· + 1) from List.range_succ_eq_map,
            List.foldl_cons, List.foldl_map]
          have h0 : (b0 :: b1 :: b2 :: tl).getD 0 0 = b0 ∧
              (b0 :: b1 :: b2 :: tl).getD 1 0 = b1 ∧
              (b0 :: b1 :: b2 :: tl).getD 2 0 = b2 := ⟨rfl, rfl, rfl⟩
          rw [Nat.mul_zero, h0.1, h0.2.1, h0.2.2]
          have hcongr : ∀ (js : List Nat) (s : List Nat),
              js.foldl (fun x j =>
                sampleScanTriple ((b0 :: b1 :: b2 :: tl).getD (3 * (j + 1)) 0)
                  ((b0 :: b1 :: b2 :: tl).getD (3 * (j + 1) + 1) 0)
                  ((b0 :: b1 :: b2 :: tl).getD (3 * (j + 1) + 2) 0) x) s =
              js.foldl (fun x j =>
                sampleScanTriple (tl.getD (3 * j) 0) (tl.getD (3 * j + 1) 0)
                  (tl.getD (3 * j + 2) 0) x) s := by
            intro js; induction js with
            | nil => intro _; rfl
            | cons j jt ihj =>
              intro s
              have hg0 : (b0 :: b1 :: b2 :: tl).getD (3 * (j + 1)) 0 = tl.getD (3 * j) 0 := by
                rw [show 3 * (j + 1) = 3 * j + 3 by omega]; rfl
              have hg1 : (b0 :: b1 :: b2 :: tl).getD (3 * (j + 1) + 1) 0 =
                  tl.getD (3 * j + 1) 0 := by
                rw [show 3 * (j + 1) + 1 = 3 * j + 1 + 3 by omega]; rfl
              have hg2 : (b0 :: b1 :: b2 :: tl).getD (3 * (j + 1) + 2) 0 =
                  tl.getD (3 * j + 2) 0 := by
                rw [show 3 * (j + 1) + 2 = 3 * j + 2 + 3 by omega]; rfl
              rw [List.foldl_cons, List.foldl_cons, hg0, hg1, hg2]; exact ihj _
          exact hcongr (List.range k) _
        obtain ⟨hl', hsc'⟩ := ih tl (sampleScanTriple b0 b1 b2 a) htl hstep
        refine ⟨by rw [hfold]; exact hl', ?_⟩
        rw [hfold, List.cons_append, List.cons_append, List.cons_append,
          sampleNTTScan_triple_step, hsc']
  exact hgo 56 blk acc hblk hle

private theorem list_take_set_append {α : Type _} (xs : List α) (n : Nat) (v : α)
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : n + 1 ≤ xs.length),
      Nat.min_eq_left (by omega : n ≤ xs.length)]
  · intro i h1 h2
    simp only [List.length_take, List.length_set, Nat.min_eq_left
      (by omega : n + 1 ≤ xs.length)] at h1
    rw [List.getElem_take]
    by_cases hi : i = n
    · subst hi
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      simp [Nat.min_eq_left (by omega : i ≤ xs.length)]
    · rw [List.getElem_set_ne (Ne.symm hi),
        List.getElem_append_left (by simp [Nat.min_eq_left (by omega : n ≤ xs.length)]; omega),
        List.getElem_take]

private theorem polyBound_set_lt (f : Poly) (k v : Nat) (hf : polyBound 65536 f)
    (hv : v < 65536) : polyBound 65536 (f.set k v) := by
  refine ⟨by rw [List.length_set, hf.1], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_set, hf.1]; exact hi), Option.getD_some]
  by_cases hik : i = k
  · subst hik; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm hik)]
    have := hf.2 i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hf.1]; exact hi),
      Option.getD_some] at this

private theorem sampleNTTBlockStep_matches_scan (out0 : Poly) (acc : List Nat) (blk : List UInt8)
    (hb0 : polyBound 65536 out0) (hle : acc.length ≤ mlkemN)
    (htk : out0.take acc.length = acc.reverse) :
    polyBound 65536 (sampleNTTBlockStep out0 acc.length blk).1 ∧
      (sampleNTTBlockStep out0 acc.length blk).2 = (sampleScanBlk blk acc).length ∧
      (sampleScanBlk blk acc).length ≤ mlkemN ∧
      (sampleNTTBlockStep out0 acc.length blk).1.take
        (sampleNTTBlockStep out0 acc.length blk).2 = (sampleScanBlk blk acc).reverse := by
  have hgo : ∀ k,
      let step := (List.range k).foldl (fun (p : Poly × Nat) j =>
        if p.2 >= mlkemN then p
        else
          let off := 3 * j
          let b0 := (blk.getD off 0).toNat
          let b1 := (blk.getD (off + 1) 0).toNat
          let b2 := (blk.getD (off + 2) 0).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := b1 / 16 + 16 * b2
          let (p1, n1) := if d1 < mlkemQ then (p.1.set p.2 d1, p.2 + 1) else p
          if d2 < mlkemQ && n1 < mlkemN then (p1.set n1 d2, n1 + 1) else (p1, n1))
        (out0, acc.length)
      let sc := (List.range k).foldl (fun a j =>
        sampleScanTriple (blk.getD (3 * j) 0) (blk.getD (3 * j + 1) 0)
          (blk.getD (3 * j + 2) 0) a) acc
      polyBound 65536 step.1 ∧ step.2 = sc.length ∧ sc.length ≤ mlkemN ∧
        step.1.take step.2 = sc.reverse := by
    intro k; induction k with
    | zero => exact ⟨hb0, rfl, hle, htk⟩
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨hb, hpos, hlen, htake⟩
      generalize hstep : (List.range k).foldl _ (out0, acc.length) = st at hb hpos htake ⊢
      generalize hsc : (List.range k).foldl _ acc = a at hpos hlen htake ⊢
      unfold sampleScanTriple
      rw [hpos]
      by_cases hge : a.length ≥ mlkemN
      · simp only [hge, ↓reduceIte]; exact ⟨hb, hpos, hlen, hpos ▸ htake⟩
      · simp only [hge, ↓reduceIte]
        have halt : a.length < mlkemN := by omega
        let d1 := (blk.getD (3 * k) 0).toNat + 256 * ((blk.getD (3 * k + 1) 0).toNat % 16)
        let d2 := (blk.getD (3 * k + 1) 0).toNat / 16 + 16 * (blk.getD (3 * k + 2) 0).toNat
        let p1 := if d1 < mlkemQ then (st.1.set a.length d1, a.length + 1) else (st.1, a.length)
        let a1 := if d1 < mlkemQ then d1 :: a else a
        have hstep1 :
            polyBound 65536 p1.1 ∧ p1.2 = a1.length ∧ a1.length ≤ mlkemN ∧
              p1.1.take p1.2 = a1.reverse := by
          dsimp only [p1, a1]
          by_cases hd1 : d1 < mlkemQ
          · simp only [hd1, ↓reduceIte, List.length_cons, List.reverse_cons]
            refine ⟨polyBound_set_lt st.1 a.length d1 hb (by have : mlkemQ = 3329 := rfl; omega),
              trivial, by omega, ?_⟩
            rw [list_take_set_append st.1 a.length d1 (by rw [hb.1]; exact halt), ← hpos, htake]
          · simp only [hd1, ↓reduceIte]; exact ⟨hb, trivial, hlen, hpos ▸ htake⟩
        rcases hstep1 with ⟨hb1, hpos1, hlen1, htake1⟩
        have hstEq : (if d1 < mlkemQ then (st.1.set a.length d1, a.length + 1) else st) = p1 := by
          by_cases hd1 : d1 < mlkemQ
          · simp [p1, hd1]
          · simp [p1, hd1]; cases st; dsimp only at hpos; rw [hpos]
        change let st1 := if d1 < mlkemQ then (st.1.set a.length d1, a.length + 1) else st
          let st2 := if d2 < mlkemQ && st1.2 < mlkemN then (st1.1.set st1.2 d2, st1.2 + 1) else st1
          let a2 := if a1.length ≥ mlkemN then a1 else if d2 < mlkemQ then d2 :: a1 else a1
          polyBound 65536 st2.1 ∧ st2.2 = a2.length ∧ a2.length ≤ mlkemN ∧
            st2.1.take st2.2 = a2.reverse
        dsimp only
        rw [hstEq]
        by_cases hge1 : a1.length ≥ mlkemN
        · have hnotlt : ¬ (p1.2 < mlkemN) := by omega
          simp only [hge1, ↓reduceIte, decide_eq_false hnotlt, Bool.and_false, Bool.false_eq_true]
          exact ⟨hb1, hpos1, hlen1, htake1⟩
        · have halt1 : p1.2 < mlkemN := by omega
          simp only [hge1, ↓reduceIte, decide_eq_true halt1, Bool.and_true]
          by_cases hd2 : d2 < mlkemQ
          · simp only [hd2, decide_true, ↓reduceIte, List.length_cons, List.reverse_cons]
            refine ⟨polyBound_set_lt p1.1 p1.2 d2 hb1 (by have : mlkemQ = 3329 := rfl; omega),
              by omega, by omega, ?_⟩
            rw [list_take_set_append p1.1 p1.2 d2 (by rw [hb1.1]; exact halt1), htake1]
          · simp only [hd2, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hb1, hpos1, hlen1, htake1⟩
  unfold sampleNTTBlockStep sampleScanBlk; exact hgo 56

private theorem keccakSqueezeBlocksBv_length (rate : Nat) :
    ∀ (n : Nat) (st : List (BitVec 64)), (keccakSqueezeBlocksBv rate n st).length = n * rate
  | 0, _ => by simp [keccakSqueezeBlocksBv]
  | n + 1, st => by
    simp only [keccakSqueezeBlocksBv, List.length_append, keccakReadBytes_length,
      keccakSqueezeBlocksBv_length rate n, Nat.succ_mul, Nat.add_comm]

private theorem keccakSqueezeBlocksBv_prefix (rate : Nat) :
    ∀ (n1 n2 : Nat) (st : List (BitVec 64)), n1 ≤ n2 →
      (keccakSqueezeBlocksBv rate n2 st).take (n1 * rate) = keccakSqueezeBlocksBv rate n1 st
  | 0, _, _, _ => by simp [keccakSqueezeBlocksBv]
  | n1 + 1, n2 + 1, st, hle => by
    simp only [keccakSqueezeBlocksBv, Nat.succ_mul, Nat.add_comm (n1 * rate) rate]
    rw [List.take_append, keccakReadBytes_length,
      List.take_of_length_le (by rw [keccakReadBytes_length]; omega),
      Nat.add_sub_cancel_left, keccakSqueezeBlocksBv_prefix rate n1 n2 _ (by omega)]

private theorem shake128_stream_prefix (inBs : List UInt8) (t : Nat) (ht : t ≤ 16) :
    keccakSqueezeStream 3 inBs (t * 168) = (shake128 (16 * 168) inBs).take (t * 168) := by
  have h16 : shake128 (16 * 168) inBs = keccakSqueezeStream 3 inBs (16 * 168) :=
    (keccakSqueezeStream_eq_keccakSponge (cfg := 3) (by decide) inBs (16 * 168)).symm
  rw [h16]
  unfold keccakSqueezeStream; dsimp only
  have hr : keccakRateBytes 3 = 168 := rfl
  have hb16 : (16 * 168 + 168 - 1) / 168 = 16 := rfl
  have hbt : (t * 168 + 168 - 1) / 168 = t := by
    cases t with
    | zero => rfl
    | succ k =>
      have : ((k + 1) * 168 + 168 - 1) = 168 * (k + 1) + 167 := by omega
      rw [this, Nat.mul_add_div (by decide : 0 < 168)]
  rw [hr, hb16, hbt, List.take_take, Nat.min_eq_left (by omega : t * 168 ≤ 16 * 168)]
  have hpref := keccakSqueezeBlocksBv_prefix 168 t 16 (keccakFinalizeState 3 inBs) ht
  rw [← hpref, List.take_take, Nat.min_self]

private theorem shake128_stream_len (inBs : List UInt8) :
    (shake128 (16 * 168) inBs).length = 16 * 168 := by
  have h16 : shake128 (16 * 168) inBs = keccakSqueezeStream 3 inBs (16 * 168) :=
    (keccakSqueezeStream_eq_keccakSponge (cfg := 3) (by decide) inBs (16 * 168)).symm
  rw [h16]; unfold keccakSqueezeStream; dsimp only
  rw [List.length_take, keccakSqueezeBlocksBv_length]
  rfl

private theorem expandMatrixABssl_entry {rho : List UInt8} {mat : PolyMat}
    (h : expandMatrixABssl rho = some mat) :
    mat.length = 3 ∧
    (∀ r < 3, (mat.getD r []).length = 3 ∧
      ∀ c < 3, sampleNTT rho (UInt8.ofNat r) (UInt8.ofNat c) =
        some ((mat.getD r []).getD c polyZero)) := by
  unfold expandMatrixABssl at h
  cases h00 : sampleNTT rho 0 0 <;> simp [h00] at h
  cases h01 : sampleNTT rho 0 1 <;> simp [h01] at h
  cases h02 : sampleNTT rho 0 2 <;> simp [h02] at h
  cases h10 : sampleNTT rho 1 0 <;> simp [h10] at h
  cases h11 : sampleNTT rho 1 1 <;> simp [h11] at h
  cases h12 : sampleNTT rho 1 2 <;> simp [h12] at h
  cases h20 : sampleNTT rho 2 0 <;> simp [h20] at h
  cases h21 : sampleNTT rho 2 1 <;> simp [h21] at h
  cases h22 : sampleNTT rho 2 2 <;> simp [h22] at h
  subst h
  refine ⟨rfl, fun r hr => ?_⟩
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl <;> refine ⟨rfl, fun c hc => ?_⟩ <;> (
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc3 with rfl | rfl | rfl <;> simpa using ‹_›)

/-! ## 2. Stack Zero-Init Helpers for `input[34]`, `block[168]`, & `ctx[240]` -/

private theorem ptr0_u8 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem ptr32_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (32 : BitVec 32) = p + 32#64 := by
  have h : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
  rw [h]

private theorem ptr33_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (33 : BitVec 32) = p + 33#64 := by
  have h : BitVec.signExtend 64 (33 : BitVec 32) = 33#64 := by decide
  rw [h]

private theorem scalarMem_mod65536 (p : BitVec 64) (f : Poly) :
    ScalarMem p (f.map (· % 65536)) = ScalarMem p f := by
  dsimp only [ScalarMem, polyToBv16]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro n _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem polyBound_mod65536 (f : Poly) (hf : f.length = mlkemN) :
    polyBound 65536 (f.map (· % 65536)) := by
  refine ⟨by simp [hf], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hf]; exact hi), Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by decide)

private theorem mlkem_matrix_expand_sample_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hBlk : Γ.Has "mlkem_sample_ntt_block" mlkemSampleNttBlockSpec)
    {outPtr r c slotPtr blkPtr ctxPtr : BitVec 64} {inBs : List UInt8} {polyRC : Poly}
    {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hslot : outPtr + r * (1536 : BitVec 64) + c * (512 : BitVec 64) = slotPtr)
    (hro : KeccakRoMem ro) (hd0 : m0.inter ro.mem = ∅)
    (hsamp : sampleNTTScan (shake128 (16 * 168) inBs) [] = some polyRC)
    (hm0 : (region slotPtr bsslMlKemScalarBytes ⋆ region blkPtr 168 ⋆
      BsslKeccakAbsorbCtxMem 3 inBs ctxPtr ⋆ Rest) m0)
    (hk : ∀ m', (ScalarMem slotPtr polyRC ⋆ region blkPtr 168 ⋆
      region ctxPtr bsslKeccakCtxBytes ⋆ Rest) m' → m'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (256 : BitVec 64), ()) } fun cmp =>
          .jnz (.var cmp.1)
            (.let_ { sig := [i32], code := .sext 32 64, args :=
              (.imm (0 : BitVec 32), ()) } fun z0 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var blkPtr, .var z0.1, ()) } fun bp0 =>
                .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_keccak_squeeze"
                  (Arg.var ctxPtr, Arg.var bp0.1, Arg.imm (168 : BitVec 64), ()) fun _ =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var r, .imm (1536 : BitVec 64), ()) } fun rOff =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var outPtr, .var rOff.1, ()) } fun rowP =>
                      .let_ { sig := [i64, i64], code := .mul i64,
                              args := (.var c, .imm (512 : BitVec 64), ()) } fun cOff =>
                        .let_ { sig := [i64, i64], code := .add i64,
                                args := (.var rowP.1, .var cOff.1, ()) } fun slP =>
                          .let_ { sig := [i32], code := .sext 32 64,
                                  args := (.imm (0 : BitVec 32), ()) } fun z1 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var blkPtr, .var z1.1, ()) } fun bp1 =>
                              .call (as := [i64, i64, i64]) (bs := [i64]) "mlkem_sample_ntt_block"
                                (Arg.var slP.1, Arg.var p.1, Arg.var bp1.1, ()) fun d' =>
                                .jump Js.1 (.var d'.1, ()))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) m0 := by
  obtain ⟨out0', hout0'L, hm0_sc'⟩ := region512_to_scalar slotPtr
    (R := region blkPtr 168 ⋆ BsslKeccakAbsorbCtxMem 3 inBs ctxPtr ⋆ Rest) (by fperm hm0)
  let out0 := out0'.map (· % 65536)
  have hout0B : polyBound 65536 out0 := polyBound_mod65536 out0' hout0'L
  have hm0_sc : (ScalarMem slotPtr out0 ⋆
      (region blkPtr 168 ⋆ BsslKeccakAbsorbCtxMem 3 inBs ctxPtr ⋆ Rest)) m0 := by
    rwa [scalarMem_mod65536]
  let stream := shake128 (16 * 168) inBs
  have hstreamL : stream.length = 16 * 168 := shake128_stream_len inBs
  let CtxAt (t : Nat) : Mem 64 → Prop :=
    if t = 0 then BsslKeccakAbsorbCtxMem 3 inBs ctxPtr
    else BsslKeccakSqueezeCtxMem 3 inBs (t * 168) ctxPtr
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  suffices hInv : ∀ (rem t : Nat) (done : Val i64) (acc : List Nat) (cur : Poly) (ml : Mem 64),
      16 - t = rem → t ≤ 16 → done.toNat = acc.length → acc.length ≤ mlkemN →
      polyBound 65536 cur → cur.take acc.length = acc.reverse →
      sampleNTTScan (stream.drop (t * 168)) acc = some polyRC →
      ml.inter ro.mem = ∅ →
      (ScalarMem slotPtr cur ⋆ region blkPtr 168 ⋆ CtxAt t ⋆ Rest) ml →
      J (done, ()) ml by
    dsimp only [vals, Arg.val]
    exact hInv 16 0 0#64 [] out0 m0 rfl (Nat.zero_le _) rfl (Nat.zero_le _)
      hout0B rfl hsamp hd0 (by dsimp only [CtxAt]; simp only [↓reduceIte]; fperm hm0_sc)
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro t done acc cur ml hrem htLe hdoneEq haccLe hcurB hcurTk hsc hdl hml
    refine hJ (done, ()) ml ?_
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : done < 256#64
    · have hdoneLt : done.toNat < 256 := hlt
      have hcmp : BitVec.ult done (256 : BitVec 64) = true := by simp [BitVec.ult, hdoneLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have htLt : t < 16 := by
        apply Classical.byContradiction; intro hge
        have ht16 : t = 16 := by omega
        rw [ht16, ← hstreamL, List.drop_length] at hsc
        simp only [sampleNTTScan, show ¬ (acc.length ≥ mlkemN) by
          have : mlkemN = 256 := rfl; omega, ↓reduceIte] at hsc
        cases hsc
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let blk := (stream.drop (t * 168)).take 168
      have hblkL : blk.length = 168 := by
        dsimp only [blk]; rw [List.length_take, List.length_drop, hstreamL]; omega
      have hdropSplit : stream.drop (t * 168) = blk ++ stream.drop ((t + 1) * 168) := by
        dsimp only [blk]
        have := (List.take_append_drop 168 (stream.drop (t * 168))).symm
        rw [List.drop_drop, show t * 168 + 168 = (t + 1) * 168 by omega] at this
        exact this
      have hsqzStep : ∀ (m1 : Mem 64),
          (Eq (blk.At blkPtr) ⋆ BsslKeccakSqueezeCtxMem 3 inBs ((t + 1) * 168) ctxPtr ⋆
            (ScalarMem slotPtr cur ⋆ Rest)) m1 → m1.inter ro.mem = ∅ →
          wpRoInd ro Γ Ψ Q X
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var r, .imm (1536 : BitVec 64), ()) } fun rOff =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var outPtr, .var rOff.1, ()) } fun rowP =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var c, .imm (512 : BitVec 64), ()) } fun cOff =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var rowP.1, .var cOff.1, ()) } fun slP =>
                    .let_ { sig := [i32], code := .sext 32 64,
                            args := (.imm (0 : BitVec 32), ()) } fun z1 =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var blkPtr, .var z1.1, ()) } fun bp1 =>
                        .call (as := [i64, i64, i64]) (bs := [i64]) "mlkem_sample_ntt_block"
                          (Arg.var slP.1, Arg.var done, Arg.var bp1.1, ()) fun d' =>
                          .jump J (.var d'.1, ())) m1 := by
        intro m1 hm1 hd1
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
          exact hp) ?_)
        let RestBlk : Mem 64 → Prop :=
          BsslKeccakSqueezeCtxMem 3 inBs ((t + 1) * 168) ctxPtr ⋆ Rest
        have hm1_r : (ScalarMem slotPtr cur ⋆ Eq (blk.At blkPtr) ⋆ RestBlk) m1 := by
          dsimp only [RestBlk]; fperm hm1
        have hm1_r0 : (region slotPtr bsslMlKemScalarBytes ⋆ (Eq (blk.At blkPtr) ⋆ RestBlk)) m1 :=
          sep_mono (fun _ h => scalar_to_region512 hcurB.1 h) (by fperm hm1_r)
        have hm1_pre : (ScalarMem slotPtr cur ⋆ Eq (blk.At blkPtr) ⋆
            (fun mf => RestBlk mf ∧ mf.inter ro.mem = ∅)) m1 := by
          have h1 : ((ScalarMem slotPtr cur ⋆ Eq (blk.At blkPtr)) ⋆ RestBlk) m1 := by fperm hm1_r
          have h2 := sep_inter_empty_split h1 hd1
          have h3 := sep_mono (fun _ h => h.1) h2; fperm h3
        refine wpRoInd_call_m hBlk ?_
        dsimp only [mlkemSampleNttBlockSpec, vals, Arg.val]
        rw [hslot, ptr0_u8]
        refine ⟨cur, blk, fun mf => RestBlk mf ∧ mf.inter ro.mem = ∅,
          hcurB, by rw [hdoneEq]; exact haccLe, hblkL, hm1_pre, ?_⟩
        generalize hstepRes : sampleNTTBlockStep cur done.toNat blk = stepRes
        rcases stepRes with ⟨out1, pos1⟩
        dsimp only
        intro m2 hm2
        have hbr := sampleNTTBlockStep_matches_scan cur acc blk hcurB haccLe hcurTk
        rw [← hdoneEq, hstepRes] at hbr
        obtain ⟨hacc1Le, hsc1⟩ := sampleNTTScan_append_block blk (stream.drop ((t + 1) * 168)) acc
          hblkL haccLe
        rw [hdropSplit] at hsc
        rw [hsc1] at hsc
        rcases hbr with ⟨hb1, hpos1, _, htk1⟩
        dsimp only at hb1 hpos1 htk1
        have hblkD : (blk.At blkPtr).inter ro.mem = ∅ := by
          have h1 := sep_inter_empty_split (P := Eq (blk.At blkPtr))
            (Q := ScalarMem slotPtr cur ⋆ RestBlk) (by fperm hm1_r) hd1
          rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
        have hm2_join : (ScalarMem slotPtr out1 ⋆
            (fun mf => (Eq (blk.At blkPtr) ⋆ RestBlk) mf ∧ mf.inter ro.mem = ∅)) m2 := by
          have h1 : ((Eq (blk.At blkPtr) ⋆ (fun mf => RestBlk mf ∧ mf.inter ro.mem = ∅)) ⋆
              ScalarMem slotPtr out1) m2 := by fperm hm2
          have hrep : ∀ mf, (Eq (blk.At blkPtr) ⋆
              (fun mr => RestBlk mr ∧ mr.inter ro.mem = ∅)) mf →
              (Eq (blk.At blkPtr) ⋆ RestBlk) mf ∧ mf.inter ro.mem = ∅ := by
            intro mf hmf
            exact sep_inter_empty_join (sep_mono (fun _ h => ⟨h, by subst h; exact hblkD⟩) hmf)
          have h2 := sep_mono hrep h1; fperm h2
        obtain ⟨hm2_plain, hd2⟩ := mlkem_region_update_inter hm1_r0 hd1
          (fun _ h => scalar_to_region512 hb1.1 h) hm2_join
        have hm2_reg : (ScalarMem slotPtr out1 ⋆
            region blkPtr 168 ⋆ CtxAt (t + 1) ⋆ Rest) m2 := by
          have h1 : (Eq (blk.At blkPtr) ⋆
              (ScalarMem slotPtr out1 ⋆ RestBlk)) m2 := by
            fperm hm2_plain
          have h2 := sep_mono (fun _ (h : Eq (blk.At blkPtr) _) =>
            show region blkPtr 168 _ from ⟨blk, hblkL, h.symm⟩) h1
          dsimp only [RestBlk, CtxAt] at h2 ⊢
          simp only [show ¬ (t + 1 = 0) by omega, ↓reduceIte]
          fperm h2
        dsimp only [wpRoInd, vals, Arg.val]
        have hpNextToNat : (BitVec.ofNat 64 pos1).toNat = (sampleScanBlk blk acc).length := by
          rw [BitVec.toNat_ofNat, hpos1, Nat.mod_eq_of_lt (by have : mlkemN = 256 := rfl; omega)]
        exact ih (16 - (t + 1)) (by omega) (t + 1)
          (BitVec.ofNat 64 pos1)
          (sampleScanBlk blk acc) out1 m2 rfl (by omega)
          hpNextToNat hacc1Le hb1 (by rw [← hpos1]; exact htk1) hsc hd2 hm2_reg
      by_cases ht0 : t = 0
      · subst ht0
        dsimp only [CtxAt] at hml; simp only [↓reduceIte] at hml
        refine wpRoInd_call_m hSqz (Or.inl ⟨3, inBs, ScalarMem slotPtr cur ⋆ Rest,
          by decide, hro, hdl, Or.inl rfl,
          by dsimp only [Arg.val]; rw [ptr0_u8]; fperm hml, fun m1 hm1 hd1 => ?_⟩)
        dsimp only [Arg.val] at hm1; rw [ptr0_u8] at hm1
        have hblkEq : keccakSqueezeStream 3 inBs (168 : BitVec 64).toNat = blk := by
          have h168 : (168 : BitVec 64).toNat = 1 * 168 := rfl
          rw [h168, shake128_stream_prefix inBs 1 (by decide)]
          simp [blk, stream]
        rw [hblkEq] at hm1
        exact hsqzStep m1 (by fperm hm1) hd1
      · dsimp only [CtxAt] at hml; simp only [ht0, ↓reduceIte] at hml
        refine wpRoInd_call_m hSqz (Or.inr ⟨3, inBs, t * 168, ScalarMem slotPtr cur ⋆ Rest,
          by decide, rfl, hro, hdl,
          by dsimp only [Arg.val]; rw [ptr0_u8]; fperm hml, fun m1 hm1 hd1 => ?_⟩)
        dsimp only [Arg.val] at hm1; rw [ptr0_u8] at hm1
        have hblkEq : (keccakSqueezeStream 3 inBs (t * 168 + (168 :
          BitVec 64).toNat)).drop (t * 168) =
            blk := by
          have h168 : (168 : BitVec 64).toNat = 168 := rfl
          rw [h168, show t * 168 + 168 = (t + 1) * 168 by omega,
            shake128_stream_prefix inBs (t + 1) (by omega), List.drop_take]
          simp [blk, stream, show (t + 1) * 168 - t * 168 = 168 by omega]
        rw [hblkEq, show t * 168 + (168 : BitVec 64).toNat = (t + 1) * 168 by
          have : (168 : BitVec 64).toNat = 168 := rfl; omega] at hm1
        exact hsqzStep m1 (by fperm hm1) hd1
    · have hdoneEq256 : done.toNat = 256 := by
        have : mlkemN = 256 := rfl
        have hle : done.toNat ≤ 256 := by omega
        exact bv_eq_of_le_not_lt hle hlt
      have hcmp : BitVec.ult done (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      have haccLen : acc.length = mlkemN := by have : mlkemN = 256 := rfl; omega
      rw [sampleNTTScan_of_ge _ _ (by omega), ← haccLen, List.take_length, Option.some.injEq] at hsc
      have hcurEq : cur = polyRC := by
        rw [← hsc, ← hcurTk, haccLen, ← hcurB.1, List.take_length]
      rw [hcurEq] at hml
      have hmFin : (ScalarMem slotPtr polyRC ⋆ region blkPtr 168 ⋆
          region ctxPtr bsslKeccakCtxBytes ⋆ Rest) ml := by
        by_cases ht0 : t = 0
        · dsimp only [CtxAt] at hml; simp only [ht0, ↓reduceIte] at hml
          dsimp only [BsslKeccakAbsorbCtxMem] at hml
          have hr := keccak_ctx_raw_to_region240 ctxPtr _ _ _ _ _ _ _
            (keccakStreamAbsorbState_length _ _) (by fperm hml)
          fperm hr
        · dsimp only [CtxAt] at hml; simp only [ht0, ↓reduceIte] at hml
          dsimp only [BsslKeccakSqueezeCtxMem] at hml
          have hr := keccak_ctx_raw_to_region240 ctxPtr _ _ _ _ _ _ _
            (keccakIterF1600_length _ _ (keccakFinalizeState_length _ _)) (by fperm hml)
          fperm hr
      exact hk ml hmFin hdl

/-- WP soundness proof for `mlkem_matrix_expand` against `mlkemMatrixExpandSpec`. -/
public theorem mlkem_matrix_expand_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hInit : Γ.Has "bssl_keccak_init" bsslKeccakInitSpec)
    (hAbs : Γ.Has "bssl_keccak_absorb" (bsslKeccakAbsorbSpec ro))
    (hSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hBlk : Γ.Has "mlkem_sample_ntt_block" mlkemSampleNttBlockSpec) :
    ∀ xs m Q X, mlkemMatrixExpandSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_matrix_expand_body xs m Q X := by
  rintro ⟨outPtr, rhoPtr, ⟨⟩⟩ m Q X ⟨rho, mat, R, hrhoL, hexpMat, hro, hd0, hm0, hQ⟩
  obtain ⟨_, hMatEntry⟩ := expandMatrixABssl_entry hexpMat
  unfold Func.wpRoInd mlkem_matrix_expand_body
  dsimp only
  -- Stackalloc 1: u8 input[34] (4 * 8 + 2 bytes)
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun inPtr bsIn _ hbsInL
    hbsInDisj m_in hm_in doneIn hDoneIn => ?_
  obtain ⟨hm_in0, hd_in0⟩ := stackalloc_region_disj hbsInL hd0 hbsInDisj hm_in
  have hsp34 : region inPtr 34 = (region inPtr 32 ⋆ region (inPtr + 32#64) 2) := by
    rw [show (34 : Nat) = 32 + 2 from rfl, region_split (by decide)]
  rw [hsp34] at hm_in0
  refine wpRoInd_zero_slots64 4 (by decide) (by decide)
    (by fperm hm_in0 : (region inPtr (8 * 4) ⋆ (region (inPtr + 32#64) 2 ⋆ Eq m)) m_in)
    hd_in0 fun m_in1 hm_in1 hd_in1 => ?_
  refine wpRoInd_zero_tail2 32 (by fperm hm_in1) hd_in1 fun m_in2 hm_in2 hd_in2 => ?_
  -- Stackalloc 2: u8 block[168] (21 * 8 bytes)
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun blkPtr bsBlk _ hbsBlkL
    hbsBlkDisj m_blk hm_blk doneBlk hDoneBlk => ?_
  obtain ⟨hm_blk0, hd_blk0⟩ := stackalloc_region_disj hbsBlkL hd_in2 hbsBlkDisj hm_blk
  refine wpRoInd_zero_slots64 21 (by decide) (by decide) hm_blk0 hd_blk0
    fun m_blk1 hm_blk1_reg hd_blk1 => ?_
  -- Stackalloc 3: BSSL_KECCAK_CTX ctx (240 B = 30 * 8 bytes)
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun ctxPtr bsCtx _ hbsCtxL
    hbsCtxDisj m_ctx hm_ctx doneCtx hDoneCtx => ?_
  obtain ⟨hm_ctx0, hd_ctx0⟩ := stackalloc_region_disj hbsCtxL hd_blk1 hbsCtxDisj hm_ctx
  refine wpRoInd_zero_slots64 30 (by decide) (by decide) hm_ctx0 hd_ctx0
    fun m0 hm0_c hd0_c => ?_
  have hm0_all : (region inPtr 32 ⋆ region (inPtr + 32#64) 2 ⋆ region blkPtr 168 ⋆
      region ctxPtr bsslKeccakCtxBytes ⋆ region outPtr bsslMlKemMatBytes ⋆
      Eq (rho.At rhoPtr) ⋆ R) m0 := by
    have hc : (region ctxPtr bsslKeccakCtxBytes ⋆ Eq m_blk1) m0 := hm0_c
    rw [sep_iff] at hc; obtain ⟨mc, mb, rfl, hdj1, hrc, rfl⟩ := hc
    rw [sep_iff] at hm_blk1_reg; obtain ⟨mbl, mi, rfl, hdj2, hrbl, rfl⟩ := hm_blk1_reg
    have hmi' : (Eq m ⋆ (region inPtr 32 ⋆ region (inPtr + 32#64) 2)) m_in2 := by fperm hm_in2
    rw [sep_iff] at hmi'; obtain ⟨mm, min, rfl, hdj3, rfl, hmin⟩ := hmi'
    have h1 : ((region outPtr bsslMlKemMatBytes ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆
        (region inPtr 32 ⋆ region (inPtr + 32#64) 2)) (m.union min) :=
      sep_iff.mpr ⟨m, min, rfl, hdj3, hm0, hmin⟩
    have h2 : (region blkPtr 168 ⋆ ((region outPtr bsslMlKemMatBytes ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆
        (region inPtr 32 ⋆ region (inPtr + 32#64) 2))) (mbl.union (m.union min)) :=
      sep_iff.mpr ⟨mbl, m.union min, rfl, hdj2, hrbl, h1⟩
    have h3 : (region ctxPtr bsslKeccakCtxBytes ⋆
        (region blkPtr 168 ⋆ ((region outPtr bsslMlKemMatBytes ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆
          (region inPtr 32 ⋆ region (inPtr + 32#64) 2)))) (mc.union (mbl.union (m.union min))) :=
      sep_iff.mpr ⟨mc, mbl.union (m.union min), rfl, hdj1, hrc, h2⟩
    fperm h3
  -- bssl_memcpy_u8(&input[0], rho, 32)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestCpy : Mem 64 → Prop :=
    region (inPtr + 32#64) 2 ⋆ region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
    region outPtr bsslMlKemMatBytes ⋆ Eq (rho.At rhoPtr) ⋆ R
  have hm0_cpy0 : (region inPtr 32 ⋆ RestCpy) m0 := by dsimp only [RestCpy]; fperm hm0_all
  have hm0_cpy1 : (region inPtr 32 ⋆ (fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅)) m0 :=
    sep_mono (fun _ h => h.1) (sep_inter_empty_split hm0_cpy0 hd0_c)
  refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨rho, fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅,
    by simpa using hrhoL, by dsimp only [vals, Arg.val]; rw [ptr0_u8]; exact hm0_cpy1,
    Or.inl fun mr hmr => ⟨region (inPtr + 32#64) 2 ⋆ region blkPtr 168 ⋆
      region ctxPtr bsslKeccakCtxBytes ⋆ region outPtr bsslMlKemMatBytes ⋆ R,
      by dsimp only [RestCpy] at hmr; fperm hmr.1⟩,
    fun m1 hm1 => ?_⟩))
  dsimp only [vals, Arg.val] at hm1; rw [ptr0_u8] at hm1
  obtain ⟨hm1_plain, hd1⟩ := mlkem_region_update_inter hm0_cpy0 hd0_c
    (fun _ (h : Eq (rho.At inPtr) _) => ⟨_, hrhoL, h.symm⟩) hm1
  dsimp only [RestCpy] at hm1_plain
  rw [region_mat_split outPtr] at hm1_plain
  -- Outer loop r = 0..3
  let rowSlot (r doneR : Nat) : Mem 64 → Prop :=
    if r < doneR then VecMem (outPtr + BitVec.ofNat 64 (1536 * r)) (mat.getD r [])
    else region (outPtr + BitVec.ofNat 64 (1536 * r)) bsslMlKemVecBytes
  let LoopRest : Mem 64 → Prop :=
    Eq (rho.At inPtr) ⋆ region (inPtr + 32#64) 2 ⋆ region blkPtr 168 ⋆
    region ctxPtr bsslKeccakCtxBytes ⋆ Eq (rho.At rhoPtr) ⋆ R
  let InvR : Tup Val [i64] → Mem 64 → Prop := fun (r, ()) mr =>
    r.toNat ≤ 3 ∧ mr.inter ro.mem = ∅ ∧
    (rowSlot 0 r.toNat ⋆ rowSlot 1 r.toNat ⋆ rowSlot 2 r.toNat ⋆ LoopRest) mr
  refine wpRoInd_loop_inv InvR (fun (r, ()) _ => 3 - r.toNat) (fun JR hJR => ?_)
    (fun JR (r, ()) mr hIR ihR => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJR (0#64, ()) m1 ⟨Nat.zero_le _, hd1, ?_⟩
    dsimp only [rowSlot, LoopRest]
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
      show 1536 * 0 = 0 from rfl, show 1536 * 1 = 1536 from rfl, show 1536 * 2 = 3072 from rfl,
      BitVec.add_zero]
    fperm hm1_plain
  · rcases hIR with ⟨hrle, hdr, hmr⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hrl : r < 3#64
    · obtain ⟨hrLt, hr1Eq, hr1Le, _⟩ := bv_step_lt hrl
      have hrLt3 : r.toNat < 3 := hrLt
      have hcr : BitVec.ult r (3 : BitVec 64) = true := by simp [BitVec.ult, hrLt3]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcr] at hf; cases hf)
      let rowPtr := outPtr + BitVec.ofNat 64 (1536 * r.toNat)
      -- Focus row r
      have hfocusR : ∃ OtherRows : Mem 64 → Prop,
          (region rowPtr bsslMlKemVecBytes ⋆ OtherRows ⋆ LoopRest) mr ∧
          (∀ m', (VecMem rowPtr (mat.getD r.toNat []) ⋆ OtherRows ⋆ LoopRest) m' →
            (rowSlot 0 (r.toNat + 1) ⋆ rowSlot 1 (r.toNat + 1) ⋆ rowSlot 2 (r.toNat + 1) ⋆
              LoopRest) m') := by
        have hcases : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 := by omega
        rcases hcases with h | h | h
        · refine ⟨rowSlot 1 0 ⋆ rowSlot 2 0, ?_, fun m' hm' => ?_⟩
          · dsimp only [rowSlot, rowPtr] at hmr ⊢
            simp only [h, show 1536 * 0 = 0 from rfl, Nat.lt_irrefl, ↓reduceIte] at hmr ⊢
            fperm hmr
          · dsimp only [rowSlot, rowPtr] at hm' ⊢
            simp only [h, show 1536 * 0 = 0 from rfl, show 0 < 0 + 1 from by decide,
              show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
              Nat.not_lt_zero, ↓reduceIte] at hm' ⊢
            fperm hm'
        · refine ⟨rowSlot 0 1 ⋆ rowSlot 2 1, ?_, fun m' hm' => ?_⟩
          · dsimp only [rowSlot, rowPtr] at hmr ⊢
            simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hmr ⊢; fperm hmr
          · dsimp only [rowSlot, rowPtr] at hm' ⊢
            simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
              show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
              show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
        · refine ⟨rowSlot 0 2 ⋆ rowSlot 1 2, ?_, fun m' hm' => ?_⟩
          · dsimp only [rowSlot, rowPtr] at hmr ⊢
            simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hmr ⊢; fperm hmr
          · dsimp only [rowSlot, rowPtr] at hm' ⊢
            simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
              show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
              show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
      obtain ⟨OtherRows, hmrF, hUnfocusR⟩ := hfocusR
      rw [region_vec_split rowPtr] at hmrF
      -- Inner loop c = 0..3
      let colSlot (c doneC : Nat) : Mem 64 → Prop :=
        if c < doneC then
          ScalarMem (rowPtr + BitVec.ofNat 64 (512 * c)) ((mat.getD r.toNat []).getD c polyZero)
        else region (rowPtr + BitVec.ofNat 64 (512 * c)) bsslMlKemScalarBytes
      let InvC : Tup Val [i64] → Mem 64 → Prop := fun (c, ()) mc =>
        c.toNat ≤ 3 ∧ mc.inter ro.mem = ∅ ∧
        (colSlot 0 c.toNat ⋆ colSlot 1 c.toNat ⋆ colSlot 2 c.toNat ⋆ OtherRows ⋆ LoopRest) mc
      refine wpRoInd_loop_inv InvC (fun (c, ()) _ => 3 - c.toNat) (fun JC hJC => ?_)
        (fun JC (c, ()) mc hIC ihC => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        refine hJC (0#64, ()) mr ⟨Nat.zero_le _, hdr, ?_⟩
        dsimp only [colSlot]
        simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.not_lt_zero, ↓reduceIte,
          show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
          BitVec.add_zero]
        fperm hmrF
      · rcases hIC with ⟨hcle, hdc, hmc⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hcl : c < 3#64
        · obtain ⟨hcLt, hc1Eq, hc1Le, _⟩ := bv_step_lt hcl
          have hcLt3 : c.toNat < 3 := hcLt
          have hcc : BitVec.ult c (3 : BitVec 64) = true := by simp [BitVec.ult, hcLt3]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcc] at hf; cases hf)
          let slotPtr := rowPtr + BitVec.ofNat 64 (512 * c.toNat)
          let polyRC := (mat.getD r.toNat []).getD c.toNat polyZero
          have hfocusC : ∃ OtherCols : Mem 64 → Prop,
              (region slotPtr bsslMlKemScalarBytes ⋆ OtherCols ⋆ OtherRows ⋆ LoopRest) mc ∧
              (∀ m', (ScalarMem slotPtr polyRC ⋆ OtherCols ⋆ OtherRows ⋆ LoopRest) m' →
                (colSlot 0 (c.toNat + 1) ⋆ colSlot 1 (c.toNat + 1) ⋆ colSlot 2 (c.toNat + 1) ⋆
                  OtherRows ⋆ LoopRest) m') := by
            have hcases : c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 := by omega
            rcases hcases with h | h | h
            · refine ⟨colSlot 1 0 ⋆ colSlot 2 0, ?_, fun m' hm' => ?_⟩
              · dsimp only [colSlot, slotPtr] at hmc ⊢
                simp only [h, show 512 * 0 = 0 from rfl, Nat.lt_irrefl, ↓reduceIte] at hmc ⊢
                fperm hmc
              · dsimp only [colSlot, slotPtr, polyRC] at hm' ⊢
                simp only [h, show 512 * 0 = 0 from rfl, show 0 < 0 + 1 from by decide,
                  show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
                  Nat.not_lt_zero, ↓reduceIte] at hm' ⊢; fperm hm'
            · refine ⟨colSlot 0 1 ⋆ colSlot 2 1, ?_, fun m' hm' => ?_⟩
              · dsimp only [colSlot, slotPtr] at hmc ⊢
                simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hmc ⊢; fperm hmc
              · dsimp only [colSlot, slotPtr, polyRC] at hm' ⊢
                simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
                  show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
                  show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
            · refine ⟨colSlot 0 2 ⋆ colSlot 1 2, ?_, fun m' hm' => ?_⟩
              · dsimp only [colSlot, slotPtr] at hmc ⊢
                simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hmc ⊢; fperm hmc
              · dsimp only [colSlot, slotPtr, polyRC] at hm' ⊢
                simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
                  show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
                  show 2 < 2 + 1 from by decide, ↓reduceIte] at hm' ⊢; fperm hm'
          obtain ⟨OtherCols, hmcF, hUnfocusC⟩ := hfocusC
          -- Store input[32] = r, input[33] = c
          have hsp2 : region (inPtr + 32#64) 2 =
              (region (inPtr + 32#64) 1 ⋆ region (inPtr + 33#64) 1) := by
            rw [show (2 : Nat) = 1 + 1 from rfl, region_split (by decide),
              BitVec.add_assoc, show (32#64 : BitVec 64) + 1#64 = 33#64 from rfl]
          dsimp only [LoopRest] at hmcF
          rw [hsp2] at hmcF
          obtain ⟨b32, hmc_b32⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
            region_to_cell_bits (a := inPtr + 32#64) (b := 1) h) (by fperm hmcF))
          obtain ⟨b33, hmc_b33⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
            region_to_cell_bits (a := inPtr + 33#64) (b := 1) h) (by fperm hmc_b32))
          obtain ⟨hst32, hmc1⟩ := store_cell (t := i8) (a := inPtr + 32#64) (BitVec.setWidth 8 r)
            (by decide) (by fperm hmc_b33 : (cell (t := i8) (inPtr + 32#64) b32 ⋆
              (cell (t := i8) (inPtr + 33#64) b33 ⋆ Eq (rho.At inPtr) ⋆ region blkPtr 168 ⋆
                region ctxPtr bsslKeccakCtxBytes ⋆ region slotPtr bsslMlKemScalarBytes ⋆
                OtherCols ⋆ OtherRows ⋆ Eq (rho.At rhoPtr) ⋆ R)) mc)
          obtain ⟨hst33, hmc2⟩ := store_cell (t := i8) (a := inPtr + 33#64) (BitVec.setWidth 8 c)
            (by decide) (by fperm hmc1 : (cell (t := i8) (inPtr + 33#64) b33 ⋆
              (cell (t := i8) (inPtr + 32#64) (BitVec.setWidth 8 r) ⋆ Eq (rho.At inPtr) ⋆
                region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
                region slotPtr bsslMlKemScalarBytes ⋆ OtherCols ⋆ OtherRows ⋆
                Eq (rho.At rhoPtr) ⋆ R)) _)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [ptr32_u8]; exact hst32) ?_
          dsimp only [Arg.val]; rw [ptr32_u8]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [ptr33_u8]; exact hst33) ?_
          dsimp only [Arg.val]; rw [ptr33_u8]
          have hdc2 : (storeMem (storeMem mc i8 (inPtr + 32#64) (BitVec.setWidth 8 r))
              i8 (inPtr + 33#64) (BitVec.setWidth 8 c)).inter ro.mem = ∅ :=
            storeMem_inter_eq_empty_of_disjoint
              (storeMem_inter_eq_empty_of_disjoint hdc hst32) hst33
          -- Combine inBs = rho ++ [UInt8.ofNat r.toNat, UInt8.ofNat c.toNat]
          let rb := UInt8.ofNat r.toNat
          let cb := UInt8.ofNat c.toNat
          let inBs := rho ++ [rb, cb]
          have hrbBv : BitVec.setWidth 8 r = rb.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, show rb.toBitVec = BitVec.ofNat 8 r.toNat from rfl,
              BitVec.toNat_ofNat]
          have hcbBv : BitVec.setWidth 8 c = cb.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, show cb.toBitVec = BitVec.ofNat 8 c.toNat from rfl,
              BitVec.toNat_ofNat]
          rw [hrbBv, hcbBv] at hdc2 ⊢
          rw [hrbBv, hcbBv, ← byte_At_eq_cell_i8 (inPtr + 32#64) rb,
            ← byte_At_eq_cell_i8 (inPtr + 33#64) cb] at hmc2
          let mc2 := storeMem (storeMem mc i8 (inPtr + 32#64) rb.toBitVec) i8
            (inPtr + 33#64) cb.toBitVec
          have h2At : Eq ([rb, cb].At (inPtr + 32#64)) =
              (Eq ([rb].At (inPtr + 32#64)) ⋆ Eq ([cb].At (inPtr + 33#64))) := by
            simpa [BitVec.add_assoc, show (32#64 : BitVec 64) + 1#64 = 33#64 from rfl] using
              Mem.At_append_sep [rb] [cb] (inPtr + 32#64) (by simp)
          have hinAt : Eq (inBs.At inPtr) =
              (Eq (rho.At inPtr) ⋆ Eq ([rb, cb].At (inPtr + 32#64))) := by
            have := Mem.At_append_sep rho [rb, cb] inPtr (by simp [hrhoL])
            rwa [hrhoL] at this
          let CommonRest : Mem 64 → Prop :=
            Eq (inBs.At inPtr) ⋆ OtherCols ⋆ OtherRows ⋆ Eq (rho.At rhoPtr) ⋆ R
          have hmc2_in : (region ctxPtr bsslKeccakCtxBytes ⋆ region slotPtr bsslMlKemScalarBytes ⋆
              region blkPtr 168 ⋆ CommonRest) mc2 := by
            have h1 : ((Eq (rho.At inPtr) ⋆ (Eq ([rb].At (inPtr + 32#64)) ⋆
                Eq ([cb].At (inPtr + 33#64)))) ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
                region slotPtr bsslMlKemScalarBytes ⋆ region blkPtr 168 ⋆
                OtherCols ⋆ OtherRows ⋆ Eq (rho.At rhoPtr) ⋆ R) mc2 := by fperm hmc2
            rw [← h2At, ← hinAt] at h1
            dsimp only [CommonRest]; fperm h1
          -- bssl_keccak_init(&ctx, BSSL_KECCAK_SHAKE128)
          let InitFrame : Mem 64 → Prop :=
            region slotPtr bsslMlKemScalarBytes ⋆ region blkPtr 168 ⋆ CommonRest
          have hmc2_init0 : (region ctxPtr bsslKeccakCtxBytes ⋆ InitFrame) mc2 := by
            dsimp only [InitFrame]; fperm hmc2_in
          have hmc2_init1 : (region ctxPtr bsslKeccakCtxBytes ⋆
              (fun mf => InitFrame mf ∧ mf.inter ro.mem = ∅)) mc2 :=
            sep_mono (fun _ h => h.1) (sep_inter_empty_split hmc2_init0 hdc2)
          refine wpRoInd_call_m hInit ?_
          dsimp only [bsslKeccakInitSpec, vals, Arg.val]
          have hcfg3 : ¬ ¬ keccakConfigValid (3 : BitVec 32).toNat = true := by decide
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg3)]
          refine ⟨fun mf => InitFrame mf ∧ mf.inter ro.mem = ∅, hmc2_init1, fun m3 hm3 => ?_⟩
          obtain ⟨hm3_plain, hd3⟩ := mlkem_region_update_inter hmc2_init0 hdc2
            (fun mx h => by
              have h1 : (BsslKeccakAbsorbCtxMem (3 : BitVec 32).toNat [] ctxPtr ⋆ emp) mx := by
                rw [sep_emp]; exact h
              have hr := keccak_ctx_raw_to_region240 ctxPtr _ _ _ _ _ _ _
                (keccakStreamAbsorbState_length _ _) h1
              rwa [sep_emp] at hr) hm3
          -- bssl_keccak_absorb(&ctx, &input[0], 34)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hAbs ⟨3, [], inBs, InitFrame, by decide, hro, hd3,
            by simp [inBs, hrhoL], hm3_plain,
            Or.inr (Or.inl fun mr hmr => ⟨region slotPtr bsslMlKemScalarBytes ⋆ region blkPtr 168 ⋆
              OtherCols ⋆ OtherRows ⋆ Eq (rho.At rhoPtr) ⋆ R,
              by dsimp only [InitFrame, CommonRest] at hmr; rw [ptr0_u8]; fperm hmr⟩),
            fun m4 hm4 hd4 => ?_⟩
          rw [List.nil_append] at hm4
          -- While loop: mlkem_matrix_expand_sample_loop
          have hsampRC : sampleNTTScan (shake128 (16 * 168) inBs) [] = some polyRC :=
            (hMatEntry r.toNat hrLt3).2 c.toNat hcLt3
          have hslotAddr : outPtr + r * (1536 : BitVec 64) + c * (512 : BitVec 64) = slotPtr := by
            dsimp only [slotPtr, rowPtr]
            have hr1536 : r * (1536 : BitVec 64) = BitVec.ofNat 64 (1536 * r.toNat) := by
              have h15 : (1536 : BitVec 64).toNat = 1536 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h15, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : r.toNat * 1536 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 1536 * r.toNat < 2 ^ 64), Nat.mul_comm]
            have hc512 : c * (512 : BitVec 64) = BitVec.ofNat 64 (512 * c.toNat) := by
              have h5 : (512 : BitVec 64).toNat = 512 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : c.toNat * 512 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 512 * c.toNat < 2 ^ 64), Nat.mul_comm]
            rw [hr1536, hc512]
          -- Note: &out->v[r][c] is computed inside the while loop body!
          -- Wait: verify whether &out->v[r][c] is hoisted before the while loop or inside it!
          -- We will refine directly on the loop here:
          refine mlkem_matrix_expand_sample_loop hSqz hBlk hslotAddr hro hd4 hsampRC
            (by dsimp only [InitFrame] at hm4; fperm hm4) fun m5 hm5 hd5 => ?_
          -- Unfocus inBs -> Eq (rho.At inPtr) ⋆ region (inPtr + 32#64) 2
          have hm5_un : (ScalarMem slotPtr polyRC ⋆ OtherCols ⋆ OtherRows ⋆ LoopRest) m5 := by
            dsimp only [CommonRest] at hm5
            rw [hinAt] at hm5
            have h1 : (Eq ([rb, cb].At (inPtr + 32#64)) ⋆
                (Eq (rho.At inPtr) ⋆ region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
                  ScalarMem slotPtr polyRC ⋆ OtherCols ⋆ OtherRows ⋆ Eq (rho.At rhoPtr) ⋆ R)) m5 :=
                    by
              fperm hm5
            have h2 := sep_mono (fun _ (h : Eq ([rb, cb].At (inPtr + 32#64)) _) =>
              show region (inPtr + 32#64) 2 _ from ⟨[rb, cb], rfl, h.symm⟩) h1
            dsimp only [LoopRest]; fperm h2
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hc1_eq : c + BitVec.signExtend 64 (1 : BitVec 32) = c + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hc1_eq]
          exact ihC (c + 1#64, ()) m5 (by dsimp only; rw [hc1Eq]; omega)
            ⟨hc1Le, hd5, by rw [hc1Eq]; exact hUnfocusC m5 hm5_un⟩
        · have hcEq : c.toNat = 3 := bv_eq_of_le_not_lt hcle hcl
          have hcc : BitVec.ult c (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcc] at ht; cases ht)
            (fun _ => ?_)
          have hmVec : (VecMem rowPtr (mat.getD r.toNat []) ⋆ OtherRows ⋆ LoopRest) mc := by
            rw [hcEq] at hmc
            dsimp only [colSlot, VecMem] at hmc ⊢
            simp only [show 512 * 0 = 0 from rfl, show 512 * 1 = 512 from rfl,
              show 512 * 2 = 1024 from rfl, BitVec.add_zero, show 0 < 3 from by decide,
              show 1 < 3 from by decide, show 2 < 3 from by decide, ↓reduceIte] at hmc
            fperm hmc
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hr1_eq : r + BitVec.signExtend 64 (1 : BitVec 32) = r + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hr1_eq]
          exact ihR (r + 1#64, ()) mc (by dsimp only; rw [hr1Eq]; omega)
            ⟨hr1Le, hdc, by rw [hr1Eq]; exact hUnfocusR mc hmVec⟩
    · have hrEq : r.toNat = 3 := bv_eq_of_le_not_lt hrle hrl
      have hcr : BitVec.ult r (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcr] at ht; cases ht)
        (fun _ => ?_)
      rw [hrEq] at hmr
      dsimp only [rowSlot, LoopRest] at hmr
      simp only [show 1536 * 0 = 0 from rfl, show 1536 * 1 = 1536 from rfl,
        show 1536 * 2 = 3072 from rfl, BitVec.add_zero, show 0 < 3 from by decide,
        show 1 < 3 from by decide, show 2 < 3 from by decide, ↓reduceIte] at hmr
      -- Reclaim input[34], block[168], ctx[240] and exit stackalloc scopes
      have hmInReg : (region inPtr 34 ⋆ region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
          (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R)) mr := by
        have h1 : (Eq (rho.At inPtr) ⋆ (region (inPtr + 32#64) 2 ⋆ region blkPtr 168 ⋆
            region ctxPtr bsslKeccakCtxBytes ⋆
            (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R))) mr := by
          dsimp only [MatMem]; fperm hmr
        have h2 := sep_mono (fun _ (h : Eq (rho.At inPtr) _) =>
          show region inPtr 32 _ from ⟨rho, hrhoL, h.symm⟩) h1
        have h3 : ((region inPtr 32 ⋆ region (inPtr + 32#64) 2) ⋆
            region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes ⋆
            (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R)) mr := by fperm h2
        rw [← hsp34] at h3; fperm h3
      have hmFin : ((MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆
          region inPtr 34 ⋆ region blkPtr 168 ⋆ region ctxPtr bsslKeccakCtxBytes) mr := by
        fperm hmInReg
      have hspC := sep_inter_empty_split
        (P := (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆ region inPtr 34 ⋆ region blkPtr 168)
        (Q := region ctxPtr bsslKeccakCtxBytes) (by fperm hmFin) hdr
      rw [sep_iff] at hspC
      obtain ⟨m_noCtx, m_c, rfl, hdjC, ⟨hm_noCtx, hd_noCtx⟩, ⟨hregC, _⟩⟩ := hspC
      dsimp only [wpRoInd, vals, Arg.val]
      refine hDoneCtx () (m_noCtx.union m_c) ⟨m_noCtx,
        sep_iff.mpr ⟨m_noCtx, m_c, rfl, hdjC, rfl, hregC⟩, ?_⟩
      have hspB := sep_inter_empty_split
        (P := (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R) ⋆ region inPtr 34)
        (Q := region blkPtr 168) (by fperm hm_noCtx) hd_noCtx
      rw [sep_iff] at hspB
      obtain ⟨m_noBlk, m_b, rfl, hdjB, ⟨hm_noBlk, hd_noBlk⟩, ⟨hregB, _⟩⟩ := hspB
      refine hDoneBlk () (m_noBlk.union m_b) ⟨m_noBlk,
        sep_iff.mpr ⟨m_noBlk, m_b, rfl, hdjB, rfl, hregB⟩, ?_⟩
      have hspI := sep_inter_empty_split
        (P := MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R)
        (Q := region inPtr 34) (by fperm hm_noBlk) hd_noBlk
      rw [sep_iff] at hspI
      obtain ⟨m_out, m_i, rfl, hdjI, ⟨hm_out, hd_out⟩, ⟨hregI, _⟩⟩ := hspI
      refine hDoneIn () (m_out.union m_i) ⟨m_out,
        sep_iff.mpr ⟨m_out, m_i, rfl, hdjI, rfl, hregI⟩, ?_⟩
      exact hQ m_out hm_out hd_out

#assert_std3 mlkem_matrix_expand_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
