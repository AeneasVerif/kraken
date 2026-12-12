/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared `u64`↔`u32` Partition-Stack & Acyclic Schedule Helpers (`Proofs.Sweep.PartHelpers`)

Pure `FullMem`-free helpers shared by:
- `kissat_sweep_schedule_{inner,outer}`, `kissat_sweep_next_scheduled`,
  `kissat_sweep_collect_candidates`, `kissat_sweep_variables` (`SweepSchedList`).
- `kissat_sweep_refine_partition_stack`, `kissat_sweep_backbone_units`,
  `kissat_sweep_equivalence_classes` (`u64`↔`u32` `sim_sig` recast & `SweepPartStackOk`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Sweep

/-! ## 1. `u64`↔`u32` Packing & `array (t := i64) ↔ array (t := i32)` Bridge -/

@[expose] public noncomputable def swpPackU32x2 (lo hi : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)

@[expose] public noncomputable def swpUnpackU64List : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.setWidth 32 :: (w >>> 32).setWidth 32 :: swpUnpackU64List ws

@[expose] public noncomputable def swpPackU32List : List (BitVec 32) → List (BitVec 64)
  | a :: b :: rest => swpPackU32x2 a b :: swpPackU32List rest
  | _ => []

private theorem swpPackU32x2_toNat (lo hi : BitVec 32) :
    (swpPackU32x2 lo hi).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  unfold swpPackU32x2
  have hlo := lo.isLt; have hhi := hi.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem swpPackU32x2_lo (lo hi : BitVec 32) :
    (swpPackU32x2 lo hi).setWidth 32 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, swpPackU32x2_toNat, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lo.isLt]

private theorem swpPackU32x2_hi (lo hi : BitVec 32) :
    ((swpPackU32x2 lo hi) >>> 32).setWidth 32 = hi := by
  apply BitVec.eq_of_toNat_eq
  have hlo := lo.isLt; have hhi := hi.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, swpPackU32x2_toNat,
    Nat.shiftRight_eq_div_pow]
  have hdiv : (lo.toNat + 2 ^ 32 * hi.toNat) / 2 ^ 32 = hi.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt hhi]

private theorem swpPackU32x2_unpack (w : BitVec 64) :
    swpPackU32x2 (w.setWidth 32) ((w >>> 32).setWidth 32) = w := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  rw [swpPackU32x2_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : w.toNat / 2 ^ 32 < 2 ^ 32)]
  omega

public theorem swpUnpackU64List_length : ∀ (xs : List (BitVec 64)),
    (swpUnpackU64List xs).length = 2 * xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [swpUnpackU64List, List.length_cons, swpUnpackU64List_length xs]; omega

public theorem swpPackU32List_length : ∀ (xs : List (BitVec 32)),
    (swpPackU32List xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [swpPackU32List]
  | _ :: _ :: rest => by
    simp only [swpPackU32List, List.length_cons, swpPackU32List_length rest]; omega

public theorem swpPackU32List_unpack : ∀ (xs : List (BitVec 64)),
    swpPackU32List (swpUnpackU64List xs) = xs
  | [] => rfl
  | w :: ws => by
    simp only [swpUnpackU64List, swpPackU32List, swpPackU32x2_unpack, swpPackU32List_unpack ws]

private theorem swpUnpackU64List_pack : ∀ (xs : List (BitVec 32)),
    xs.length % 2 = 0 → swpUnpackU64List (swpPackU32List xs) = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    simp only [swpPackU32List, swpUnpackU64List, swpPackU32x2_lo, swpPackU32x2_hi]
    rw [swpUnpackU64List_pack rest (by simp at h; omega)]

public theorem swpUnpackU64List_getElem? : ∀ (xs : List (BitVec 64)) (i : Nat),
    (swpUnpackU64List xs)[i]?.getD 0#32 = sweepSimU32At xs i
  | [], i => by
    unfold swpUnpackU64List sweepSimU32At
    simp only [List.getElem?_nil, Option.getD_none]
    split <;> decide
  | w :: ws, 0 => by
    unfold swpUnpackU64List sweepSimU32At; simp
  | w :: ws, 1 => by
    unfold swpUnpackU64List sweepSimU32At; simp
  | w :: ws, i + 2 => by
    simp only [swpUnpackU64List, List.getElem?_cons_succ]
    rw [swpUnpackU64List_getElem? ws i]
    unfold sweepSimU32At
    have hd : (i + 2) / 2 = i / 2 + 1 := by omega
    have hm : (i + 2) % 2 = i % 2 := by omega
    rw [hd, hm, List.getElem?_cons_succ]

private theorem swpPackU32List_simU32At {xs : List (BitVec 32)} (hev : xs.length % 2 = 0)
    (i : Nat) : sweepSimU32At (swpPackU32List xs) i = xs[i]?.getD 0#32 := by
  rw [← swpUnpackU64List_getElem?, swpUnpackU64List_pack xs hev]

private theorem swp_int_toBytes_mod_eq {b : Nat} {x y : Int}
    (h : x % (2 : Int) ^ (8 * b) = y % (2 : Int) ^ (8 * b)) :
    Int.toBytes b x = Int.toBytes b y := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := y)]; congr 1

private theorem swp_int_toBytes_bv_toInt_eq {n b : Nat} (hn : n = 8 * b) (v : BitVec n) :
    Int.toBytes b v.toInt = Int.toBytes b (v.toNat : Int) := by
  apply swp_int_toBytes_mod_eq
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (v.toNat : Int) < (2 : Int) ^ (8 * b) := by
    rw [← hn]; exact_mod_cast v.isLt
  cases v.msb
  · rfl
  · simp only [↓reduceIte, hn]
    rw [show ((2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) by push_cast; rfl,
      Int.sub_emod_right]

private theorem swp_ofBytes_4 (x : BitVec 32) :
    let bs : List UInt8 :=
      [ UInt8.ofNat (x.setWidth 8).toNat
      , UInt8.ofNat ((x >>> 8).setWidth 8).toNat
      , UInt8.ofNat ((x >>> 16).setWidth 8).toNat
      , UInt8.ofNat ((x >>> 24).setWidth 8).toNat ]
    Int.ofBytes bs = (x.toNat : Int) ∧ Int.toBytes 4 (x.toNat : Int) = bs := by
  intro bs
  have hnil : Int.ofBytes [] = 0 := by decide
  have hu : ∀ b : BitVec 8, (UInt8.ofNat b.toNat).toNat = b.toNat := fun b =>
    Nat.mod_eq_of_lt b.isLt
  have hof : Int.ofBytes bs = (x.toNat : Int) := by
    simp only [bs, Int.ofBytes_cons, hnil, hu]
    have hnat : (x.setWidth 8).toNat + 256 * ((x >>> 8).setWidth 8).toNat +
        65536 * ((x >>> 16).setWidth 8).toNat +
        16777216 * ((x >>> 24).setWidth 8).toNat = x.toNat := by grind
    omega
  refine ⟨hof, ?_⟩
  rw [← hof]; exact Int.toBytes_ofBytes_all bs

private theorem swp_toBytes_bv32 (x : BitVec 32) :
    Int.toBytes (i32 : Ty).bytes ((toBits i32 x).setWidth (8 * (i32 : Ty).bytes)).toInt =
      Int.toBytes 4 (x.toNat : Int) := by
  change Int.toBytes 4 (BitVec.setWidth 32 x).toInt = Int.toBytes 4 (x.toNat : Int)
  rw [BitVec.setWidth_eq]; exact swp_int_toBytes_bv_toInt_eq (n := 32) (b := 4) rfl x

private theorem swp_bytesOf_packU32x2 (lo hi : BitVec 32) :
    Int.toBytes 8 ((toBits i64 (swpPackU32x2 lo hi)).setWidth 64).toInt =
      bytesOf (t := i32) [lo, hi] := by
  change Int.toBytes 8 (BitVec.setWidth 64 (swpPackU32x2 lo hi)).toInt =
    bytesOf (t := i32) [lo, hi]
  rw [BitVec.setWidth_eq, swp_int_toBytes_bv_toInt_eq (n := 64) (b := 8) rfl, swpPackU32x2_toNat]
  obtain ⟨hlo_of, hlo_tb⟩ := swp_ofBytes_4 lo
  obtain ⟨hhi_of, hhi_tb⟩ := swp_ofBytes_4 hi
  let bl : List UInt8 :=
    [ UInt8.ofNat (lo.setWidth 8).toNat
    , UInt8.ofNat ((lo >>> 8).setWidth 8).toNat
    , UInt8.ofNat ((lo >>> 16).setWidth 8).toNat
    , UInt8.ofNat ((lo >>> 24).setWidth 8).toNat ]
  let bh : List UInt8 :=
    [ UInt8.ofNat (hi.setWidth 8).toNat
    , UInt8.ofNat ((hi >>> 8).setWidth 8).toNat
    , UInt8.ofNat ((hi >>> 16).setWidth 8).toNat
    , UInt8.ofNat ((hi >>> 24).setWidth 8).toNat ]
  have hnil : Int.ofBytes [] = 0 := by decide
  have hu : ∀ b : BitVec 8, (UInt8.ofNat b.toNat).toNat = b.toNat := fun b =>
    Nat.mod_eq_of_lt b.isLt
  have hcat_of : Int.ofBytes (bl ++ bh) = ((lo.toNat + 2 ^ 32 * hi.toNat : Nat) : Int) := by
    have hlo_n : (lo.setWidth 8).toNat + 256 * ((lo >>> 8).setWidth 8).toNat +
        65536 * ((lo >>> 16).setWidth 8).toNat +
        16777216 * ((lo >>> 24).setWidth 8).toNat = lo.toNat := by grind
    have hhi_n : (hi.setWidth 8).toNat + 256 * ((hi >>> 8).setWidth 8).toNat +
        65536 * ((hi >>> 16).setWidth 8).toNat +
        16777216 * ((hi >>> 24).setWidth 8).toNat = hi.toNat := by grind
    simp only [bl, bh, List.cons_append, List.nil_append, Int.ofBytes_cons, hnil, hu]
    omega
  have hrhs : bytesOf (t := i32) [lo, hi] = bl ++ bh := by
    unfold bytesOf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, swp_toBytes_bv32,
      hlo_tb, hhi_tb]
    rfl
  rw [hrhs, ← hcat_of]
  exact Int.toBytes_ofBytes_all (bl ++ bh)

private theorem swp_bytesOf_packU32List : ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 →
    bytesOf (t := i64) (swpPackU32List xs) = bytesOf (t := i32) xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest := swp_bytesOf_packU32List rest (by simp at h; omega)
    have hw := swp_bytesOf_packU32x2 a b
    change Int.toBytes 8 ((toBits i64 (swpPackU32x2 a b)).setWidth 64).toInt ++
        bytesOf (t := i64) (swpPackU32List rest) =
      bytesOf (t := i32) [a, b] ++ bytesOf (t := i32) rest
    rw [hw, hrest]

public theorem swp_array_i64_pack_eq_i32 (a : BitVec 64) (xs : List (BitVec 32))
    (h2 : xs.length % 2 = 0) (hb : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i64) a (swpPackU32List xs) = array (t := i32) a xs := by
  have hlen64 : (i64 : Ty).bytes * (swpPackU32List xs).length ≤ 2 ^ 64 := by
    rw [swpPackU32List_length, show (i64 : Ty).bytes = 8 from rfl]; omega
  have hlen32 : (i32 : Ty).bytes * xs.length ≤ 2 ^ 64 := by
    rw [show (i32 : Ty).bytes = 4 from rfl]; omega
  have hbytes := swp_bytesOf_packU32List xs h2
  funext m; apply propext; constructor
  · intro hm
    have heq := array_eq_bytesOf (t := i64) a (swpPackU32List xs) hlen64 hm
    rw [heq, hbytes]; exact array_bytes (t := i32) a xs hlen32
  · intro hm
    have heq := array_eq_bytesOf (t := i32) a xs hlen32 hm
    rw [heq, ← hbytes]; exact array_bytes (t := i64) a (swpPackU32List xs) hlen64

public theorem swp_array_i64_eq_i32_unpack (a : BitVec 64) (sig : List (BitVec 64))
    (hb : 8 * sig.length ≤ 2 ^ 64) :
    array (t := i64) a sig = array (t := i32) a (swpUnpackU64List sig) := by
  have h2 : (swpUnpackU64List sig).length % 2 = 0 := by rw [swpUnpackU64List_length]; omega
  have h4 : 4 * (swpUnpackU64List sig).length ≤ 2 ^ 64 := by rw [swpUnpackU64List_length]; omega
  have h := swp_array_i64_pack_eq_i32 a (swpUnpackU64List sig) h2 h4
  rwa [swpPackU32List_unpack] at h

/-! ## 2. `SweepPartStackOk` U32 View & Pigeonhole Bound -/

/-- `u32`-array view of `SweepPartStackOk` (matches `part = (u32 *)h->sim_sig`). -/
@[expose] public def SweepPartU32Ok (ks_nv max_vars part_n : Nat) (part : List (BitVec 32)) :
    Prop :=
  part_n ≤ 2 * max_vars ∧
  (∀ i < part_n,
    let w := part[i]?.getD 0#32
    w = 0xFFFFFFFF#32 ∨ w.toNat < 2 * ks_nv) ∧
  (0 < part_n → part[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (2 < part_n → ∀ i < part_n, part[i]?.getD 0#32 = 0xFFFFFFFF#32 →
    2 ≤ i ∧ part[i - 1]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
    part[i - 2]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
  (∀ i < part_n, ∀ j < part_n, i ≠ j →
    part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
    (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2)

public theorem sweepPartStackOk_to_u32 {ks_nv max_vars part_n : Nat} {sig : List (BitVec 64)}
    (h : SweepPartStackOk ks_nv max_vars part_n sig) :
    SweepPartU32Ok ks_nv max_vars part_n (swpUnpackU64List sig) := by
  simpa only [SweepPartU32Ok, SweepPartStackOk, swpUnpackU64List_getElem?] using h

public theorem sweepPartStackOk_of_u32 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hev : part.length % 2 = 0) (h : SweepPartU32Ok ks_nv max_vars part_n part) :
    SweepPartStackOk ks_nv max_vars part_n (swpPackU32List part) := by
  simpa only [SweepPartStackOk, SweepPartU32Ok, swpPackU32List_simU32At hev] using h

/-- Count non-sentinel (`≠ 0xFFFFFFFF#32`) entries in `part[0 ..< n)`. -/
@[expose] public noncomputable def swpPartNonSent (part : List (BitVec 32)) (n : Nat) : Nat :=
  (List.range n).countP (fun i => part[i]?.getD 0#32 != 0xFFFFFFFF#32)

public theorem swpPartNonSent_zero (part : List (BitVec 32)) : swpPartNonSent part 0 = 0 := rfl

public theorem swpPartNonSent_succ (part : List (BitVec 32)) (n : Nat) :
    swpPartNonSent part (n + 1) =
      swpPartNonSent part n + if part[n]?.getD 0#32 ≠ 0xFFFFFFFF#32 then 1 else 0 := by
  unfold swpPartNonSent
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  by_cases h : part[n]?.getD 0#32 = 0xFFFFFFFF#32
  · simp [h]
  · simp [h]

private theorem swp_nodup_nat_length_le :
    ∀ {n : Nat} {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    have hfilt_nd : (xs.filter (· != n)).Nodup := hnd.sublist List.filter_sublist
    have hfilt_lt : ∀ x ∈ xs.filter (· != n), x < n := fun x hx => by
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
      have hxlt := hlt x hm
      have hxn : x ≠ n := bne_iff_ne.mp hne
      omega
    have hih := swp_nodup_nat_length_le hfilt_nd hfilt_lt
    have hstep : xs.length ≤ (xs.filter (· != n)).length + 1 := by
      clear hfilt_nd hfilt_lt hih hlt
      induction xs with
      | nil => simp
      | cons y ys ih =>
        rw [List.nodup_cons] at hnd
        by_cases hyn : y = n
        · subst y
          have hall : ys.filter (· != n) = ys :=
            List.filter_eq_self.mpr fun z hz => bne_iff_ne.mpr fun h => hnd.1 (h ▸ hz)
          simp [hall]
        · have hb : (y != n) = true := bne_iff_ne.mpr hyn
          simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons]
          have := ih hnd.2; omega
    omega

private theorem swp_nodup_getElem_ne {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → xs[i]'hi ≠ xs[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hne => by
    simp only [List.nodup_cons] at hnd
    exact swp_nodup_getElem_ne hnd.2 (by simp at hi; exact hi) (by simp at hj; exact hj) (by omega)
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne

private theorem swp_list_split_last {α : Type _} :
    ∀ (xs : List α), xs = [] ∨ ∃ init last, xs = init ++ [last]
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl⟩
  | x :: y :: rest =>
    match swp_list_split_last (y :: rest) with
    | Or.inl h => nomatch h
    | Or.inr ⟨init, last, heq⟩ => Or.inr ⟨x :: init, last, by simp [heq]⟩

public theorem swpPartNonSent_le_ks_nv {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) :
    swpPartNonSent part part_n ≤ ks_nv := by
  let idxs := (List.range part_n).filter (fun i => part[i]?.getD 0#32 != 0xFFFFFFFF#32)
  let vars := idxs.map (fun i => (part[i]?.getD 0#32).toNat / 2)
  have hlen : swpPartNonSent part part_n = vars.length := by
    unfold swpPartNonSent; simp [vars, idxs, List.countP_eq_length_filter]
  rw [hlen]
  have hnd_idxs : idxs.Nodup := (List.nodup_range).filter _
  have hnd_vars : vars.Nodup := List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
    simp only [vars, List.length_map] at ha hb
    simp only [vars, List.getElem_map]
    have ha_m : idxs[a]'ha ∈ idxs := List.getElem_mem ha
    have hb_m : idxs[b]'hb ∈ idxs := List.getElem_mem hb
    obtain ⟨ha_r, ha_ne⟩ := List.mem_filter.mp ha_m
    obtain ⟨hb_r, hb_ne⟩ := List.mem_filter.mp hb_m
    rw [List.mem_range] at ha_r hb_r
    have hne_ab : idxs[a]'ha ≠ idxs[b]'hb := swp_nodup_getElem_ne hnd_idxs ha hb (by omega)
    exact hp.2.2.2.2 _ ha_r _ hb_r hne_ab (bne_iff_ne.mp ha_ne) (bne_iff_ne.mp hb_ne)
  refine swp_nodup_nat_length_le hnd_vars fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hi_r, hi_ne⟩ := List.mem_filter.mp hi
  rw [List.mem_range] at hi_r
  rcases hp.2.1 i hi_r with hff | hlt
  · exact absurd hff (bne_iff_ne.mp hi_ne)
  · omega

public theorem swpPartNonSent_mono {part : List (BitVec 32)} {a b : Nat} (hab : a ≤ b) :
    swpPartNonSent part a ≤ swpPartNonSent part b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [swpPartNonSent_succ]; omega

/-! ## 3. Acyclic Doubly-Linked Schedule (`SweepSchedList`) Helpers -/

public theorem sweepSchedList_empty {cv : Nat} {gu trc : List (BitVec 32)}
    (hf : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hl : gu[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hprev : ∀ v < cv, trc[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hnext : ∀ v < cv, trc[cv + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    SweepSchedList cv gu trc [] :=
  ⟨List.nodup_nil, (fun _ hx => nomatch hx), hf, hl,
   (fun v hv _ => ⟨hprev v hv, hnext v hv⟩), (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩

public theorem sweepSchedList_len_le {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes) : nodes.length ≤ cv :=
  swp_nodup_nat_length_le hs.1 hs.2.1

public theorem sweepSchedList_gu_eq {cv : Nat} {gu gu' trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes)
    (hf : gu'[swpGuFirst]? = gu[swpGuFirst]?) (hl : gu'[swpGuLast]? = gu[swpGuLast]?) :
    SweepSchedList cv gu' trc nodes :=
  ⟨hs.1, hs.2.1, by rw [hf]; exact hs.2.2.1, by rw [hl]; exact hs.2.2.2.1,
   hs.2.2.2.2.1, hs.2.2.2.2.2⟩

private theorem swp_bv32_ne_ff_of_lt {x cv : Nat} (hx : x < cv) (hcv : cv < 2 ^ 31) :
    BitVec.ofNat 32 x ≠ 0xFFFFFFFF#32 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := by decide
  omega

private theorem swp_bv32_ofNat_inj {x y cv : Nat} (hx : x < cv) (hy : y < cv) (hcv : cv < 2 ^ 31)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact h'

public theorem sweepSchedList_not_mem_iff {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) {v : Nat} (hv : v < cv) :
    v ∉ nodes ↔
      trc[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      trc[cv + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      gu[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v := by
  constructor
  · intro hnm
    refine ⟨(hs.2.2.2.2.1 v hv hnm).1, (hs.2.2.2.2.1 v hv hnm).2, ?_⟩
    rw [hs.2.2.1]
    cases hn : nodes with
    | nil => exact Ne.symm (swp_bv32_ne_ff_of_lt hv hcv)
    | cons a as =>
      simp only [List.head?_cons]
      intro heq
      have hav : a = v := swp_bv32_ofNat_inj (hs.2.1 a (by simp [hn])) hv hcv heq
      exact hnm (by simp [hn, hav])
  · rintro ⟨hp, hn, hf⟩ hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hslot := hs.2.2.2.2.2 i hi
    by_cases hi0 : 0 < i
    · have hp' := hslot.1; simp only [hi0, ↓reduceDIte] at hp'
      rw [hp] at hp'
      exact swp_bv32_ne_ff_of_lt (hs.2.1 _ (List.getElem_mem _)) hcv hp'.symm
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      cases hns : nodes with
      | nil => simp [hns] at hi
      | cons a as =>
        have hhd : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 a := by
          rw [hs.2.2.1, hns]; rfl
        have ha_eq : (a :: as)[0]'(by simp) = a := rfl
        have hfa : gu[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 a := by
          simpa [hns] using hf
        exact hfa hhd

public theorem sweepSchedList_first_lt {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (_hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) :
    (gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ v rest, nodes = v :: rest ∧ v < cv ∧
      gu[swpGuFirst]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 v) := by
  have hf := hs.2.2.1
  cases hn : nodes with
  | nil => left; exact ⟨by rw [hf, hn]; rfl, rfl⟩
  | cons v rest =>
    right
    exact ⟨v, rest, rfl, hs.2.1 v (by simp [hn]), by rw [hf, hn]; rfl⟩

private theorem swp_getLast?_append_ne {α : Type} (xs ys : List α) (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => cases ys with | nil => exact absurd rfl hy | cons b bs => rfl
    | cons b bs =>
      change (b :: bs ++ ys).getLast? = ys.getLast?
      exact ih

private theorem swp_getLast?_eq_some_getElem {α : Type} :
    ∀ (xs : List α) (h : 0 < xs.length), xs.getLast? = some (xs[xs.length - 1]'(by omega))
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: b :: bs, _ => swp_getLast?_eq_some_getElem (b :: bs) (by simp)

public theorem sweepSchedList_last_lt {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (_hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes) :
    (gu[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ init v, nodes = init ++ [v] ∧ v < cv ∧
      gu[swpGuLast]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 v) := by
  have hl := hs.2.2.2.1
  rcases swp_list_split_last nodes with hnil | ⟨init, v, happ⟩
  · left; exact ⟨by rw [hl, hnil]; rfl, hnil⟩
  · right
    refine ⟨init, v, happ, hs.2.1 v (by simp [happ]), ?_⟩
    rw [hl, happ, swp_getLast?_append_ne _ _ (List.cons_ne_nil v [])]; rfl

public theorem sweepSchedList_prepend {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    {v : BitVec 32} (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv) (hnm : v.toNat ∉ nodes) :
    let first := gu[swpGuFirst]?.getD 0xFFFFFFFF#32
    let gu1 := if first = 0xFFFFFFFF#32 then gu.set swpGuLast v else gu
    let trc1 := if first = 0xFFFFFFFF#32 then trc else trc.set first.toNat v
    let trc2 := (trc1.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) first
    let gu2 := gu1.set swpGuFirst v
    SweepSchedList cv gu2 trc2 (v.toNat :: nodes) := by
  intro first gu1 trc1 trc2 gu2
  have hv_of : BitVec.ofNat 32 v.toNat = v := by simp
  have htrc1_len : trc1.length = trc.length := by dsimp only [trc1]; split <;> simp
  have hgu1_len : gu1.length = 64 := by dsimp only [gu1]; split <;> simp [hgu_len]
  have hf_case := sweepSchedList_first_lt hcv hs
  change (first = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ a rest, nodes = a :: rest ∧ a < cv ∧ first = BitVec.ofNat 32 a) at hf_case
  refine ⟨List.nodup_cons.mpr ⟨hnm, hs.1⟩, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hv; exact hs.2.1 x hx
  · dsimp only [gu2]; rw [List.getElem?_set_self (by unfold swpGuFirst; omega), Option.getD_some]
    simp [hv_of]
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by unfold swpGuFirst swpGuLast; decide)]
    rcases hf_case with ⟨hff, hnil⟩ | ⟨a, rest, hcons, ha, hfa⟩
    · have hg1 : gu1 = gu.set swpGuLast v := by dsimp only [gu1]; simp [hff]
      rw [hg1, List.getElem?_set_self (by unfold swpGuLast; omega), Option.getD_some, hnil]
      simp [hv_of]
    · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
      have hg1 : gu1 = gu := by dsimp only [gu1]; simp [hne_ff]
      rw [hg1, hs.2.2.2.1, hcons]
      simp
  · intro u hu hnu
    simp only [List.mem_cons, not_or] at hnu
    have hprev_u : trc1[u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      dsimp only [trc1]
      rcases hf_case with ⟨hff, _⟩ | ⟨a, rest, hcons, ha, hfa⟩
      · simp [hff]; exact (hs.2.2.2.2.1 u hu hnu.2).1
      · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
        have hf_nat : first.toNat = a := by
          rw [hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hua : u ≠ a := fun h => hnu.2 (by simp [hcons, h])
        simp only [hne_ff, ↓reduceIte, hf_nat, List.getElem?_set_ne (Ne.symm hua)]
        exact (hs.2.2.2.2.1 u hu hnu.2).1
    have hnext_u : trc1[cv + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      dsimp only [trc1]
      rcases hf_case with ⟨hff, _⟩ | ⟨a, rest, hcons, ha, hfa⟩
      · simp [hff]; exact (hs.2.2.2.2.1 u hu hnu.2).2
      · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
        have hf_nat : first.toNat = a := by
          rw [hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hne_ff, ↓reduceIte, hf_nat, List.getElem?_set_ne (by omega : a ≠ cv + u)]
        exact (hs.2.2.2.2.1 u hu hnu.2).2
    dsimp only [trc2]
    exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hnu.1)]
              exact hprev_u,
           by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact hnext_u⟩
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_cons]
      dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some]
        simp
      · rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
        rcases hf_case with ⟨hff, hnil⟩ | ⟨a, rest, hcons, _, hfa⟩
        · simp [hnil, hff]
        · simp [hcons, hfa]
    | succ j =>
      have hj : j < nodes.length := by simp at hi; omega
      have hnj_ne : nodes[j]'hj ≠ v.toNat := fun heq => hnm (heq ▸ List.getElem_mem hj)
      have hnj_lt : nodes[j]'hj < cv := hs.2.1 _ (List.getElem_mem hj)
      have hslot := hs.2.2.2.2.2 j hj
      dsimp only [trc2]
      constructor
      · simp only [List.getElem_cons_succ]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hnj_ne)]
        cases j with
        | zero =>
          rcases hf_case with ⟨_, hnil⟩ | ⟨a, rest, hcons, ha, hfa⟩
          · simp [hnil] at hj
          · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
            have hf_nat : first.toNat = a := by
              rw [hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h0_eq : nodes[0]'hj = a := by simp [hcons]
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hf_nat, h0_eq]
            rw [List.getElem?_set_self (by omega), Option.getD_some]
            simp [hv_of]
        | succ k =>
          rcases hf_case with ⟨_, hnil⟩ | ⟨a, rest, hcons, ha, hfa⟩
          · simp [hnil] at hj
          · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
            have hf_nat : first.toNat = a := by
              rw [hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hne_a : nodes[k + 1]'hj ≠ a := by
              have h0_eq : nodes[0]'(by omega) = a := by simp [hcons]
              rw [← h0_eq]
              exact swp_nodup_getElem_ne hs.1 hj (by omega) (by omega)
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hf_nat]
            rw [List.getElem?_set_ne (Ne.symm hne_a)]
            have h1 := hslot.1
            simp only [show 0 < k + 1 by omega, ↓reduceDIte, show k + 1 - 1 = k by omega] at h1
            simp only [show 0 < k + 1 + 1 by omega, ↓reduceDIte,
              show k + 1 + 1 - 1 = k + 1 by omega, List.getElem_cons_succ]
            exact h1
      · simp only [List.getElem_cons_succ]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have htrc1_next : trc1[cv + nodes[j]'hj]?.getD 0xFFFFFFFF#32 =
            trc[cv + nodes[j]'hj]?.getD 0xFFFFFFFF#32 := by
          dsimp only [trc1]
          rcases hf_case with ⟨hff, _⟩ | ⟨a, rest, _, ha, hfa⟩
          · simp [hff]
          · have hne_ff : first ≠ 0xFFFFFFFF#32 := by rw [hfa]; exact swp_bv32_ne_ff_of_lt ha hcv
            have hf_nat : first.toNat = a := by
              rw [hfa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [hne_ff, ↓reduceIte, hf_nat]
            rw [List.getElem?_set_ne (by omega : a ≠ cv + nodes[j]'hj)]
        rw [htrc1_next]
        simp only [List.length_cons]
        have h2 := hslot.2
        by_cases hlt : j + 1 < nodes.length
        · simp only [hlt, ↓reduceDIte] at h2
          simp only [show j + 1 + 1 < nodes.length + 1 by omega, ↓reduceDIte]
          exact h2
        · simp only [hlt, ↓reduceDIte] at h2
          simp only [show ¬ (j + 1 + 1 < nodes.length + 1) by omega, ↓reduceDIte]
          exact h2

public theorem sweepSchedList_popLast {cv : Nat} {gu trc : List (BitVec 32)}
    {init : List Nat} {res : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hres_lt : res.toNat < cv)
    (hs : SweepSchedList cv gu trc (init ++ [res.toNat])) :
    let prev := trc[res.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set res.toNat 0xFFFFFFFF#32
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst 0xFFFFFFFF#32 else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) 0xFFFFFFFF#32
    let gu2 := gu1.set swpGuLast prev
    SweepSchedList cv gu2 trc2 init := by
  intro prev trc1 gu1 trc2 gu2
  have hnd_all := hs.1
  have hnd_init : init.Nodup := (List.nodup_append.mp hnd_all).1
  have hres_nm : res.toNat ∉ init := fun hm =>
    (List.nodup_append.mp hnd_all).2.2 res.toNat hm res.toNat List.mem_cons_self rfl
  have hinit_lt : ∀ x ∈ init, x < cv := fun x hx => hs.2.1 x (List.mem_append_left _ hx)
  have hlast_idx : init.length < (init ++ [res.toNat]).length := by simp
  have hlast_slot := hs.2.2.2.2.2 init.length hlast_idx
  have hlast_el : (init ++ [res.toNat])[init.length]'hlast_idx = res.toNat := by simp
  rw [hlast_el] at hlast_slot
  have hprev_eq : prev =
      if h0 : 0 < init.length then BitVec.ofNat 32 (init[init.length - 1]'(by omega))
      else 0xFFFFFFFF#32 := by
    have h1 := hlast_slot.1
    by_cases h0 : 0 < init.length
    · simp only [h0, ↓reduceDIte] at h1 ⊢
      have hel : (init ++ [res.toNat])[init.length - 1]'(by omega) =
          init[init.length - 1]'(by omega) := List.getElem_append_left (by omega)
      simpa [prev, hel] using h1
    · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
  have hres_next : trc[cv + res.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    have h2 := hlast_slot.2
    simp only [List.length_append, List.length_singleton, Nat.lt_irrefl, ↓reduceDIte] at h2
    exact h2
  have hgu1_len : gu1.length = 64 := by dsimp only [gu1]; split <;> simp [hgu_len]
  refine ⟨hnd_init, hinit_lt, ?_, ?_, ?_, ?_⟩
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by unfold swpGuFirst swpGuLast; decide)]
    rcases swp_list_split_last init with hnil | ⟨init', a, happ⟩
    · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [hnil]
      dsimp only [gu1]; simp only [hpf, ↓reduceIte]
      rw [List.getElem?_set_self (by unfold swpGuFirst; omega), Option.getD_some, hnil]; rfl
    · have hpos : 0 < init.length := by simp [happ]
      have hlast_lt : init[init.length - 1]'(by omega) < cv :=
        hinit_lt _ (List.getElem_mem _)
      have hpne : prev ≠ 0xFFFFFFFF#32 := by
        rw [hprev_eq]; simp only [hpos, ↓reduceDIte]
        exact swp_bv32_ne_ff_of_lt hlast_lt hcv
      dsimp only [gu1]; simp only [hpne, ↓reduceIte]
      rw [hs.2.2.1, happ]
      cases init' <;> simp
  · dsimp only [gu2]
    rw [List.getElem?_set_self (by unfold swpGuLast; omega), Option.getD_some, hprev_eq]
    rcases swp_list_split_last init with hnil | ⟨init', a, happ⟩
    · simp [hnil]
    · have hpos : 0 < init.length := by simp [happ]
      have hel : init[init.length - 1]'(by omega) = a := by
        simp [happ]
      simp only [hpos, ↓reduceDIte, hel]
      rw [happ, swp_getLast?_append_ne _ _ (List.cons_ne_nil a [])]; rfl
  · intro u hu hnu
    by_cases hur : u = res.toNat
    · subst hur
      by_cases h0 : 0 < init.length
      · have hlast_lt : init[init.length - 1]'(by omega) < cv := hinit_lt _ (List.getElem_mem _)
        have hpne : prev ≠ 0xFFFFFFFF#32 := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte]
          exact swp_bv32_ne_ff_of_lt hlast_lt hcv
        have hp_nat : prev.toNat = init[init.length - 1]'(by omega) := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hp_ne_r : prev.toNat ≠ res.toNat := by
          rw [hp_nat]; exact fun h => hres_nm (h ▸ List.getElem_mem _)
        dsimp only [trc2, trc1]; simp only [hpne, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
                  Option.getD_some],
               by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hres_next⟩
      · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
        dsimp only [trc2, trc1]; simp only [hpf, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_self (by omega), Option.getD_some],
               by rw [List.getElem?_set_ne (by omega)]; exact hres_next⟩
    · have hnm_all : u ∉ init ++ [res.toNat] := by simp [hnu, hur]
      have horig := hs.2.2.2.2.1 u hu hnm_all
      by_cases h0 : 0 < init.length
      · have hlast_lt : init[init.length - 1]'(by omega) < cv := hinit_lt _ (List.getElem_mem _)
        have hpne : prev ≠ 0xFFFFFFFF#32 := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte]
          exact swp_bv32_ne_ff_of_lt hlast_lt hcv
        have hp_nat : prev.toNat = init[init.length - 1]'(by omega) := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hu_ne_p : u ≠ prev.toNat := by
          rw [hp_nat]; exact fun h => hnu (h ▸ List.getElem_mem _)
        dsimp only [trc2, trc1]; simp only [hpne, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hur)]
                  exact horig.1,
               by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact horig.2⟩
      · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
        dsimp only [trc2, trc1]; simp only [hpf, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (Ne.symm hur)]; exact horig.1,
               by rw [List.getElem?_set_ne (by omega)]; exact horig.2⟩
  · intro i hi
    have hpos : 0 < init.length := by omega
    have hlast_lt : init[init.length - 1]'(by omega) < cv := hinit_lt _ (List.getElem_mem _)
    have hpne : prev ≠ 0xFFFFFFFF#32 := by
      rw [hprev_eq]; simp only [hpos, ↓reduceDIte]
      exact swp_bv32_ne_ff_of_lt hlast_lt hcv
    have hp_nat : prev.toNat = init[init.length - 1]'(by omega) := by
      rw [hprev_eq]; simp only [hpos, ↓reduceDIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hni_lt : init[i]'hi < cv := hinit_lt _ (List.getElem_mem hi)
    have hni_ne_r : init[i]'hi ≠ res.toNat := fun h => hres_nm (h ▸ List.getElem_mem hi)
    have hslot := hs.2.2.2.2.2 i (by simp; omega)
    have hel_i : (init ++ [res.toNat])[i]'(by simp; omega) = init[i]'hi :=
      List.getElem_append_left hi
    rw [hel_i] at hslot
    dsimp only [trc2, trc1]; simp only [hpne, ↓reduceIte]
    constructor
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hni_ne_r)]
      have h1 := hslot.1
      by_cases h0 : 0 < i
      · simp only [h0, ↓reduceDIte] at h1 ⊢
        rwa [List.getElem_append_left (by omega)] at h1
      · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
    · by_cases hlt : i + 1 < init.length
      · have hne_last : init[i]'hi ≠ prev.toNat := by
          rw [hp_nat]; exact swp_nodup_getElem_ne hnd_init hi (by omega) (by omega)
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have h2 := hslot.2
        simp only [show i + 1 < (init ++ [res.toNat]).length by simp; omega, ↓reduceDIte] at h2
        simp only [hlt, ↓reduceDIte]
        rwa [List.getElem_append_left hlt] at h2
      · have hieq : i = init.length - 1 := by omega
        have heq_p : init[i]'hi = prev.toNat := by rw [hp_nat]; congr 1
        rw [heq_p, List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
        simp [hlt]

public theorem sweepSchedList_append_new {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv) (hnm : v.toNat ∉ nodes) :
    let last := gu[swpGuLast]?.getD 0xFFFFFFFF#32
    let gu1 := if last = 0xFFFFFFFF#32 then gu.set swpGuFirst v else gu
    let trc1 := if last = 0xFFFFFFFF#32 then trc else trc.set (cv + last.toNat) v
    let trc2 := (trc1.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32
    let gu2 := gu1.set swpGuLast v
    SweepSchedList cv gu2 trc2 (nodes ++ [v.toNat]) := by
  intro last gu1 trc1 trc2 gu2
  have hv_of : BitVec.ofNat 32 v.toNat = v := by simp
  have htrc1_len : trc1.length = trc.length := by dsimp only [trc1]; split <;> simp
  have hgu1_len : gu1.length = 64 := by dsimp only [gu1]; split <;> simp [hgu_len]
  have hl_case := sweepSchedList_last_lt hcv hs
  change (last = 0xFFFFFFFF#32 ∧ nodes = []) ∨
    (∃ init a, nodes = init ++ [a] ∧ a < cv ∧ last = BitVec.ofNat 32 a) at hl_case
  refine ⟨List.nodup_append.mpr ⟨hs.1, by simp, fun x hx y hy heq => by
      simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnm hx⟩,
    fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hs.2.1 x hx; exact hv,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [gu2]
    rw [List.getElem?_set_ne (by unfold swpGuFirst swpGuLast; decide)]
    rcases hl_case with ⟨hff, hnil⟩ | ⟨init, a, happ, ha, hla⟩
    · dsimp only [gu1]; simp only [hff, ↓reduceIte]
      rw [List.getElem?_set_self (by unfold swpGuFirst; omega), Option.getD_some, hnil]
      simp [hv_of]
    · have hne_ff : last ≠ 0xFFFFFFFF#32 := by rw [hla]; exact swp_bv32_ne_ff_of_lt ha hcv
      dsimp only [gu1]; simp only [hne_ff, ↓reduceIte]
      rw [hs.2.2.1, happ]
      cases init <;> simp
  · dsimp only [gu2]
    rw [List.getElem?_set_self (by unfold swpGuLast; omega), Option.getD_some]
    simp [hv_of]
  · intro u hu hnu
    simp only [List.mem_append, List.mem_singleton, not_or] at hnu
    have horig := hs.2.2.2.2.1 u hu hnu.1
    have htrc1_eq : trc1[u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        trc1[cv + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      dsimp only [trc1]
      rcases hl_case with ⟨hff, _⟩ | ⟨init, a, happ, ha, hla⟩
      · simp [hff]; exact horig
      · have hne_ff : last ≠ 0xFFFFFFFF#32 := by rw [hla]; exact swp_bv32_ne_ff_of_lt ha hcv
        have hl_nat : last.toNat = a := by
          rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hua : u ≠ a := fun h => hnu.1 (by simp [happ, h])
        simp only [hne_ff, ↓reduceIte, hl_nat]
        exact ⟨by rw [List.getElem?_set_ne (by omega)]; exact horig.1,
               by rw [List.getElem?_set_ne (by omega)]; exact horig.2⟩
    dsimp only [trc2]
    exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hnu.2)]
              exact htrc1_eq.1,
           by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact htrc1_eq.2⟩
  · intro i hi
    by_cases hilt : i < nodes.length
    · have hel : (nodes ++ [v.toNat])[i]'hi = nodes[i]'hilt := List.getElem_append_left hilt
      have hni_lt : nodes[i]'hilt < cv := hs.2.1 _ (List.getElem_mem hilt)
      have hni_ne_v : nodes[i]'hilt ≠ v.toNat := fun h => hnm (h ▸ List.getElem_mem hilt)
      have hslot := hs.2.2.2.2.2 i hilt
      rw [hel]; dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hni_ne_v)]
        have htrc1_p : trc1[nodes[i]'hilt]?.getD 0xFFFFFFFF#32 =
            trc[nodes[i]'hilt]?.getD 0xFFFFFFFF#32 := by
          dsimp only [trc1]
          rcases hl_case with ⟨hff, _⟩ | ⟨_, a, _, ha, hla⟩
          · simp [hff]
          · have hne_ff : last ≠ 0xFFFFFFFF#32 := by rw [hla]; exact swp_bv32_ne_ff_of_lt ha hcv
            simp only [hne_ff, ↓reduceIte]
            rw [List.getElem?_set_ne (by omega : cv + last.toNat ≠ nodes[i]'hilt)]
        rw [htrc1_p]
        have h1 := hslot.1
        by_cases h0 : 0 < i
        · simp only [h0, ↓reduceDIte] at h1 ⊢
          rw [List.getElem_append_left (by omega)]; exact h1
        · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        by_cases hnext : i + 1 < nodes.length
        · rcases hl_case with ⟨_, hnil⟩ | ⟨init, a, happ, ha, hla⟩
          · simp [hnil] at hilt
          · have hne_ff : last ≠ 0xFFFFFFFF#32 := by rw [hla]; exact swp_bv32_ne_ff_of_lt ha hcv
            have hl_nat : last.toNat = a := by
              rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hlast_idx : nodes[nodes.length - 1]'(by omega) = a := by
              simp [happ]
            have hne_a : nodes[i]'hilt ≠ a := by
              rw [← hlast_idx]
              exact swp_nodup_getElem_ne hs.1 hilt (by omega) (by omega)
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hl_nat]
            rw [List.getElem?_set_ne (by omega : cv + a ≠ cv + nodes[i]'hilt)]
            have h2 := hslot.2
            simp only [hnext, ↓reduceDIte] at h2
            simp only [show i + 1 < (nodes ++ [v.toNat]).length by simp; omega, ↓reduceDIte,
              List.getElem_append_left hnext]
            exact h2
        · rcases hl_case with ⟨_, hnil⟩ | ⟨init, a, happ, ha, hla⟩
          · simp [hnil] at hilt
          · have hne_ff : last ≠ 0xFFFFFFFF#32 := by rw [hla]; exact swp_bv32_ne_ff_of_lt ha hcv
            have hl_nat : last.toNat = a := by
              rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hln : nodes.length = init.length + 1 := by simp [happ]
            have hi_eq : i = init.length := by omega
            have hna : nodes[i]'hilt = a := by subst hi_eq; simp [happ]
            dsimp only [trc1]
            simp only [hne_ff, ↓reduceIte, hl_nat, hna]
            rw [List.getElem?_set_self (by omega), Option.getD_some]
            have hlt' : i + 1 < (nodes ++ [v.toNat]).length := by simp; omega
            simp only [hlt', ↓reduceDIte]
            have hel' : (nodes ++ [v.toNat])[i + 1]'hlt' = v.toNat := by
              have : i + 1 = nodes.length := by omega
              simp [this]
            rw [hel', hv_of]
    · have hi_eq : i = nodes.length := by simp at hi; omega
      subst hi_eq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      dsimp only [trc2]
      constructor
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some]
        rcases hl_case with ⟨hff, hnil⟩ | ⟨init, a, happ, _, hla⟩
        · simp [hnil, hff]
        · have hpos : 0 < nodes.length := by simp [happ]
          simp only [hpos, ↓reduceDIte,
            List.getElem_append_left (by omega : nodes.length - 1 < nodes.length)]
          have hna : nodes[nodes.length - 1]'(by omega) = a := by simp [happ]
          rw [hna, hla]
      · rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
        simp

public theorem sweepSchedList_unlink_nonLast {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv)
    (hnext_ne : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let next := trc[cv + v.toNat]?.getD 0xFFFFFFFF#32
    let prev := trc[v.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set next.toNat prev
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) next
    let trc_u := (trc2.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) 0xFFFFFFFF#32
    next.toNat < cv ∧
    (prev = 0xFFFFFFFF#32 ∨ prev.toNat < cv) ∧
    v.toNat ∈ nodes ∧
    SweepSchedList cv gu1 trc_u (nodes.erase v.toNat) ∧
    (∀ u < cv, u ≠ v.toNat →
      trc2[u]? = trc_u[u]? ∧ trc2[cv + u]? = trc_u[cv + u]?) := by
  intro next prev trc1 gu1 trc2 trc_u
  have hv_mem : v.toNat ∈ nodes :=
    Classical.byContradiction fun hnm => hnext_ne (hs.2.2.2.2.1 v.toNat hv hnm).2
  obtain ⟨k, hk, hnk⟩ := List.getElem_of_mem hv_mem
  have hslot := hs.2.2.2.2.2 k hk
  rw [hnk] at hslot
  have hk1 : k + 1 < nodes.length :=
    Classical.byContradiction fun hge => by
      have h2 := hslot.2; simp only [hge, ↓reduceDIte] at h2; exact hnext_ne h2
  have hnext_eq : next = BitVec.ofNat 32 (nodes[k + 1]'hk1) := by
    have h2 := hslot.2; simp only [hk1, ↓reduceDIte] at h2; exact h2
  have hnext_lt : next.toNat < cv := by
    rw [hnext_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (hs.2.1 _ (List.getElem_mem hk1)) (by omega))]
    exact hs.2.1 _ (List.getElem_mem hk1)
  have hnext_nat : next.toNat = nodes[k + 1]'hk1 := by
    rw [hnext_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (hs.2.1 _ (List.getElem_mem hk1)) (by omega))]
  have hprev_eq : prev =
      if h0 : 0 < k then BitVec.ofNat 32 (nodes[k - 1]'(by omega)) else 0xFFFFFFFF#32 :=
    hslot.1
  have hprev_dom : prev = 0xFFFFFFFF#32 ∨ prev.toNat < cv := by
    by_cases h0 : 0 < k
    · right; rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
      have := hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))
      rw [Nat.mod_eq_of_lt (by omega)]; exact this
    · left; rw [hprev_eq]; simp [h0]
  have hsplit : nodes = nodes.take k ++ v.toNat :: nodes.drop (k + 1) := by
    have h1 := (List.take_append_drop k nodes).symm
    have h2 : nodes.drop k = v.toNat :: nodes.drop (k + 1) := by
      rw [← hnk]; exact List.drop_eq_getElem_cons hk
    rw [h2] at h1; exact h1
  have herase : nodes.erase v.toNat = nodes.take k ++ nodes.drop (k + 1) := by
    have hv_not_tk : v.toNat ∉ nodes.take k := fun hm => by
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
      rw [List.length_take] at hj; rw [List.getElem_take] at hje
      exact swp_nodup_getElem_ne hs.1 (by omega : j < nodes.length) hk (by omega)
        (hje.trans hnk.symm)
    rw [show nodes.erase v.toNat = (nodes.take k ++ v.toNat :: nodes.drop (k + 1)).erase v.toNat
      from congrArg (·.erase v.toNat) hsplit]
    rw [List.erase_append_right _ hv_not_tk, List.erase_cons_head]
  have htrc1_len : trc1.length = trc.length := List.length_set
  have htrc2_len : trc2.length = trc.length := by dsimp only [trc2]; split <;> simp [htrc1_len]
  have hgu1_len : gu1.length = 64 := by dsimp only [gu1]; split <;> simp [hgu_len]
  have hnd_er : (nodes.erase v.toNat).Nodup := hs.1.erase v.toNat
  have hv_nm_er : v.toNat ∉ nodes.erase v.toNat := fun hm => by
    rw [herase, List.mem_append] at hm
    rcases hm with h1 | h2
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h1
      rw [List.length_take] at hj; rw [List.getElem_take] at hje
      exact swp_nodup_getElem_ne hs.1 (by omega : j < nodes.length) hk (by omega)
        (hje.trans hnk.symm)
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h2
      rw [List.length_drop] at hj; rw [List.getElem_drop] at hje
      exact swp_nodup_getElem_ne hs.1 (by omega : k + 1 + j < nodes.length) hk (by omega)
        (hje.trans hnk.symm)
  have hlen_er : (nodes.erase v.toNat).length = nodes.length - 1 := by
    rw [herase, List.length_append, List.length_take, List.length_drop]; omega
  have hel_er : ∀ (i : Nat) (hi : i < (nodes.erase v.toNat).length),
      (nodes.erase v.toNat)[i]'hi =
        if hlt : i < k then nodes[i]'(by omega) else nodes[i + 1]'(by omega) := fun i hi => by
    have hi' : i < (nodes.take k ++ nodes.drop (k + 1)).length := by rwa [← herase]
    have htk : (nodes.take k).length = k := List.length_take_of_le (by omega)
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceDIte]
      calc (nodes.erase v.toNat)[i]'hi = (nodes.take k ++ nodes.drop (k + 1))[i]'hi' := by
            simp [herase]
        _ = (nodes.take k)[i]'(by omega) := List.getElem_append_left (by omega)
        _ = nodes[i]'(by omega) := List.getElem_take
    · simp only [hlt, ↓reduceDIte]
      calc (nodes.erase v.toNat)[i]'hi = (nodes.take k ++ nodes.drop (k + 1))[i]'hi' := by
            simp [herase]
        _ = (nodes.drop (k + 1))[i - k]'(by simp [List.length_drop]; omega) := by
            rw [List.getElem_append_right (by omega)]; simp [htk]
        _ = nodes[i + 1]'(by omega) := by rw [List.getElem_drop]; congr 1; omega
  have htrc2_u : ∀ u < cv, u ≠ v.toNat →
      trc2[u]? = trc_u[u]? ∧ trc2[cv + u]? = trc_u[cv + u]? := fun u hu hne => by
    dsimp only [trc_u]
    exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hne)],
           by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
  refine ⟨hnext_lt, hprev_dom, hv_mem, ⟨hnd_er,
    fun x hx => hs.2.1 x (List.mem_of_mem_erase hx), ?_, ?_, ?_, ?_⟩, htrc2_u⟩
  · by_cases h0 : 0 < k
    · have hpne : prev ≠ 0xFFFFFFFF#32 := by
        rw [hprev_eq]; simp only [h0, ↓reduceDIte]
        exact swp_bv32_ne_ff_of_lt
          (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))) hcv
      dsimp only [gu1]; simp only [hpne, ↓reduceIte]
      rw [hs.2.2.1, herase]
      cases hn : nodes with
      | nil => simp [hn] at hk
      | cons a as =>
        cases k with
        | zero => omega
        | succ k' => simp
    · have hk0 : k = 0 := by omega
      subst hk0
      have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp
      dsimp only [gu1]; simp only [hpf, ↓reduceIte]
      rw [List.getElem?_set_self (by unfold swpGuFirst; omega), Option.getD_some, herase, hnext_eq]
      simp only [List.take_zero, List.nil_append]
      rw [List.drop_eq_getElem_cons hk1]; rfl
  · have hgu1_last : gu1[swpGuLast]?.getD 0xFFFFFFFF#32 = gu[swpGuLast]?.getD 0xFFFFFFFF#32 := by
      dsimp only [gu1]; split
      · rw [List.getElem?_set_ne (by unfold swpGuFirst swpGuLast; decide)]
      · rfl
    rw [hgu1_last, hs.2.2.2.1, herase]
    have hdrop_ne : nodes.drop (k + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    rw [swp_getLast?_append_ne _ _ hdrop_ne,
      swp_getLast?_eq_some_getElem nodes (by omega),
      swp_getLast?_eq_some_getElem (nodes.drop (k + 1)) (by simp [List.length_drop]; omega)]
    dsimp only
    congr 1
    simp only [List.length_drop, List.getElem_drop]
    congr 1; omega
  · intro u hu hnu
    by_cases huv : u = v.toNat
    · subst huv; dsimp only [trc_u]
      exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
                Option.getD_some],
             by rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]⟩
    · have hnu_orig : u ∉ nodes := fun hm =>
        hnu (by rw [herase]; rw [hsplit] at hm; simp [huv] at hm ⊢; exact hm)
      have horig := hs.2.2.2.2.1 u hu hnu_orig
      have hne_next : u ≠ next.toNat := by
        rw [hnext_nat]; exact fun h => hnu_orig (h ▸ List.getElem_mem hk1)
      rw [← (htrc2_u u hu huv).1, ← (htrc2_u u hu huv).2]
      by_cases h0 : 0 < k
      · have hpne : prev ≠ 0xFFFFFFFF#32 := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte]
          exact swp_bv32_ne_ff_of_lt (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length)))
            hcv
        have hp_nat : prev.toNat = nodes[k - 1]'(by omega) := by
          rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_trans
            (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))) (by omega))
        have hne_prev : u ≠ prev.toNat := by
          rw [hp_nat]
          exact fun h => hnu_orig (h ▸ List.getElem_mem (by omega : k - 1 < nodes.length))
        dsimp only [trc2, trc1]; simp only [hpne, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hne_next)]
                  exact horig.1,
               by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact horig.2⟩
      · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
        dsimp only [trc2, trc1]; simp only [hpf, ↓reduceIte]
        exact ⟨by rw [List.getElem?_set_ne (Ne.symm hne_next)]; exact horig.1,
               by rw [List.getElem?_set_ne (by omega)]; exact horig.2⟩
  · intro i hi
    have hni_er := hel_er i hi
    have hni_lt : (nodes.erase v.toNat)[i]'hi < cv :=
      hs.2.1 _ (List.mem_of_mem_erase (List.getElem_mem hi))
    have hni_ne_v : (nodes.erase v.toNat)[i]'hi ≠ v.toNat := fun h => by
      have hm := List.getElem_mem hi; rw [h] at hm; exact hv_nm_er hm
    rw [← (htrc2_u _ hni_lt hni_ne_v).1, ← (htrc2_u _ hni_lt hni_ne_v).2, hni_er]
    have hprev_set : ∀ (x : Nat), x < cv →
        trc2[x]?.getD 0xFFFFFFFF#32 = trc1[x]?.getD 0xFFFFFFFF#32 := fun x hx => by
      dsimp only [trc2]; split; rfl; rw [List.getElem?_set_ne (by omega)]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      have hi_nodes : i < nodes.length := by omega
      have hslot_i := hs.2.2.2.2.2 i hi_nodes
      have hne_next : nodes[i]'hi_nodes ≠ next.toNat := by
        rw [hnext_nat]
        exact swp_nodup_getElem_ne hs.1 hi_nodes hk1 (by omega)
      constructor
      · rw [hprev_set _ (hs.2.1 _ (List.getElem_mem hi_nodes))]
        dsimp only [trc1]; rw [List.getElem?_set_ne (Ne.symm hne_next)]
        have h1 := hslot_i.1
        by_cases h0 : 0 < i
        · simp only [h0, ↓reduceDIte] at h1 ⊢
          rw [hel_er (i - 1) (by omega)]; simp [show i - 1 < k by omega, h1]
        · simp only [h0, ↓reduceDIte] at h1 ⊢; exact h1
      · by_cases hik1 : i + 1 = k
        · have h0 : 0 < k := by omega
          have hpne : prev ≠ 0xFFFFFFFF#32 := by
            rw [hprev_eq]; simp only [h0, ↓reduceDIte]
            exact swp_bv32_ne_ff_of_lt
              (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))) hcv
          have hp_nat : prev.toNat = nodes[i]'hi_nodes := by
            rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt
              (Nat.lt_trans (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length)))
                (by omega))]
            congr 1; omega
          have hp_lt_cv : prev.toNat < cv := by
            rw [hp_nat]; exact hs.2.1 _ (List.getElem_mem hi_nodes)
          dsimp only [trc2]; simp only [hpne, ↓reduceIte, ← hp_nat]
          rw [List.getElem?_set_self (by rw [htrc1_len]; omega), Option.getD_some]
          have hlt' : i + 1 < (nodes.erase v.toNat).length := by omega
          simp only [hlt', ↓reduceDIte, hel_er (i + 1) hlt', show ¬ (i + 1 < k) by omega,
            ↓reduceDIte, hnext_eq]
          congr 2; omega
        · have hik_lt : i + 1 < k := by omega
          have htrc2_nx : trc2[cv + nodes[i]'hi_nodes]?.getD 0xFFFFFFFF#32 =
              trc[cv + nodes[i]'hi_nodes]?.getD 0xFFFFFFFF#32 := by
            dsimp only [trc2, trc1]
            by_cases h0 : 0 < k
            · have hpne : prev ≠ 0xFFFFFFFF#32 := by
                rw [hprev_eq]; simp only [h0, ↓reduceDIte]
                exact swp_bv32_ne_ff_of_lt
                  (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))) hcv
              have hp_nat : prev.toNat = nodes[k - 1]'(by omega) := by
                rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt
                  (Nat.lt_trans (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length)))
                    (by omega))
              have hne_p : nodes[i]'hi_nodes ≠ prev.toNat := by
                rw [hp_nat]
                exact swp_nodup_getElem_ne hs.1 hi_nodes (by omega) (by omega)
              simp only [hpne, ↓reduceIte]
              rw [List.getElem?_set_ne (by omega : cv + prev.toNat ≠ cv + nodes[i]'hi_nodes),
                List.getElem?_set_ne (by omega : next.toNat ≠ cv + nodes[i]'hi_nodes)]
            · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
              simp only [hpf, ↓reduceIte]
              rw [List.getElem?_set_ne (by omega : next.toNat ≠ cv + nodes[i]'hi_nodes)]
          rw [htrc2_nx]
          have h2 := hslot_i.2
          simp only [show i + 1 < nodes.length by omega, ↓reduceDIte] at h2
          have hlt' : i + 1 < (nodes.erase v.toNat).length := by omega
          simp only [hlt', ↓reduceDIte, hel_er (i + 1) hlt', hik_lt, ↓reduceDIte]
          exact h2
    · simp only [hik, ↓reduceDIte]
      have hi1_nodes : i + 1 < nodes.length := by omega
      have hslot_i := hs.2.2.2.2.2 (i + 1) hi1_nodes
      constructor
      · rw [hprev_set _ (hs.2.1 _ (List.getElem_mem hi1_nodes))]
        by_cases hik_eq : i = k
        · subst hik_eq
          dsimp only [trc1]; rw [← hnext_nat, List.getElem?_set_self (by omega), Option.getD_some,
            hprev_eq]
          by_cases h0 : 0 < i
          · simp only [h0, ↓reduceDIte, hel_er (i - 1) (by omega), show i - 1 < i by omega]
          · simp [h0]
        · have hne_next : nodes[i + 1]'hi1_nodes ≠ next.toNat := by
            rw [hnext_nat]
            exact swp_nodup_getElem_ne hs.1 hi1_nodes hk1 (by omega)
          dsimp only [trc1]; rw [List.getElem?_set_ne (Ne.symm hne_next)]
          have h1 := hslot_i.1
          simp only [show 0 < i + 1 by omega, ↓reduceDIte, show i + 1 - 1 = i by omega] at h1
          have hi_pos : 0 < i := by omega
          simp only [hi_pos, ↓reduceDIte, hel_er (i - 1) (by omega),
            show ¬ (i - 1 < k) by omega, ↓reduceDIte, show i - 1 + 1 = i by omega]
          exact h1
      · have htrc2_nx : trc2[cv + nodes[i + 1]'hi1_nodes]?.getD 0xFFFFFFFF#32 =
            trc[cv + nodes[i + 1]'hi1_nodes]?.getD 0xFFFFFFFF#32 := by
          dsimp only [trc2, trc1]
          by_cases h0 : 0 < k
          · have hpne : prev ≠ 0xFFFFFFFF#32 := by
              rw [hprev_eq]; simp only [h0, ↓reduceDIte]
              exact swp_bv32_ne_ff_of_lt
                (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length))) hcv
            have hp_nat : prev.toNat = nodes[k - 1]'(by omega) := by
              rw [hprev_eq]; simp only [h0, ↓reduceDIte, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt
                (Nat.lt_trans (hs.2.1 _ (List.getElem_mem (by omega : k - 1 < nodes.length)))
                  (by omega))
            have hne_p : nodes[i + 1]'hi1_nodes ≠ prev.toNat := by
              rw [hp_nat]
              exact swp_nodup_getElem_ne hs.1 hi1_nodes (by omega) (by omega)
            simp only [hpne, ↓reduceIte]
            rw [List.getElem?_set_ne (by omega : cv + prev.toNat ≠ cv + nodes[i + 1]'hi1_nodes),
              List.getElem?_set_ne (by omega : next.toNat ≠ cv + nodes[i + 1]'hi1_nodes)]
          · have hpf : prev = 0xFFFFFFFF#32 := by rw [hprev_eq]; simp [h0]
            simp only [hpf, ↓reduceIte]
            rw [List.getElem?_set_ne (by omega : next.toNat ≠ cv + nodes[i + 1]'hi1_nodes)]
        rw [htrc2_nx]
        have h2 := hslot_i.2
        by_cases hlt : i + 1 < (nodes.erase v.toNat).length
        · have hlt2 : i + 1 + 1 < nodes.length := by omega
          simp only [hlt2, ↓reduceDIte] at h2
          simp only [hlt, ↓reduceDIte, hel_er (i + 1) hlt, show ¬ (i + 1 < k) by omega,
            ↓reduceDIte]
          exact h2
        · have hge2 : ¬ (i + 1 + 1 < nodes.length) := by omega
          simp only [hge2, ↓reduceDIte] at h2
          simp only [hlt, ↓reduceDIte]; exact h2

public theorem sweepSchedList_move_to_end {cv : Nat} {gu trc : List (BitVec 32)}
    {nodes : List Nat} {v : BitVec 32}
    (hcv : cv < 2 ^ 31) (hgu_len : gu.length = 64) (htrc_len : 2 * cv ≤ trc.length)
    (hs : SweepSchedList cv gu trc nodes) (hv : v.toNat < cv)
    (hnext_ne : trc[cv + v.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let next := trc[cv + v.toNat]?.getD 0xFFFFFFFF#32
    let prev := trc[v.toNat]?.getD 0xFFFFFFFF#32
    let trc1 := trc.set next.toNat prev
    let gu1 := if prev = 0xFFFFFFFF#32 then gu.set swpGuFirst next else gu
    let trc2 := if prev = 0xFFFFFFFF#32 then trc1 else trc1.set (cv + prev.toNat) next
    let last := gu1[swpGuLast]?.getD 0xFFFFFFFF#32
    let gu2 := if last = 0xFFFFFFFF#32 then gu1.set swpGuFirst v else gu1
    let trc3 := if last = 0xFFFFFFFF#32 then trc2 else trc2.set (cv + last.toNat) v
    let trc4 := (trc3.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32
    let gu3 := gu2.set swpGuLast v
    SweepSchedList cv gu3 trc4 (nodes.erase v.toNat ++ [v.toNat]) := by
  intro next prev trc1 gu1 trc2 last gu2 trc3 trc4 gu3
  obtain ⟨hnext_lt, hprev_dom, hv_mem, hs_u, hu_eq⟩ :=
    sweepSchedList_unlink_nonLast hcv hgu_len htrc_len hs hv hnext_ne
  let trc_u := (trc2.set v.toNat 0xFFFFFFFF#32).set (cv + v.toNat) 0xFFFFFFFF#32
  have hgu1_len : gu1.length = 64 := by dsimp only [gu1]; split <;> simp [hgu_len]
  have htrc1_len : trc1.length = trc.length := List.length_set
  have htrc2_len : trc2.length = trc.length := by dsimp only [trc2]; split <;> simp [htrc1_len]
  have htrc_u_len : trc_u.length = trc.length := by simp [trc_u, htrc2_len]
  have hv_nm : v.toNat ∉ nodes.erase v.toNat := by
    have hnd := hs.1
    clear hs hs_u hu_eq hv_mem
    induction nodes with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      by_cases hav : a = v.toNat
      · subst hav; simpa using hnd.1
      · rw [List.erase_cons_tail (by simp [hav]), List.mem_cons]
        rintro (rfl | hm'); exact hav rfl; exact ih hnd.2 hm'
  have happ := sweepSchedList_append_new hcv hgu1_len (by omega : 2 * cv ≤ trc_u.length)
    hs_u hv hv_nm
  have htrc_eq :
      let trc3_u := if last = 0xFFFFFFFF#32 then trc_u else trc_u.set (cv + last.toNat) v
      (trc3_u.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32 = trc4 := by
    intro trc3_u
    have htrc3_u_len : trc3_u.length = trc.length := by
      dsimp only [trc3_u]; split <;> simp [htrc_u_len]
    have htrc3_len : trc3.length = trc.length := by
      dsimp only [trc3]; split <;> simp [htrc2_len]
    apply List.ext_getElem
    · dsimp only [trc4]; simp [htrc3_u_len, htrc3_len]
    · intro i hi1 hi2
      by_cases hi_nv : i = cv + v.toNat
      · subst hi_nv
        have hlen_l : ((trc3_u.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32)[cv + v.toNat]'hi1
            = 0xFFFFFFFF#32 :=
          List.getElem_set_self (by simp [htrc3_u_len]; omega)
        have hlen_r : trc4[cv + v.toNat]'hi2 = 0xFFFFFFFF#32 :=
          List.getElem_set_self (by simp [htrc3_len]; omega)
        exact hlen_l.trans hlen_r.symm
      · by_cases hi_v : i = v.toNat
        · subst hi_v
          have hl : ((trc3_u.set v.toNat last).set (cv + v.toNat) 0xFFFFFFFF#32)[v.toNat]'hi1 =
              last := by
            rw [List.getElem_set_ne (by omega),
              List.getElem_set_self (by simp [htrc3_u_len]; omega)]
          have hr : trc4[v.toNat]'hi2 = last := by
            dsimp only [trc4]
            rw [List.getElem_set_ne (by omega),
              List.getElem_set_self (by simp [htrc3_len]; omega)]
          exact hl.trans hr.symm
        · dsimp only [trc4]
          rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v),
            List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
          dsimp only [trc3_u, trc3]
          split
          · dsimp only [trc_u]
            rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
          · by_cases hi_l : i = cv + last.toNat
            · subst hi_l
              rw [List.getElem_set_self, List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hi_l), List.getElem_set_ne (Ne.symm hi_l)]
              dsimp only [trc_u]
              rw [List.getElem_set_ne (Ne.symm hi_nv), List.getElem_set_ne (Ne.symm hi_v)]
  dsimp only at htrc_eq
  rw [← htrc_eq]
  exact happ

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
