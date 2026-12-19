/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryWasm
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Vibesat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules

/-!
# Vibesat Wasm-Level Same-Placement Canonicalization & Recombination
(`Vibesat.DetReloc.BoundaryCanon`)

Provides helpers for `Vibesat.DetReloc.Boundary`:
- `bytesInt64V`, `zero_wasm_loop_zeros_wp` (exact `List.replicate 16384 0` postcondition),
- `vibesat_wasmMemInv_recombine`, and
- `same_placement_wasm_scalar_eq`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

/-! ## 0. Byte, Loop, & Kissat-in-Vibesat Init Helpers -/

private theorem false_ne_true {b : Bool} (hb : b = false) (ht : b = true) : False := by
  rw [hb] at ht; cases ht

private theorem bv64_toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem nat_lt_of_add_lt {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem nat_add_lt_of_le {a b c d : Nat} (h : a + c < d) (hbc : b ≤ c) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hbc a) h

private theorem nat_sub_lt_of_lt {a b c : Nat} (h : a < c) : a - b < c :=
  Nat.lt_of_le_of_lt (Nat.sub_le a b) h

private theorem nat_add_sub_lt {a b c d : Nat} (h : a + c < d) (hbc : b ≤ c) :
    a + b + (c - b) < d := by
  rw [Nat.add_assoc, Nat.add_sub_of_le hbc]; exact h

private theorem bv64_add_ofNat_toNat {p : BitVec 64} {k : Nat} (h : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, bv64_toNat_ofNat (nat_lt_of_add_lt h), Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat_sub_lt {p : BitVec 64} {k n : Nat}
    (hfit : p.toNat + n < 2 ^ 64) (hkn : k ≤ n) :
    (p + BitVec.ofNat 64 k).toNat + (n - k) < 2 ^ 64 := by
  rw [bv64_add_ofNat_toNat (nat_add_lt_of_le hfit hkn)]
  exact nat_add_sub_lt hfit hkn

private theorem nat_sub_split {a b c : Nat} (h : b + c ≤ a) : c + (a - (b + c)) = a - b := by
  rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' h)]

private theorem mod8_of_mod64 {n : Nat} (h : n % 64 = 0) : n % 8 = 0 := by
  rw [← Nat.mod_mod_of_dvd n (by decide : 8 ∣ 64), h]

private theorem disjointBytes_shrink_right {a b : BitVec 64} {na nb len : Nat}
    (hdj : DisjointBytes a na b nb) (hlen : len ≤ nb) : DisjointBytes a na b len := by
  rcases hdj with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (Nat.eq_zero_of_le_zero (Nat.le_trans hlen (Nat.le_of_eq h))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (Nat.le_trans (Nat.add_le_add_left hlen b.toNat) h)))

private theorem disjointBytes_sub_right {a b : BitVec 64} {na nb off len : Nat}
    (hdj : DisjointBytes a na b nb) (hfit : b.toNat + nb < 2 ^ 64) (hsub : off + len ≤ nb) :
    DisjointBytes a na (b + BitVec.ofNat 64 off) len := by
  have hb := bv64_add_ofNat_toNat
    (nat_add_lt_of_le hfit (Nat.le_trans (Nat.le_add_right off len) hsub))
  rcases hdj with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left len off) (h ▸ hsub))))
  · exact .inr (.inr (.inl (Nat.le_trans h (hb ▸ Nat.le_add_right b.toNat off))))
  · exact .inr (.inr (.inr (by
      rw [hb, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hsub b.toNat) h)))

private theorem vibesatWasmBytes_le_vmBase {wlen : Nat} (h : 1048576 ≤ wlen) :
    vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
  have hvm := (vibesatVmBaseOff_bounds h).2.1
  have h63 : 63 ≤ wlen / 4 := Nat.le_trans (by decide) (Nat.div_le_div_right h)
  have hq : wlen / 4 ≤ wlen - 63 := Nat.le_sub_of_add_le <|
    Nat.le_trans (Nat.add_le_add_left h63 _) <|
    Nat.le_trans (Nat.le_of_eq (Nat.two_mul _).symm) <|
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (Nat.mul_div_le wlen 4)
  have h524 : 524288 ≤ wlen - 63 :=
    Nat.le_sub_of_add_le (Nat.le_trans (by decide : 524288 + 63 ≤ 1048576) h)
  dsimp only [vibesatWasmBytes]
  exact Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans (Nat.max_le.mpr ⟨h524, Nat.le_trans (Nat.div_mul_le_self _ 65536) hq⟩) hvm)

private theorem vibesatWasmMemOff_add_bytes_le_vmBase {wlen : Nat} (h : 1048576 ≤ wlen) :
    vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen :=
  Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ 16) _)
    (Nat.le_of_eq (Nat.sub_add_cancel (vibesatWasmBytes_le_vmBase h)))

private theorem vibesat_solve_bytes_wasm_pre_checks {inPtr workPtr fuel : BitVec 64} {n ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr n ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64) :
    decide (fuel = (0 : BitVec 64)) = false ∧
    decide (inPtr = (0 : BitVec 64)) = false ∧
    decide (workPtr = (0 : BitVec 64)) = false ∧
    ((~~~(0 : BitVec 64) - inPtr).ult (BitVec.ofNat 64 n)) = false ∧
    ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 ka)) = false ∧
    (8 - (workPtr &&& 7)) &&& 7 = 0 ∧
    (BitVec.ofNat 64 ka).ult (((8 - (workPtr &&& 7)) &&& 7) + 3456) = false := by
  have hpad0 : (8 - (workPtr &&& 7)) &&& 7 = 0 := bv64_mod8_0 (mod8_of_mod64 hbuf.workAlign64)
  refine ⟨decide_eq_false hfl0, decide_eq_false hbuf.1, decide_eq_false hbuf.2.1,
    bv64_ugt_sub_allOnes_false inPtr _
      (by rw [bv64_toNat_ofNat (nat_lt_of_add_lt hbuf.in_fit)]; exact hbuf.in_fit),
    bv64_ugt_sub_allOnes_false workPtr _
      (by rw [bv64_toNat_ofNat (nat_lt_of_add_lt hbuf.work_fit)]; exact hbuf.work_fit),
    hpad0, ?_⟩
  rw [hpad0]
  exact bv64_ult_const_false (nat_lt_of_add_lt hbuf.work_fit) (by decide : 3456 < 2 ^ 64) hka

public def bytesInt64V (xs : List (BitVec 64)) : List UInt8 :=
  xs.flatMap fun v => Int.toBytes 8 v.toInt

public theorem bytesInt64V_length (xs : List (BitVec 64)) :
    (bytesInt64V xs).length = 8 * xs.length := by
  induction xs with
  | nil => simp [bytesInt64V]
  | cons x xs ih =>
    simp only [bytesInt64V, List.flatMap_cons, List.length_append, Int.toBytes_length] at ih ⊢
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem array64_eq_bytesInt64V (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytesInt64V xs).At a) := by
  induction xs generalizing a with
  | nil => rw [array64_isArray.nil, bytesInt64V, List.flatMap_nil, eq_nil_At]
  | cons x xs ih =>
    have hl := bytesInt64V_length xs
    have h' : 8 * xs.length + 8 ≤ 2 ^ 64 := Nat.mul_succ 8 xs.length ▸ h
    rw [array64_isArray.cons, bytesInt64V, List.flatMap_cons,
      ih _ (Nat.le_trans (Nat.le_add_right _ 8) h')]
    change Eq ((Int.toBytes 8 x.toInt).At a) ⋆ Eq ((bytesInt64V xs).At (a + 8#64)) =
      Eq ((Int.toBytes 8 x.toInt ++ bytesInt64V xs).At a)
    rw [Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length, hl, Nat.add_comm]; exact h'),
      Int.toBytes_length]

public theorem zero_wasm_loop_zeros_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region base 16384 ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (bytes base (List.replicate 16384 0) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .imm 2048, ())) fun cnd =>
          .jnz (.var cnd.fst)
            (.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun off =>
              .let_ (op2 (.add i64) (.var base) (.var off.fst)) fun addr =>
                .store (t := i64) (.imm 0) (.var addr.fst)
                  (.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun nxt =>
                    .jump Jlp.fst (.var nxt.fst, ())))
            k) .nil)
        (fun Jlp => .jump Jlp.fst (.imm 0, ()))) m := by
  have hm0_ex : ∃ xs0 : List (BitVec 64), xs0.length = 2048 ∧ (array64 base xs0 ⋆ R) m := by
    have hm1 := sep_mono (fun _ hr => region_to_array64 2048 (by decide) hr) hm
    simp only [sep_ex_l, sep_pure_l] at hm1; exact hm1
  obtain ⟨xs0, hlen0, hm0⟩ := hm0_ex
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => 2048 - i.toNat)
    (fun i m' => i.toNat ≤ 2048 ∧ ∃ xs : List (BitVec 64), xs.length = 2048 ∧
      (∀ j < i.toNat, xs[j]? = some 0#64) ∧ (array64 base xs ⋆ R) m')
    (fun J hJ => hJ 0#64 m ⟨by decide, xs0, hlen0, fun _ h => (by cases h), hm0⟩)
    (fun J i m' ⟨hi, xs, hxlen, hprev, hmx⟩ ih => ?_)
  refine ⟨fun hlt_b => ?_, fun hge_b => ?_⟩
  · have hlt_n : i.toNat < 2048 := decide_eq_true_eq.mp hlt_b
    have hi_lt : i.toNat < xs.length := hxlen.symm ▸ hlt_n
    have hmul : (i * (8 : BitVec 64)) = BitVec.ofNat 64 (8 * i.toNat) :=
      LeanQbe.T.DetGrind.bv64_mul8_eq_ofNat
    obtain ⟨hst, hmx'⟩ := store_array64 0#64 hi_lt hmx
    have hi1_nat : (i + 1#64).toNat = i.toNat + 1 :=
      bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt hlt_n (by decide : 2048 < 2 ^ 64))
    have hi1_le : (i + 1#64).toNat ≤ 2048 := hi1_nat.symm ▸ hlt_n
    have hlt_m : 2048 - (i + 1#64).toNat < 2048 - i.toNat := by
      rw [hi1_nat]; exact Nat.sub_lt_sub_left hlt_n (Nat.lt_succ_self _)
    refine ⟨by dsimp only [Arg.val, lift2]; rw [hmul]; exact hst, ?_⟩
    dsimp only [Arg.val, lift2]; rw [hmul]
    refine ih (i + 1#64) _ hlt_m ⟨hi1_le, xs.set i.toNat 0#64, by simp [hxlen], ?_, hmx'⟩
    intro j hj
    rw [hi1_nat] at hj
    have hj_le : j ≤ i.toNat := Nat.le_of_lt_succ hj
    by_cases hji : j = i.toNat
    · subst hji; rw [List.getElem?_set_self hi_lt]
    · have hjlt : j < i.toNat := Nat.lt_of_le_of_ne hj_le hji
      rw [LeanQbe.T.DetGrind.replicate_get?_set xs 0#64 hjlt hi_lt]
      exact hprev j hjlt
  · have hge' : 2048 ≤ i.toNat := Nat.not_lt.mp (decide_eq_false_iff_not.mp hge_b)
    have hi2048 : i.toNat = 2048 := Nat.le_antisymm hi hge'
    have hxs_eq : xs = List.replicate 2048 (0#64 : BitVec 64) := by
      apply List.ext_getElem?; intro j
      by_cases hj : j < 2048
      · simp only [List.getElem?_replicate, hj, ↓reduceIte]
        exact hprev j (hi2048 ▸ hj)
      · have hjge : 2048 ≤ j := Nat.not_lt.mp hj
        rw [List.getElem?_eq_none (hxlen.symm ▸ hjge),
          List.getElem?_eq_none (by rw [List.length_replicate]; exact hjge)]
    rw [hxs_eq] at hmx
    have hfit : 8 * (List.replicate 2048 (0#64 : BitVec 64)).length ≤ 2 ^ 64 := by
      rw [List.length_replicate]; decide
    have hunit : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
    have hzero_bytes : ∀ n, bytesInt64V (List.replicate n (0#64 : BitVec 64)) =
        List.replicate (8 * n) (0 : UInt8) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]; dsimp only [bytesInt64V] at ih ⊢
        rw [List.flatMap_cons, ih, hunit, Nat.mul_succ]; rfl
    have harr : array64 base (List.replicate 2048 0#64) =
        bytes base (List.replicate 16384 0) := by
      rw [array64_eq_bytesInt64V base _ hfit, hzero_bytes 2048]; rfl
    rw [harr] at hmx
    exact hk m' hmx

private theorem canonWorkInit_take_2304_v (ρ : Placement) (w : List UInt8) :
    (canonWorkInit ρ w).take 2304 = w.take 2304 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < 2304
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    refine canonWorkInit_scalar ρ w ?_
    unfold isKissatScalarOff
    have hnot : (2304 ≤ i && i < 3456) = false := by
      rw [Bool.and_eq_false_iff]; exact .inl (decide_eq_false (Nat.not_le_of_lt hi))
    simp [hnot]
  · have hge : 2304 ≤ i := Nat.not_lt.mp hi
    rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le 2304 _) hge),
      List.getElem?_eq_none (Nat.le_trans (List.length_take_le 2304 _) hge)]

private theorem bytes_append_sep_any {b1 : BitVec 64} {xs ys : List UInt8} {n : Nat}
    (hxs : xs.length = n) (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes b1 (xs ++ ys) = (bytes b1 xs ⋆ bytes (b1 + BitVec.ofNat 64 n) ys) := by
  have hs := Mem.At_append_sep xs ys b1 hfit
  change Eq ((xs ++ ys).At b1) = (Eq (xs.At b1) ⋆ Eq (ys.At (b1 + BitVec.ofNat 64 n)))
  rw [← hxs]; exact hs

private theorem split_work_prefix_v {inPtr workPtr : BitVec 64} {cnfBytes w pre suf : List UInt8}
    {wlen k : Nat} (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hwl : w.length = wlen) (hp_l : pre.length = k) (hwp : w.take k = pre) (hws : w.drop k = suf) :
    (cnfBytes.At inPtr).union (w.At workPtr) =
      ((cnfBytes.At inPtr).union (pre.At workPtr)).union (suf.At (workPtr + BitVec.ofNat 64 k)) ∧
    ((cnfBytes.At inPtr).union (pre.At workPtr)).inter (suf.At (workPtr + BitVec.ofNat 64 k)) =
      ∅ := by
  have happ : pre ++ suf = w := by simpa [hwp, hws] using List.take_append_drop k w
  have htl : pre.length + suf.length = w.length := by rw [← happ, List.length_append]
  have hw_sep : bytes workPtr w =
      (bytes workPtr pre ⋆ bytes (workPtr + BitVec.ofNat 64 k) suf) := by
    rw [← happ]
    exact bytes_append_sep_any hp_l (by rw [htl, hwl]; exact Nat.le_of_lt (nat_lt_of_add_lt hfit_w))
  have hdj_cw : (cnfBytes.At inPtr).inter (w.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (hwl ▸ hfit_w) (hwl ▸ hdj)
  have hm_w : (bytes inPtr cnfBytes ⋆
      (bytes workPtr pre ⋆ bytes (workPtr + BitVec.ofNat 64 k) suf))
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
    rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_re : ((bytes inPtr cnfBytes ⋆ bytes workPtr pre) ⋆
      bytes (workPtr + BitVec.ofNat 64 k) suf)
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by rw [sep_assoc]; exact hm_w
  rcases sep_iff.mp hm_re with ⟨ma, _, hu, hdj_ab, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rw [← hu_a] at hu hdj_ab; exact ⟨hu.symm, hdj_ab⟩

private theorem split_work_ext_v {inPtr workPtr : BitVec 64} {cnfBytes w ext tail : List UInt8}
    {wlen : Nat} (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hwl : w.length = wlen) (he_l : ext.length = 2304)
    (hwe : w.take 2304 = ext) (hwt : w.drop 2304 = tail) :
    (cnfBytes.At inPtr).union (w.At workPtr) =
      ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).union (ext.At workPtr) ∧
    ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).inter (ext.At workPtr) = ∅ := by
  have happ : ext ++ tail = w := by simpa [hwe, hwt] using List.take_append_drop 2304 w
  have htl : ext.length + tail.length = w.length := by rw [← happ, List.length_append]
  have hw_sep : bytes workPtr w = (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail) := by
    rw [← happ]; exact bytes_append_sep_mem he_l rfl (by rw [htl, hwl]; exact hfit_w)
  have hdj_cw : (cnfBytes.At inPtr).inter (w.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (hwl ▸ hfit_w) (hwl ▸ hdj)
  have hm_w : (bytes inPtr cnfBytes ⋆ (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail))
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
    rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_re : ((bytes inPtr cnfBytes ⋆ bytes (workPtr + 2304#64) tail) ⋆ bytes workPtr ext)
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
    rw [sep_comm (bytes workPtr ext), ← sep_assoc] at hm_w; exact hm_w
  rcases sep_iff.mp hm_re with ⟨ma, _, hu, hdj_ab, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rw [← hu_a] at hu hdj_ab; exact ⟨hu.symm, hdj_ab⟩

public theorem wp_jnz_var1_false_iff_v {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {b : Bool} {t e : Expr Val Cont rs} {m : Mem 64} (hb : b = false) :
    wp Γ Q X (.jnz (Arg.var (b, ()).fst) t e) m ↔ wp Γ Q X e m := by
  rw [wp_jnz]; subst hb; simp

private theorem run_initState_of_initStateImpl_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m_in m_out : Mem 64} {r_is : Bool} {f_isi : Nat}
    (hisi : interpFn kissatModule f_isi fnInitStateImpl
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out) :
    ∃ f_is, interpFn kissatModule f_is fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out := by
  have hwp_is : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_body
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in
      (fun r m' => r = (r_is, ()) ∧ m' = m_out) (fun _ _ _ _ => False) :=
    ⟨_, _, runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
      fnMem_initStateImpl' hisi ⟨rfl, rfl⟩, fun _ _ ⟨hr, hm⟩ => ⟨hr, hm⟩, fun _ _ _ _ h => h⟩
  obtain ⟨f_is, r_out, m_out', hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitState_mem hwp_is
  rw [hok_out.1, hok_out.2] at hrun_out; exact ⟨f_is, hrun_out⟩

private theorem initWorkspace_step_of_initState_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    {m_in m_out : Mem 64} {r_is : Bool}
    (hris : ∃ f_is, interpFn kissatModule f_is fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out) :
    (r_is = false → ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m_in = .ok (0#64, ()) m_out) ∧
    (r_is = true → ∀ m_pt,
      (∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ()) m_out =
        .ok () m_pt) →
      ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
        m_in = .ok (workPtr + 2304#64, ()) m_pt) := by
  have hfit_w := hbuf.work_fit
  have hwlt : wlen < 2 ^ 64 := nat_lt_of_add_lt hfit_w
  have h2304 : 2304 ≤ wlen := Nat.le_trans (by decide : 2304 ≤ 3456) hw3456
  have hlt_av' : (BitVec.ofNat 64 wlen).ult 3456 = false :=
    bv64_ult_const_false hwlt (by decide : 3456 < 2 ^ 64) hw3456
  have hlt_ov' : ((18446744073709551615 : BitVec 64) - BitVec.ofNat 64 wlen).ult workPtr =
      false :=
    bv64_ult_sub_allOnes_false (BitVec.ofNat 64 wlen) workPtr
      (by rw [bv64_toNat_ofNat hwlt, Nat.add_comm]; exact hfit_w)
  have hsub_av : BitVec.ofNat 64 wlen - (2304 : BitVec 64) = BitVec.ofNat 64 (wlen - 2304) := by
    apply BitVec.eq_of_toNat_eq
    have h2304_n : (2304 : BitVec 64).toNat = 2304 := by decide
    have h2304le : (2304 : BitVec 64) ≤ BitVec.ofNat 64 wlen := by
      rw [BitVec.le_def, h2304_n, bv64_toNat_ofNat hwlt]; exact h2304
    rw [BitVec.toNat_sub_of_le h2304le, h2304_n, bv64_toNat_ofNat hwlt,
      bv64_toNat_ofNat (nat_sub_lt_of_lt hwlt)]
  rcases hris with ⟨f_is, hris⟩
  let hdr_addr := workPtr + 2304#64
  have hrun_iw : ∀ (r_ret : BitVec 64) (m_ret : Mem 64),
      (if r_is then ∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (hdr_addr, ()) m_out =
        .ok () m_ret ∧ r_ret = hdr_addr else r_ret = 0#64 ∧ m_ret = m_out) →
      ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
        m_in = .ok (r_ret, ()) m_ret := by
    intro r_ret m_ret hpost
    have hwp_iw : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
        Src.Internal.kissat_init_workspace_body
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wlen, fuel, ()) m_in
        (fun (r : Tup Val [i64]) m' => r = (r_ret, PUnit.unit) ∧ m' = m_ret)
        (fun _ _ _ _ => False) := by
      refine ⟨fun h => (false_ne_true hlt_av' h).elim, fun _ =>
        ⟨fun h => (false_ne_true hlt_ov' h).elim, fun _ =>
          ⟨fun r m' => r = (r_is, ()) ∧ m' = m_out, fun _ _ _ _ => False,
            ?_, ?_, fun _ _ _ _ h => h⟩⟩⟩
      · dsimp only [vals, Arg.val, lift2]; rw [hsub_av]
        exact runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
          fnInitState_mem hris ⟨rfl, rfl⟩
      · rintro r m' ⟨rfl, rfl⟩
        cases r_is
        · rcases hpost with ⟨rfl, rfl⟩; exact ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
        · rcases hpost with ⟨f_ti, hti, rfl⟩
          exact ⟨fun _ => ⟨fun r' m'' => r' = () ∧ m'' = m_ret, fun _ _ _ _ => False,
              runEnv_call_intro (P := fun r' m'' => r' = () ∧ m'' = m_ret)
                fnMem_tiers0 hti ⟨rfl, rfl⟩,
              fun _ _ ⟨_, hm⟩ => ⟨rfl, hm⟩, fun _ _ _ _ h => h⟩,
            fun h => by cases h⟩
    obtain ⟨f_iw, _, _, hiw_run, hok⟩ :=
      interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
    rw [hok.1, hok.2] at hiw_run; exact ⟨f_iw, hiw_run⟩
  exact ⟨fun hf => hrun_iw 0#64 m_out (by rw [hf]; exact ⟨rfl, rfl⟩),
    fun ht m_pt ⟨f_ti, hti⟩ => hrun_iw hdr_addr m_pt (by rw [ht]; exact ⟨f_ti, hti, rfl⟩)⟩

private theorem run_tiers_init_of_hdr_v
    {workPtr : BitVec 64} {hd : FullHdr} {ext : List UInt8} {m_ext m_rest : Mem 64}
    (he_len : ext.length = 2304) (hm_ext : Eq (ext.At workPtr) m_ext)
    (hm_full : (Eq (hd.At (workPtr + 2304#64)) ⋆ Eq m_rest)
      ((hd.At (workPtr + 2304#64)).union m_rest))
    (hdj_e : ((hd.At (workPtr + 2304#64)).union m_rest).inter m_ext = ∅) :
    ∃ m_pt,
      (∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ())
        (((hd.At (workPtr + 2304#64)).union m_rest).union m_ext) = .ok () m_pt) ∧
      (Eq (hd.At (workPtr + 2304#64)) ⋆
        Eq ((bytesInt64V (Spec.Tiers.m6InitExt hd.switched)).At workPtr) ⋆
        Eq m_rest) m_pt := by
  let hdr_addr := workPtr + 2304#64
  have heq_base : hdr_addr - 2304#64 = workPtr := BitVec.add_sub_cancel workPtr 2304#64
  have hext_arr : ∃ ew : List (BitVec 64), ew.length = 288 ∧ array64 workPtr ew m_ext :=
    region_to_array64 288 (by decide) ⟨ext, he_len, hm_ext.symm⟩
  obtain ⟨ew, hew_len, hew⟩ := hext_arr
  have hsep_in : (Eq (hd.At hdr_addr) ⋆ array64 (hdr_addr - 2304#64) ew ⋆ Eq m_rest)
      (((hd.At hdr_addr).union m_rest).union m_ext) := by
    rw [heq_base]
    have hs1 : ((Eq (hd.At hdr_addr) ⋆ Eq m_rest) ⋆ array64 workPtr ew)
        (((hd.At hdr_addr).union m_rest).union m_ext) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_e, hm_full, hew⟩
    fperm hs1
  let rf : Mem 64 → Prop :=
    bytes hdr_addr ((Spec.FullHdr.toBytes hd).take 560) ⋆
    bytes (hdr_addr + 568#64) ((Spec.FullHdr.toBytes hd).drop 568) ⋆ Eq m_rest
  have hwm : (wmMem false hdr_addr hd.switched ew ⋆ rf)
      (((hd.At hdr_addr).union m_rest).union m_ext) :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr ew (Eq m_rest)) _).mp hsep_in
  have hwp_ti : fullEnv "kissat_tiers_init" [i64] [] (hdr_addr, ())
      (((hd.At hdr_addr).union m_rest).union m_ext)
      (fun _ m' => (wmMem false hdr_addr hd.switched
        (Spec.Tiers.m6InitExt hd.switched) ⋆ rf) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_tiers_init _ _ _ _ ⟨hd.switched, ew, rf, hew_len, hwm, fun m' hm' => hm'⟩
  obtain ⟨hm'_ti, f_ti, hrun_ti⟩ := detOutcome_spec full_moduleOk rfl fnMem_tiers0 hwp_ti
  have hback : (Eq (hd.At hdr_addr) ⋆
      array64 (hdr_addr - 2304#64) (Spec.Tiers.m6InitExt hd.switched) ⋆ Eq m_rest)
      (detOutcome kissatModule Src.Tiers.fns[0] (hdr_addr, ())
        (((hd.At hdr_addr).union m_rest).union m_ext)).2 :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr
      (Spec.Tiers.m6InitExt hd.switched) (Eq m_rest)) _).mpr hm'_ti
  rw [heq_base] at hback
  have hlen_m6 : 8 * (Spec.Tiers.m6InitExt hd.switched).length ≤ 2 ^ 64 := by
    have hl : (Spec.Tiers.m6InitExt hd.switched).length = 288 :=
      Proofs.Tiers.m6InitExt_len hd.switched
    rw [hl]; decide
  rw [array64_eq_bytesInt64V workPtr _ hlen_m6] at hback
  exact ⟨_, ⟨f_ti, hrun_ti⟩, hback⟩

private theorem same_placement_true_iw_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    {m_in₁ m_in₂ mTail₁' : Mem 64} {f_is1 f_is2 : Nat}
    (his1 : interpFn kissatModule f_is1 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ())
      ((cnfBytes.At inPtr).union (((wInit.drop 2304).take 1152 ++ wInit.drop 3456).At
        (workPtr + 2304#64))) = .ok (true, ()) mTail₁')
    (his1_f : interpFn kissatModule f_is1 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ()) m_in₁ =
      .ok (true, ()) (mTail₁'.union ((wInit.take 2304).At workPtr)))
    (his2_f : interpFn kissatModule f_is2 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ()) m_in₂ =
      .ok (true, ()) (mTail₁'.union ((wInit.take 2304).At workPtr)))
    (hdj_1 : mTail₁'.inter ((wInit.take 2304).At workPtr) = ∅) :
    ∃ m_pt,
      (∃ f_iw1, interpFn kissatModule f_iw1 fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m_in₁ =
        .ok (workPtr + 2304#64, ()) m_pt) ∧
      (∃ f_iw2, interpFn kissatModule f_iw2 fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m_in₂ =
        .ok (workPtr + 2304#64, ()) m_pt) := by
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have h2304 : 2304 ≤ wInit.length := Nat.le_trans (by decide : 2304 ≤ 3456) hw3456
  let ext := wInit.take 2304
  let hdr_addr := workPtr + 2304#64
  let bs1 := (wInit.drop 2304).take 1152
  let tail := wInit.drop 3456
  have he_len : ext.length = 2304 := List.length_take_of_le h2304
  have hbs1_len : bs1.length = 1152 := by
    dsimp only [bs1]
    rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hw3456)]
  have htail_len : tail.length = wInit.length - 3456 := List.length_drop
  have hhdr_fit : hdr_addr.toNat + (wInit.length - 2304) < 2 ^ 64 :=
    bv64_add_ofNat_sub_lt hfit_w h2304
  have hav_toNat : (BitVec.ofNat 64 (wInit.length - 2304)).toNat = wInit.length - 2304 :=
    bv64_toNat_ofNat (nat_sub_lt_of_lt (nat_lt_of_add_lt hfit_w))
  have hbt_len : (bs1 ++ tail).length = wInit.length - 2304 := by
    rw [List.length_append, hbs1_len, htail_len]; exact nat_sub_split hw3456
  have hdj_bt : (cnfBytes.At inPtr).inter ((bs1 ++ tail).At hdr_addr) = ∅ :=
    bytes_At_inter_empty hfit_c (hbt_len.symm ▸ hhdr_fit)
      (hbt_len.symm ▸ disjointBytes_sub_right hdj hfit_w (Nat.le_of_eq (Nat.add_sub_of_le h2304)))
  have hmTail_sep : (bytes inPtr cnfBytes ⋆
      region hdr_addr (BitVec.ofNat 64 (wInit.length - 2304)).toNat ⋆ emp)
      ((cnfBytes.At inPtr).union ((bs1 ++ tail).At hdr_addr)) := by
    rw [sep_emp, hav_toNat]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_bt, rfl, ⟨bs1 ++ tail, hbt_len, rfl⟩⟩
  let Q_is : Post [.bool] := fun ok m' =>
    if ok.1 then
      ∃ (hd : FullHdr)
        (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat
          hd.scratch_cap.toNat) (j : Nat) (rest : List UInt8),
        Spec.Internal.InitStateHdrOk hd hdr_addr (wInit.length - 2304) inPtr cnfBytes
          j rest fuel ∧
        (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a ⋆ emp) m'
    else True
  have hwp_is : fullEnv "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, hdr_addr,
        BitVec.ofNat 64 (wInit.length - 2304), fuel, ())
      ((cnfBytes.At inPtr).union ((bs1 ++ tail).At hdr_addr))
      Q_is (fun _ _ _ _ => False) :=
    fullEnv_has_init_state _ _ _ _
      ⟨cnfBytes, emp, rfl, hfit_c, (by rw [hav_toNat]; exact hhdr_fit),
        by rw [hav_toNat]; exact Nat.le_sub_of_add_le' hw3456, hmTail_sep,
        fun _ _ _ => by dsimp only [Q_is]; exact trivial,
        fun hd a j rest _ hsOk hm' => by
          dsimp only [Q_is]; rw [hav_toNat] at hsOk hm'; exact ⟨hd, a, j, rest, hsOk, hm'⟩⟩
  obtain ⟨hq_is, _, _⟩ := detOutcome_spec full_moduleOk rfl fnInitState_mem hwp_is
  rw [detOutcome_eq_of_interpFn his1] at hq_is
  have hq_t : ∃ (hd : FullHdr)
      (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
        hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat
        hd.scratch_cap.toNat) (j : Nat) (rest : List UInt8),
      Spec.Internal.InitStateHdrOk hd hdr_addr (wInit.length - 2304) inPtr cnfBytes
        j rest fuel ∧
      (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
        Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a ⋆ emp) mTail₁' := by
    simpa only [Q_is, ite_true] using hq_is
  obtain ⟨hd, a, _, _, _, hm_tail'⟩ := hq_t
  have hm_hd : (Eq (hd.At hdr_addr) ⋆
      (bytes inPtr cnfBytes ⋆ Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a))
      mTail₁' := by rw [sep_emp] at hm_tail'; fperm hm_tail'
  obtain ⟨m_rest, hm_rest_eq, hdj_rest, _⟩ := sep_eq_eq_l hm_hd
  have hm_split : (Eq (hd.At hdr_addr) ⋆ Eq m_rest) mTail₁' :=
    by rw [hm_rest_eq]; exact sep_iff.mpr ⟨_, _, rfl, hdj_rest, rfl, rfl⟩
  rw [hm_rest_eq] at hm_split hdj_1
  obtain ⟨m_pt, hti, _⟩ := run_tiers_init_of_hdr_v he_len rfl hm_split hdj_1
  rw [← hm_rest_eq] at hti
  exact ⟨m_pt,
    (initWorkspace_step_of_initState_v hbuf hw3456 ⟨f_is1, his1_f⟩).2 rfl _ hti,
    (initWorkspace_step_of_initState_v hbuf hw3456 ⟨f_is2, his2_f⟩).2 rfl _ hti⟩

private theorem vibesat_scalar_fail_sub2_eq
    {inPtr workPtr : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    {d' : KissatDimacs} {bs1' bs2' : List UInt8} {mTail₁' mTail₂' : Mem 64}
    (hbs1' : bs1'.length = 1152) (hbs2' : bs2'.length = 1152)
    (hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1'.drop (8 * q)).take 8 = (bs2'.drop (8 * q)).take 8)
    (hm1 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs1' 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs1' 4 140 true) ⋆
      Eq ((wInit.drop 3456).At (workPtr + 2304#64 + 1152#64))) mTail₁')
    (hm2 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs2' 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs2' 4 140 true) ⋆
      Eq ((wInit.drop 3456).At (workPtr + 2304#64 + 1152#64))) mTail₂') :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
    let ext := wInit.take 2304
    let m₁ := mTail₁'.union (ext.At workPtr)
    let m₂ := mTail₂'.union ((canonWorkInit ρ wInit |>.take 2304).At workPtr)
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) m₁ ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) m₂ ∧
      kissatScalarBytesEq wOut₁ wOut₂ := by
  intro ρ ext m₁ m₂
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have h2304 : 2304 ≤ wInit.length := Nat.le_trans (by decide : 2304 ≤ 3456) hw3456
  let hdr_addr := workPtr + 2304#64
  let tail := wInit.drop 3456
  have he_eq : (canonWorkInit ρ wInit).take 2304 = ext := canonWorkInit_take_2304_v ρ wInit
  have he_len : ext.length = 2304 := List.length_take_of_le h2304
  have htail_len : tail.length = wInit.length - 3456 := List.length_drop
  have hh_nat : hdr_addr.toNat = workPtr.toNat + 2304 :=
    bv64_add_ofNat_toNat (nat_add_lt_of_le hfit_w h2304)
  have hfit_h1152 : hdr_addr.toNat + 1152 < 2 ^ 64 := by
    rw [hh_nat, Nat.add_assoc]; exact nat_add_lt_of_le hfit_w hw3456
  have pack_hdr : ∀ {bs : List UInt8} {m : Mem 64},
      (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 true) ⋆
        Eq (tail.At (hdr_addr + 1152#64))) m →
      ∃ m_h, (Eq (d'.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 true)) m_h ∧
        (bytes inPtr cnfBytes ⋆ Eq m_h ⋆ Eq (tail.At (hdr_addr + 1152#64))) m := by
    intro bs m hm
    have hs := sep_pack_hdr_tail hm
    rcases sep_iff.mp hs with ⟨ma, mb, hu, hdj_ab, hma, hmb⟩
    refine ⟨ma, hma, ?_⟩
    have hm' : (Eq ma ⋆ (bytes inPtr cnfBytes ⋆ Eq (tail.At (hdr_addr + 1152#64)))) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj_ab, rfl, hmb⟩
    fperm! hm'
  obtain ⟨m_h1, hmh1_sep, hm1_re⟩ := pack_hdr hm1
  obtain ⟨m_h2, hmh2_sep, hm2_re⟩ := pack_hdr hm2
  have hfit_h1152_le : hdr_addr.toNat + 1152 ≤ 2 ^ 64 := Nat.le_of_lt hfit_h1152
  obtain ⟨hd1, _, hd1_non41, hm_hd1⟩ := fullHdr_of_dimacs_range hbs1' hfit_h1152_le hmh1_sep
  obtain ⟨hd2, _, hd2_non41, hm_hd2⟩ := fullHdr_of_dimacs_range hbs2' hfit_h1152_le hmh2_sep
  have hcombine : ∀ {hd : FullHdr} {m_tail m_h : Mem 64},
      Eq (hd.At hdr_addr) m_h →
      (bytes inPtr cnfBytes ⋆ Eq m_h ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_tail →
      (bytes inPtr cnfBytes ⋆ bytes workPtr (ext ++ hd.toBytes ++ tail))
        (m_tail.union (ext.At workPtr)) := by
    intro hd m_tail m_h hh hm_t
    have hhd_len : hd.toBytes.length = 1152 := FullHdr.toBytes_length hd
    have hm_h_eq : m_h = hd.toBytes.At hdr_addr := hh.symm
    have hm_t' : (bytes inPtr cnfBytes ⋆ bytes hdr_addr hd.toBytes ⋆
        bytes (hdr_addr + 1152#64) tail) m_tail := by rw [hm_h_eq] at hm_t; exact hm_t
    have he_fit : workPtr.toNat + ext.length < 2 ^ 64 := he_len.symm ▸ nat_add_lt_of_le hfit_w h2304
    have hdj_te : m_tail.inter (ext.At workPtr) = ∅ := by
      have hdj_cw : (cnfBytes.At inPtr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty hfit_c he_fit (he_len.symm ▸ disjointBytes_shrink_right hdj h2304)
      have hdj_he : ((hd.toBytes).At hdr_addr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty (hhd_len.symm ▸ hfit_h1152) he_fit
          (.inr (.inr (.inr (by rw [hh_nat, he_len]; exact Nat.le_refl _))))
      have htail_nat : (hdr_addr + 1152#64).toNat = workPtr.toNat + 3456 := by
        rw [bv64_add_ofNat_toNat hfit_h1152, hh_nat, Nat.add_assoc]
      have hdj_le : (tail.At (hdr_addr + 1152#64)).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty (by rw [htail_nat, htail_len]; exact nat_add_sub_lt hfit_w hw3456)
          he_fit (.inr (.inr (.inr (by
            rw [htail_nat, he_len]; exact Nat.add_le_add_left (by decide) _))))
      rw [eq_empty_iff_forall_not_mem]; intro a ha
      rw [inter_eq, mem_inter_iff] at ha
      rcases sep_iff.mp hm_t' with ⟨mab, mc, hu, _, hmab, hmc⟩
      rcases sep_iff.mp hmab with ⟨ma, mb, hu_ab, _, hma, hmb⟩
      rw [← hu, union_eq, mem_union_iff, ← hu_ab, union_eq, mem_union_iff] at ha
      rcases ha.1 with (ha_c | ha_b) | ha_l
      · exact eq_empty_iff_forall_not_mem.mp hdj_cw a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hma ▸ ha_c, ha.2⟩)
      · exact eq_empty_iff_forall_not_mem.mp hdj_he a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hmb ▸ ha_b, ha.2⟩)
      · exact eq_empty_iff_forall_not_mem.mp hdj_le a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hmc ▸ ha_l, ha.2⟩)
    have hm_all : ((bytes inPtr cnfBytes ⋆ bytes hdr_addr hd.toBytes ⋆
        bytes (hdr_addr + 1152#64) tail) ⋆ bytes workPtr ext) (m_tail.union (ext.At workPtr)) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_te, hm_t', rfl⟩
    have happ1 : bytes workPtr (ext ++ hd.toBytes) =
        (bytes workPtr ext ⋆ bytes hdr_addr hd.toBytes) :=
      bytes_append_sep_mem he_len rfl
        (by rw [he_len, hhd_len]; exact nat_add_lt_of_le hfit_w hw3456)
    have happ2 : bytes workPtr ((ext ++ hd.toBytes) ++ tail) =
        (bytes workPtr (ext ++ hd.toBytes) ⋆ bytes (hdr_addr + 1152#64) tail) := by
      have hsep := Mem.At_append_sep (ext ++ hd.toBytes) tail workPtr
        (by rw [List.length_append, he_len, hhd_len, htail_len, Nat.add_sub_of_le hw3456]
            exact Nat.le_of_lt (nat_lt_of_add_lt hfit_w))
      have ha_eq : workPtr + BitVec.ofNat 64 (ext ++ hd.toBytes).length = hdr_addr + 1152#64 := by
        rw [List.length_append, he_len, hhd_len]
        exact (LeanQbe.T.DetGrind.bv64_add_ofNat_assoc workPtr 2304 1152).symm
      rwa [ha_eq] at hsep
    have hm_re : (bytes inPtr cnfBytes ⋆ ((bytes workPtr ext ⋆ bytes hdr_addr hd.toBytes) ⋆
        bytes (hdr_addr + 1152#64) tail)) (m_tail.union (ext.At workPtr)) := fperm!% hm_all
    rw [← happ1, ← happ2] at hm_re; exact hm_re
  let wOut₁ := ext ++ hd1.toBytes ++ tail
  let wOut₂ := ext ++ hd2.toBytes ++ tail
  have hm1_out := hcombine hm_hd1 hm1_re
  have hm2_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) m₂ := by
    dsimp only [m₂]; rw [he_eq]; exact hcombine hm_hd2 hm2_re
  have hlen_w : ∀ hd : FullHdr, (ext ++ hd.toBytes ++ tail).length = wInit.length := fun hd => by
    rw [List.length_append, List.length_append, he_len, FullHdr.toBytes_length, htail_len,
      Nat.add_sub_of_le hw3456]
  have hehd : ∀ hd : FullHdr, (ext ++ hd.toBytes).length = 3456 := fun hd => by
    rw [List.length_append, he_len, FullHdr.toBytes_length]
  refine ⟨wOut₁, wOut₂, hlen_w hd1, hlen_w hd2, hm1_out, hm2_out,
    (hlen_w hd1).trans (hlen_w hd2).symm, fun off _ hsc => ?_⟩
  by_cases hlt2304 : off < 2304
  · dsimp only [wOut₁, wOut₂]
    have hlt3456 : off < 3456 := Nat.lt_trans hlt2304 (by decide)
    rw [List.getElem?_append_left ((hehd hd1).symm ▸ hlt3456),
      List.getElem?_append_left (he_len.symm ▸ hlt2304),
      List.getElem?_append_left ((hehd hd2).symm ▸ hlt3456),
      List.getElem?_append_left (he_len.symm ▸ hlt2304)]
  · by_cases hlt3456 : off < 3456
    · have hge2304 : 2304 ≤ off := Nat.not_lt.mp hlt2304
      let q := (off - 2304) / 8; let k := (off - 2304) % 8
      have hqk : 8 * q + k = off - 2304 := Nat.div_add_mod (off - 2304) 8
      have hq144 : q < 144 :=
        Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add hge2304 hlt3456)
      have hk8 : k < 8 := Nat.mod_lt _ (by decide)
      have hnot41 : q ∉ fullHdrDataPtrQs := by
        intro hm41
        have hc : kissatHdrPtrSlots.contains q = true := by
          rw [List.contains_iff_mem, show kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs by decide]
          exact List.mem_cons_of_mem _ hm41
        have hsc' : (!kissatHdrPtrSlots.contains q) = true := by
          simpa [isKissatScalarOff, hge2304, hlt3456] using hsc
        rw [hc] at hsc'; cases hsc'
      have hslice_hd : (hd1.toBytes.drop (8 * q)).take 8 = (hd2.toBytes.drop (8 * q)).take 8 := by
        rw [hd1_non41 q hq144 hnot41, hd2_non41 q hq144 hnot41]
        by_cases hq4 : q < 4
        · simp only [hq4, ↓reduceIte]
        · simp only [hq4, ↓reduceIte]
          exact hscal_bs q (Nat.not_lt.mp hq4) hq144 hnot41
      have hget : ∀ hd : FullHdr,
          (ext ++ hd.toBytes ++ tail)[off]? = ((hd.toBytes.drop (8 * q)).take 8)[k]? := fun hd => by
        rw [List.getElem?_append_left ((hehd hd).symm ▸ hlt3456),
          List.getElem?_append_right (he_len.symm ▸ hge2304), he_len,
          List.getElem?_take_of_lt hk8, List.getElem?_drop, hqk]
      dsimp only [wOut₁, wOut₂]; rw [hget hd1, hget hd2, hslice_hd]
    · have hge3456 : 3456 ≤ off := Nat.not_lt.mp hlt3456
      dsimp only [wOut₁, wOut₂]
      rw [List.getElem?_append_right ((hehd hd1).symm ▸ hge3456),
        List.getElem?_append_right ((hehd hd2).symm ▸ hge3456), hehd hd1, hehd hd2]

/-! ## 1. `vibesat_solve_bytes_wasm` Same-Placement Canonicalization & Carving Step -/

private theorem mem_kissat40_of_internal {f : Fn} (h : f ∈ Src.Internal.fns) :
    f ∈ kissat40Fns := by
  dsimp only [kissat40Fns]; iterate 29 apply List.mem_append_left
  exact List.mem_append_right _ h

private theorem fnInitWorkspace_mem_kissat40 : fnInitWorkspace ∈ kissat40Fns :=
  mem_kissat40_of_internal (show Src.Internal.fns[11] ∈ Src.Internal.fns from List.getElem_mem _)

private theorem fnMem_initWorkspace_v {topoMod : Module} :
    fnInitWorkspace ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat fnInitWorkspace_mem_kissat40

public theorem fnMem_parseHeader_v {topoMod : Module} :
    Src.Dimacs.fns[5] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by
    dsimp only [kissat40Fns]; iterate 38 apply List.mem_append_left
    exact List.mem_append_right _ (List.getElem_mem _))

public theorem fnMem_fixedBytes_v {topoMod : Module} :
    Src.Internal.fns[10] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (mem_kissat40_of_internal (List.getElem_mem _))

private theorem vibesat_solve_bytes_wasm_wp_intro {Γ : Env}
    {inPtr workPtr fuel vmCtx : BitVec 64} {n ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr n ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64)
    {m m_iw : Mem 64}
    (hcall : Γ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      (inPtr, inPtr + BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m_iw) (fun _ _ _ _ => False)) :
    Func.wp Γ vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m_iw) (fun _ _ _ _ => False) := by
  obtain ⟨hfl, hcb, hwb, hc_ov, hw_ov, hpad0, hlt_a⟩ :=
    vibesat_solve_bytes_wasm_pre_checks hbuf hka hfl0
  refine ⟨fun h => (false_ne_true hfl h).elim, fun _ =>
    ⟨fun h => (false_ne_true hcb h).elim, fun _ =>
    ⟨fun h => (false_ne_true hwb h).elim, fun _ =>
    ⟨fun h => (false_ne_true hc_ov h).elim, fun _ =>
    ⟨fun h => (false_ne_true hw_ov h).elim, fun _ =>
    ⟨fun h => (false_ne_true hlt_a h).elim, fun _ =>
      ⟨fun r m' => r = (0#64, ()) ∧ m' = m_iw, fun _ _ _ _ => False,
        ?_, ?_, fun _ _ _ _ h => h⟩⟩⟩⟩⟩⟩⟩
  · dsimp only [vals, Arg.val, lift2]
    rw [hpad0, show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero _,
      show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _]
    exact hcall
  · rintro ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩
    injection hr with hr'; subst hr'; subst hm'
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩

private theorem vibesat_solve_bytes_wasm_iw0_eq {topoMod : Module}
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length ka) (hka : 3456 ≤ ka)
    (hfl0 : fuel ≠ 0#64) {m m_iw : Mem 64} {f_iw : Nat}
    (hiw : interpFn kissatModule f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m =
      .ok (0#64, ()) m_iw) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m =
      ((0#64, ()), m_iw) := by
  have hiw_v := interpFn_kissat40_to_vibesat hnd fnInitWorkspace_mem_kissat40 hiw
  have hwp := vibesat_solve_bytes_wasm_wp_intro (vmCtx := vmCtx) hbuf hka hfl0
    (runEnv_vibesat_call_intro (P := fun r m' => r = (0#64, ()) ∧ m' = m_iw)
      (X := fun _ _ _ _ => False) hModOk.nodup fnMem_initWorkspace_v hiw_v ⟨rfl, rfl⟩)
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

private theorem runEnv_vibesat_call_extract {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64}
    {P : Post fn.rs} {X : XPost} {f0 : Nat} {r0 : Tup Val fn.rs} {m0 : Mem 64}
    (hdet0 : interpFn M f0 fn args m = .ok r0 m0)
    (hcall : (Env.ofModule M (runEnv M)) fn.name fn.as fn.rs args m P X) : P r0 m0 := by
  rcases hcall with ⟨_, fn1, f1, res1, hlu, hrun1, hnot, hp⟩
  rw [lookupFn_of_mem hnd hfn, Option.some.injEq] at hlu; subst hlu
  change interpFn M f1 fn args m = res1 at hrun1
  have h1 := interpFn_mono (Nat.le_max_left f0 f1) (by rw [hdet0]; intro h; cases h)
  have h2 := interpFn_mono (Nat.le_max_right f0 f1) (by rw [hrun1]; exact hnot)
  rw [hdet0] at h1; rw [hrun1] at h2
  have heq : res1 = .ok r0 m0 := h2.symm.trans h1
  rw [heq] at hp; exact hp

private theorem vibesat_solve_bytes_wasm_wp_transfer {Γ : Env}
    {inPtr workPtr fuel vmCtx : BitVec 64} {n ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr n ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64)
    {m₁ m₂ : Mem 64} {P : Post [i64]} {X : XPost}
    (h2 : Func.wp Γ vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂ P X)
    (htransfer : ∀ P_iw X_iw,
      Γ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
        (inPtr, inPtr + BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₂ P_iw X_iw →
      Γ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
        (inPtr, inPtr + BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₁ P_iw X_iw) :
    Func.wp Γ vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 n, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁ P X := by
  obtain ⟨hfl, hcb, hwb, hc_ov, hw_ov, hpad0, hlt_a⟩ :=
    vibesat_solve_bytes_wasm_pre_checks hbuf hka hfl0
  rcases ((((((h2.2 hfl).2 hcb).2 hwb).2 hc_ov).2 hw_ov).2 hlt_a) with
    ⟨P_iw, X_iw, hcall_iw, hcont_iw, hxc_iw⟩
  refine ⟨fun h => (false_ne_true hfl h).elim, fun _ =>
    ⟨fun h => (false_ne_true hcb h).elim, fun _ =>
    ⟨fun h => (false_ne_true hwb h).elim, fun _ =>
    ⟨fun h => (false_ne_true hc_ov h).elim, fun _ =>
    ⟨fun h => (false_ne_true hw_ov h).elim, fun _ =>
    ⟨fun h => (false_ne_true hlt_a h).elim, fun _ =>
      ⟨P_iw, X_iw, ?_, hcont_iw, hxc_iw⟩⟩⟩⟩⟩⟩⟩
  dsimp only [vals, Arg.val, lift2] at hcall_iw ⊢
  rw [hpad0, show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero _,
    show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _]
    at hcall_iw ⊢
  exact htransfer P_iw X_iw hcall_iw

private theorem vibesat_solve_bytes_wasm_eq_of_iw_eq {topoMod : Module}
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64)
    {m₁ m₂ m_pt : Mem 64} {f_sb2 f_iw1 f_iw2 : Nat}
    (hrun2 : interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂ =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2)
    (hiw1 : interpFn kissatModule f_iw1 fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₁ =
      .ok (workPtr + 2304#64, ()) m_pt)
    (hiw2 : interpFn kissatModule f_iw2 fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₂ =
      .ok (workPtr + 2304#64, ()) m_pt) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁ =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
      m₂ := by
  have hiw1_v := interpFn_kissat40_to_vibesat hnd fnInitWorkspace_mem_kissat40 hiw1
  have hiw2_v := interpFn_kissat40_to_vibesat hnd fnInitWorkspace_mem_kissat40 hiw2
  have h2 := hModOk.ofModule.wp_mem (fnVibesatSolveBytesWasm_mem (topoMod := topoMod))
    (runEnv_vibesat_call_intro
      (P := fun r m' =>
        r = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1 ∧
        m' = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2)
      (X := fun _ _ _ _ => False)
      hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun2 ⟨rfl, rfl⟩)
  rw [show fnVibesatSolveBytesWasm.body = vibesat_solve_bytes_wasm_body from rfl] at h2
  have hwp := vibesat_solve_bytes_wasm_wp_transfer hbuf hka hfl0 h2 fun _ _ hcall_iw =>
    runEnv_vibesat_call_intro hModOk.nodup fnMem_initWorkspace_v hiw1_v
      (runEnv_vibesat_call_extract hModOk.nodup fnMem_initWorkspace_v hiw2_v hcall_iw)
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨f1, r1, m1', h1, hok1⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn hrun2, hok1.1, hok1.2]

private theorem region_sep_bytes_r {inPtr workPtr : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {m : Mem 64} (hm : (bytes inPtr cnfBytes ⋆ region workPtr wlen) m) :
    ∃ wOut : List UInt8, wOut.length = wlen ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
  obtain ⟨wOut, hwlen, hm'⟩ := region_sep_elim (by rw [sep_comm]; exact hm)
  exact ⟨wOut, hwlen, by rw [sep_comm]; exact hm'⟩

public theorem vibesat_wasmMemInv_recombine {carve : Bool} {inPtr workPtr memLen' : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64) (hsh : VibesatCarveShape carve wlen)
    (hinv : if carve then
      WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) memLen'
        (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m) :
    ∃ wOut : List UInt8, wOut.length = wlen ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
  cases hcarve : carve <;> rw [hcarve] at hinv
  · simp only [Bool.false_eq_true, ↓reduceIte, WasmMemInv, sep_emp, Solver.solveBytesMem] at hinv
    exact region_sep_bytes_r hinv
  · simp only [↓reduceIte, WasmMemInv] at hinv
    rcases hinv with ⟨_, hm_cells⟩
    have hs := hsh.2 hcarve
    have hvm := vibesatVmBaseOff_bounds hs.1
    let off_w := vibesatWasmMemOff wlen; let wbytes := vibesatWasmBytes wlen
    let off_v := vibesatVmBaseOff wlen
    let b2 := workPtr + BitVec.ofNat 64 off_w; let b3 := b2 + BitVec.ofNat 64 wbytes
    let gap1 := off_v - (off_w + wbytes); let vm := workPtr + BitVec.ofNat 64 off_v
    let tailRem := wlen - (off_v + 24)
    have hwo_le : off_w + wbytes ≤ off_v := vibesatWasmMemOff_add_bytes_le_vmBase hs.1
    have hov24_le : off_v + 24 ≤ wlen :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) hvm.2.2.1
    have hov_le : off_v ≤ wlen := Nat.le_trans (Nat.le_add_right off_v 24) hov24_le
    have hwb_le : wbytes ≤ wlen :=
      Nat.le_trans (Nat.le_add_left wbytes off_w) (Nat.le_trans hwo_le hov_le)
    have hwb_toNat : (BitVec.ofNat 64 wbytes).toNat = wbytes :=
      bv64_toNat_ofNat (Nat.lt_of_le_of_lt hwb_le (nat_lt_of_add_lt hfit_w))
    have hgap_eq : off_w + (wbytes + gap1) = off_v := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hwo_le]
    have hsum : off_w + (wbytes + (gap1 + (24 + tailRem))) = wlen := by
      rw [← Nat.add_assoc wbytes, ← Nat.add_assoc off_w, hgap_eq,
        ← Nat.add_assoc, Nat.add_sub_of_le hov24_le]
    have hm_cells' : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
          cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m := by
      rw [hwb_toNat] at hm_cells
      have hm_c0 : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
            cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆ region b2 wbytes ⋆
          (solveBytesMem inPtr workPtr cnfBytes off_w ⋆
            (region b3 gap1 ⋆ region (vm + 24#64) tailRem))) m := hm_cells
      dsimp only [Solver.solveBytesMem] at hm_c0; fperm! hm_c0
    have hm_r24 : (region vm 24 ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m :=
      sep_mono (fun _ h => cells3_to_region24 h) hm_cells'
    have hwlen_le : wlen ≤ 2 ^ 64 := Nat.le_of_lt (nat_lt_of_add_lt hfit_w)
    have h3_le : wbytes + (gap1 + (24 + tailRem)) ≤ wlen := hsum ▸ Nat.le_add_left _ off_w
    have h2_le : gap1 + (24 + tailRem) ≤ wlen := Nat.le_trans (Nat.le_add_left _ wbytes) h3_le
    have h1_le : 24 + tailRem ≤ wlen := Nat.le_trans (Nat.le_add_left _ gap1) h2_le
    have h1 := region_split (a := vm) (n1 := 24) (n2 := tailRem) (Nat.le_trans h1_le hwlen_le)
    have h2 := region_split (a := b3) (n1 := gap1) (n2 := 24 + tailRem)
      (Nat.le_trans h2_le hwlen_le)
    have h3 := region_split (a := b2) (n1 := wbytes) (n2 := gap1 + (24 + tailRem))
      (Nat.le_trans h3_le hwlen_le)
    have h4 := region_split (a := workPtr) (n1 := off_w)
      (n2 := wbytes + (gap1 + (24 + tailRem))) (hsum.symm ▸ hwlen_le)
    have hvm_eq : b3 + BitVec.ofNat 64 gap1 = vm := by
      dsimp only [b3, b2, vm, gap1]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        hgap_eq]
    have ht : (bytes inPtr cnfBytes ⋆
        (region workPtr off_w ⋆ (region b2 wbytes ⋆
          (region b3 gap1 ⋆ (region vm 24 ⋆ region (vm + 24#64) tailRem))))) m := fperm!% hm_r24
    rw [← h1, ← hvm_eq, ← h2, ← show b2 + BitVec.ofNat 64 wbytes = b3 from rfl, ← h3,
      ← show workPtr + BitVec.ofNat 64 off_w = b2 from rfl, ← h4, hsum] at ht
    exact region_sep_bytes_r ht

private theorem union_inter_empty_34 {inPtr workPtr : BitVec 64} {cnfBytes wa tail34 : List UInt8}
    {m_iw : Mem 64} {ka wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hka_le : ka ≤ wlen) (hwa_l : wa.length = ka) (ht_l : tail34.length = wlen - ka)
    (hm : (bytes inPtr cnfBytes ⋆ bytes workPtr wa) m_iw) :
    m_iw.inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ := by
  rcases sep_iff.mp hm with ⟨_, _, hu, _, rfl, rfl⟩
  rw [← hu, eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
  have hka_nat : (workPtr + BitVec.ofNat 64 ka).toNat = workPtr.toNat + ka :=
    bv64_add_ofNat_toNat (nat_add_lt_of_le hbuf.work_fit hka_le)
  have ht_fit : (workPtr + BitVec.ofNat 64 ka).toNat + tail34.length < 2 ^ 64 :=
    ht_l.symm ▸ bv64_add_ofNat_sub_lt hbuf.work_fit hka_le
  rcases ha.1 with h_c | h_w
  · have hdj_c : (cnfBytes.At inPtr).inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ :=
      bytes_At_inter_empty hbuf.in_fit ht_fit (ht_l.symm ▸
        disjointBytes_sub_right hdj hbuf.work_fit (Nat.le_of_eq (Nat.add_sub_of_le hka_le)))
    exact eq_empty_iff_forall_not_mem.mp hdj_c a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨h_c, ha.2⟩)
  · have hdj_w : (wa.At workPtr).inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ :=
      bytes_At_inter_empty (hwa_l.symm ▸ nat_add_lt_of_le hbuf.work_fit hka_le) ht_fit
        (.inr (.inr (.inl (by rw [hwa_l, hka_nat]; exact Nat.le_refl _))))
    exact eq_empty_iff_forall_not_mem.mp hdj_w a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨h_w, ha.2⟩)

private theorem vibesat_recombine_34 {inPtr workPtr : BitVec 64} {cnfBytes wDrop : List UInt8}
    {ka wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen) (hle : ka ≤ wlen)
    {wa : List UInt8} {m_iw : Mem 64} (hwl : wa.length = ka) (hwdl : wDrop.length = wlen - ka)
    (hm_a : (bytes inPtr cnfBytes ⋆ bytes workPtr wa) m_iw) :
    (bytes inPtr cnfBytes ⋆ bytes workPtr (wa ++ wDrop))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) := by
  have hdj_iw := union_inter_empty_34 hbuf hdj hle hwl hwdl hm_a
  have hm_all : ((bytes inPtr cnfBytes ⋆ bytes workPtr wa) ⋆
      Eq (wDrop.At (workPtr + BitVec.ofNat 64 ka)))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_iw, hm_a, rfl⟩
  have happ := bytes_append_sep_any (b1 := workPtr) (ys := wDrop) hwl
    (by rw [hwl, hwdl, Nat.add_sub_of_le hle]; exact Nat.le_of_lt (nat_lt_of_add_lt hbuf.work_fit))
  have hm_re : (bytes inPtr cnfBytes ⋆
      (bytes workPtr wa ⋆ bytes (workPtr + BitVec.ofNat 64 ka) wDrop))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) := by
    rw [← sep_assoc]; exact hm_all
  rwa [← happ] at hm_re

private theorem vibesat_wasmMemInv_post_m2 {topoMod : Module}
    (hFull : ModuleOk (vibesatFullEnv topoMod) (vibesatLinkedMod topoMod))
    (hops_g : topoMod.opsDet = true)
    {carve : Bool} {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hsh : VibesatCarveShape carve wInit.length)
    (hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length
      (if carve then vibesatWasmMemOff wInit.length else wInit.length))
    {m₂ : Mem 64}
    (hm₂_inv : if carve then
        WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wInit.length) ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
              BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
              (vibesatVmBaseOff wInit.length -
                (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
            region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
              (wInit.length - (vibesatVmBaseOff wInit.length + 24)))) hm) m₂
      else
        WasmMemInv false 0#64 0#64 0#64 0#64
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m₂) :
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    ∃ (wOut₂ : List UInt8) (f_sb2 : Nat),
      wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2 ∧
      interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂ =
        .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).1
          (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).2 := by
  have hsb_mem : (⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩ : SpecEntry) ∈ vibesatHostTable :=
    List.mem_append_left _ (List.mem_append_right _ (by simp [Vibesat.Spec.Search.specs]))
  have hPre_ka : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
      (BitVec.ofNat 64 (if carve then vibesatWasmMemOff wInit.length else wInit.length))
      cnfBytes (if carve then vibesatWasmMemOff wInit.length else wInit.length) :=
    ⟨rfl, rfl, hbuf.in_fit, hbuf_ka.work_fit⟩
  let Q_w : Post [i64] := fun _ m' => ∃ wOut : List UInt8,
    wOut.length = wInit.length ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m'
  have hspec2 : vibesatFullEnv topoMod "vibesat_solve_bytes_wasm"
      [i64, i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
        BitVec.ofNat 64 (if carve then vibesatWasmMemOff wInit.length else wInit.length), fuel,
        (if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64), ())
      m₂ Q_w (fun _ _ _ _ => False) := by
    refine vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _
      (Env.ofTable_of_mem hsb_mem vibesatHostTable_nodup ?_)
    cases hcarve : carve
    · simp only [hcarve, Bool.false_eq_true, ↓reduceIte] at hm₂_inv hPre_ka ⊢
      refine ⟨cnfBytes, wInit.length, 0#64, 0#64, 0#64, emp, hPre_ka, hm₂_inv,
        fun r memLen' m' _ _ hm' => ?_⟩
      exact vibesat_wasmMemInv_recombine (carve := false) (memLen' := 0#64) hbuf.work_fit
        (hcarve ▸ hsh)
        (by dsimp only [WasmMemInv] at hm' ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢; exact hm')
    · simp only [hcarve, ↓reduceIte] at hm₂_inv hPre_ka ⊢
      have hs := hsh.2 hcarve
      have hvm := vibesatVmBaseOff_bounds hs.1
      have hb_vm :
          ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) != 0#64) = true := by
        refine bne_iff_ne.mpr fun hz => ?_
        have hn := congrArg BitVec.toNat hz
        have hvm_nat : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)).toNat =
            workPtr.toNat + vibesatVmBaseOff wInit.length :=
          bv64_add_ofNat_toNat (nat_add_lt_of_le hbuf.work_fit
            (Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1))
        change (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)).toNat =
          (0#64 : BitVec 64).toNat at hn
        rw [hvm_nat, show (0#64 : BitVec 64).toNat = 0 from rfl] at hn
        exact hbuf.workNe0 (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_add_eq_zero_right hn))
      refine ⟨cnfBytes, vibesatWasmMemOff wInit.length,
        workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length),
        BitVec.ofNat 64 (vibesatWasmBytes wInit.length),
        BitVec.ofNat 64 (vibesatWasmBytes wInit.length),
        region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
          BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (vibesatVmBaseOff wInit.length -
            (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
        region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
          (wInit.length - (vibesatVmBaseOff wInit.length + 24)),
        hPre_ka,
        by dsimp only [WasmMemInv] at hm₂_inv ⊢; rw [hb_vm]; exact hm₂_inv,
        fun r memLen' m' _ _ hm' => vibesat_wasmMemInv_recombine (carve := true) hbuf.work_fit
          (hcarve ▸ hsh) (by dsimp only [WasmMemInv] at hm' ⊢; rw [hb_vm] at hm'; exact hm')⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨⟨wOut₂, hw2_len, hm2_out⟩, f_sb2, hrun2⟩ :=
    detOutcome_spec hFull rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hspec2
  exact ⟨wOut₂, f_sb2, hw2_len, hm2_out, hrun2⟩

private theorem vibesatScalarBytesEq_append_drop {a b suf : List UInt8} {ka : Nat}
    (ha : a.length = ka) (hb : b.length = ka)
    (hpre : ∀ off < ka, isKissatScalarOff off = true → a[off]? = b[off]?) :
    vibesatScalarBytesEq (a ++ suf) (b ++ suf) := by
  refine ⟨by rw [List.length_append, List.length_append, ha, hb], fun off _ hsc => ?_⟩
  by_cases hlt : off < ka
  · rw [List.getElem?_append_left (ha.symm ▸ hlt), List.getElem?_append_left (hb.symm ▸ hlt)]
    exact hpre off hlt ((Bool.and_eq_true _ _).mp hsc).1
  · have hge := Nat.not_lt.mp hlt
    rw [List.getElem?_append_right (ha.symm ▸ hge), List.getElem?_append_right (hb.symm ▸ hge),
      ha, hb]

private theorem same_placement_wasm_scalar_eq_aux {topoMod : Module}
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes wInit wSub ext tail wOut₂ : List UInt8}
    {ka : Nat} {m₁ m₂ mTail_34 : Mem 64} {f_sb2 : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hka_le : ka ≤ wInit.length) (hka3456 : 3456 ≤ ka)
    (hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length ka)
    (hdj_ka : DisjointBytes inPtr cnfBytes.length workPtr ka)
    (hfl0 : fuel ≠ 0#64) (hsub_len : wSub.length = ka)
    (hc_sub_len :
      (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).length = ka)
    (he_len : ext.length = 2304) (he_wsub : wSub.take 2304 = ext)
    (he_eq : (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).take 2304 =
      ext)
    (htail_wsub : wSub.drop 3456 = tail)
    (htail_c :
      (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 3456 = tail)
    (htail_eq : mTail_34 = (wInit.drop ka).At (workPtr + BitVec.ofNat 64 ka))
    (hm1_split : m₁ = ((cnfBytes.At inPtr).union (wSub.At workPtr)).union mTail_34)
    (hm2_split : m₂ = ((cnfBytes.At inPtr).union
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).At workPtr)).union
      mTail_34)
    (hdj1_34 : ((cnfBytes.At inPtr).union (wSub.At workPtr)).inter mTail_34 = ∅)
    (hdj2_34 : ((cnfBytes.At inPtr).union
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).At workPtr)).inter
      mTail_34 = ∅)
    (hw2_len : wOut₂.length = wInit.length)
    (hm2_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).2)
    (hrun2 : interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂ =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2) :
    (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
      m₁).1 =
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).1 ∧
    ((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64 →
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₁).2 =
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).2) ∧
    (∃ wOut₁ wOut₂ : List UInt8, wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₁).2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂) := by
  have hbs_app1 : (wSub.drop 2304).take 1152 ++ tail = wSub.drop 2304 := by
    simpa [htail_wsub, List.drop_drop, show 2304 + 1152 = 3456 by decide] using
      List.take_append_drop 1152 (wSub.drop 2304)
  have hbs_app2 :
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304).take
          1152 ++ tail =
        (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304 := by
    rw [← htail_c]
    simpa [List.drop_drop, show 2304 + 1152 = 3456 by decide] using
      List.take_append_drop 1152
        ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304)
  have hm1_sub :=
    split_work_ext_v hbuf_ka.in_fit hbuf_ka.work_fit hdj_ka hsub_len he_len he_wsub rfl
  have hm2_sub :=
    split_work_ext_v hbuf_ka.in_fit hbuf_ka.work_fit hdj_ka hc_sub_len he_len he_eq rfl
  rw [← hbs_app1] at hm1_sub; rw [← hbs_app2] at hm2_sub
  have hbuf_sub : DetBuffersFit inPtr workPtr cnfBytes.length wSub.length := hsub_len ▸ hbuf_ka
  have hdj_sub : DisjointBytes inPtr cnfBytes.length workPtr wSub.length := hsub_len ▸ hdj_ka
  have hsub3456 : 3456 ≤ wSub.length := hsub_len ▸ hka3456
  obtain ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩, hm_cases⟩ :=
    initStateImpl_lockstep_ok_ge (fuel := fuel) (wInit := wSub) hbuf_sub hdj_sub hsub3456
  rw [hsub_len] at h1 h2 hm_cases
  obtain ⟨f_is1, his1⟩ := run_initState_of_initStateImpl_v h1
  obtain ⟨f_is2, his2⟩ := run_initState_of_initStateImpl_v h2
  rw [htail_wsub] at his1 his2
  obtain ⟨hdj_1, his1_f⟩ := interpFlat_frame hm1_sub.2 his1
  obtain ⟨hdj_2, his2_f⟩ := interpFlat_frame hm2_sub.2 his2
  rw [← hm1_sub.1] at his1_f; rw [← hm2_sub.1] at his2_f
  cases r_is with
  | false =>
    obtain ⟨f_iw1_s, hiw1_s⟩ :=
      (initWorkspace_step_of_initState_v hbuf_ka hka3456 ⟨f_is1, his1_f⟩).1 rfl
    obtain ⟨f_iw2_s, hiw2_s⟩ :=
      (initWorkspace_step_of_initState_v hbuf_ka hka3456 ⟨f_is2, his2_f⟩).1 rfl
    obtain ⟨_, hiw1_full⟩ := interpFlat_frame hdj1_34 hiw1_s
    obtain ⟨_, hiw2_full⟩ := interpFlat_frame hdj2_34 hiw2_s
    rw [← hm1_split] at hiw1_full; rw [← hm2_split] at hiw2_full
    have hr1 := vibesat_solve_bytes_wasm_iw0_eq hModOk hnd hops_g (vmCtx := vmCtx)
      hbuf_ka hka3456 hfl0 hiw1_full
    have hr2 := vibesat_solve_bytes_wasm_iw0_eq hModOk hnd hops_g (vmCtx := vmCtx)
      hbuf_ka hka3456 hfl0 hiw2_full
    have hniw : ¬((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64) := by
      rw [detOutcome_eq_of_interpFn hiw1_full]; exact Classical.not_not.mpr rfl
    rcases hm_cases with hmt | ⟨_, ⟨rfl, rfl⟩ | ⟨d', bs1', bs2', hb1', hb2', hsc', hm1_d', hm2_d'⟩⟩
    · subst hmt
      have hm_eq : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₁).2 =
          (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).2 := by rw [hr1, hr2]
      refine ⟨by rw [hr1, hr2], fun h => absurd h hniw, wOut₂, wOut₂, hw2_len, hw2_len,
        by rw [hm_eq]; exact hm2_out, hm2_out, vibesatScalarBytesEq_refl wOut₂⟩
    · refine ⟨by rw [hr1, hr2], fun h => absurd h hniw,
        wSub ++ wInit.drop ka,
        canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub ++ wInit.drop ka,
        by rw [List.length_append, hsub_len, List.length_drop, Nat.add_sub_of_le hka_le],
        by rw [List.length_append, hc_sub_len, List.length_drop, Nat.add_sub_of_le hka_le],
        ?_, ?_, vibesatScalarBytesEq_append_drop hsub_len hc_sub_len fun _ _ h =>
          (canonWorkInit_scalar _ wSub h).symm⟩
      · rw [hr1, htail_wsub, htail_eq, ← hm1_sub.1]
        exact vibesat_recombine_34 hbuf hdj hka_le hsub_len List.length_drop
          (sep_iff.mpr ⟨_, _, rfl,
            bytes_At_inter_empty hbuf_ka.in_fit (by rw [hsub_len]; exact hbuf_ka.work_fit)
              (by rw [hsub_len]; exact hdj_ka), rfl, rfl⟩)
      · rw [hr2, htail_wsub, htail_eq, ← hm2_sub.1]
        exact vibesat_recombine_34 hbuf hdj hka_le hc_sub_len List.length_drop
          (sep_iff.mpr ⟨_, _, rfl,
            bytes_At_inter_empty hbuf_ka.in_fit (by rw [hc_sub_len]; exact hbuf_ka.work_fit)
              (by rw [hc_sub_len]; exact hdj_ka), rfl, rfl⟩)
    · obtain ⟨wa1, wa2, hl1, hl2, hm1_a, hm2_a, hsc_a⟩ :=
        vibesat_scalar_fail_sub2_eq (wInit := wSub) hbuf_sub hdj_sub hsub3456 hb1' hb2' hsc'
          hm1_d' hm2_d'
      rw [hsub_len] at hm2_a; rw [he_wsub] at hm1_a; rw [he_eq] at hm2_a
      have hwa1_l : wa1.length = ka := hl1.trans hsub_len
      have hwa2_l : wa2.length = ka := hl2.trans hsub_len
      refine ⟨by rw [hr1, hr2], fun h => absurd h hniw,
        wa1 ++ wInit.drop ka, wa2 ++ wInit.drop ka,
        by rw [List.length_append, hwa1_l, List.length_drop, Nat.add_sub_of_le hka_le],
        by rw [List.length_append, hwa2_l, List.length_drop, Nat.add_sub_of_le hka_le],
        ?_, ?_, vibesatScalarBytesEq_append_drop hwa1_l hwa2_l fun off hlt h =>
          hsc_a.2 off (hwa1_l.symm ▸ hlt) h⟩
      · rw [hr1, htail_eq]
        exact vibesat_recombine_34 hbuf hdj hka_le hwa1_l List.length_drop hm1_a
      · rw [hr2, htail_eq]
        exact vibesat_recombine_34 hbuf hdj hka_le hwa2_l List.length_drop hm2_a
  | true =>
    rcases hm_cases with hmt | ⟨hfalse, _⟩
    · subst hmt
      rw [← htail_wsub, ← hsub_len] at his1
      rw [← he_wsub] at his1_f his2_f hdj_1; rw [← hsub_len] at his1_f his2_f
      obtain ⟨m_pt, ⟨_, hiw1_s⟩, ⟨_, hiw2_s⟩⟩ :=
        same_placement_true_iw_v hbuf_sub hdj_sub hsub3456 his1 his1_f his2_f hdj_1
      rw [hsub_len] at hiw1_s hiw2_s
      obtain ⟨_, hiw1_full⟩ := interpFlat_frame hdj1_34 hiw1_s
      obtain ⟨_, hiw2_full⟩ := interpFlat_frame hdj2_34 hiw2_s
      rw [← hm1_split] at hiw1_full; rw [← hm2_split] at hiw2_full
      have hdet_eq := vibesat_solve_bytes_wasm_eq_of_iw_eq hModOk hnd hops_g
        hbuf_ka hka3456 hfl0 hrun2 hiw1_full hiw2_full
      refine ⟨congrArg Prod.fst hdet_eq, fun _ => congrArg Prod.snd hdet_eq,
        wOut₂, wOut₂, hw2_len, hw2_len, ?_, hm2_out, vibesatScalarBytesEq_refl wOut₂⟩
      rw [congrArg Prod.snd hdet_eq]; exact hm2_out
    · cases hfalse

private theorem list_take_drop_append_eq {α : Type _} {xs ys : List α} {n : Nat}
    (h : xs.length = n) : (xs ++ ys).take n = xs ∧ (xs ++ ys).drop n = ys := by
  subst h; exact ⟨(List.take_append_of_le_length (Nat.le_refl _)).trans
      (List.take_of_length_le (Nat.le_refl _)),
    by rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
      List.nil_append]⟩

public theorem same_placement_wasm_scalar_eq {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {carve : Bool} {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hsh : VibesatCarveShape carve wInit.length) (hfl0 : fuel ≠ 0#64)
    (hm₂_inv : let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
      let wCanon := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
        (wInit.take ka) ++ wInit.drop ka
      let m₂ := (cnfBytes.At inPtr).union (wCanon.At workPtr)
      if carve then
        WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wInit.length) ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
              BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
              (vibesatVmBaseOff wInit.length -
                (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
            region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
              (wInit.length - (vibesatVmBaseOff wInit.length + 24)))) hm) m₂
      else
        WasmMemInv false 0#64 0#64 0#64 0#64
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m₂) :
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    let ρk := placementOfBuffers inPtr workPtr cnfBytes.length ka
    let wCanon := canonWorkInit ρk (wInit.take ka) ++ wInit.drop ka
    let m₁ := (cnfBytes.At inPtr).union (wInit.At workPtr)
    let m₂ := (cnfBytes.At inPtr).union (wCanon.At workPtr)
    let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁
    let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂
    res₁.1 = res₂.1 ∧
    ((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64 → res₁.2 = res₂.2) ∧
    (∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) res₁.2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂) := by
  intro ka vmCtx ρk wCanon m₁ m₂
  have ⟨hka3456, hka_le⟩ : 3456 ≤ ka ∧ ka ≤ wInit.length := by
    cases hcarve : carve <;> simp only [ka, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hsh.1, Nat.le_refl _⟩
    · have hs := hsh.2 hcarve; have hvm := vibesatVmBaseOff_bounds hs.1
      exact ⟨hs.2.1, Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (vibesatWasmMemOff_add_bytes_le_vmBase hs.1)
          (Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1))⟩
  have hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length ka :=
    ⟨hbuf.inNe0, hbuf.workNe0, hbuf.workAlign64, hbuf.inHeadroom,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hka_le _) _) hbuf.workHeadroom,
      nat_add_lt_of_le hbuf.tot56 hka_le⟩
  have hdj_ka : DisjointBytes inPtr cnfBytes.length workPtr ka :=
    disjointBytes_shrink_right hdj hka_le
  let wSub := wInit.take ka
  let mTail_34 := (wInit.drop ka).At (workPtr + BitVec.ofNat 64 ka)
  have hsub_len : wSub.length = ka := List.length_take_of_le hka_le
  have hc_sub_len : (canonWorkInit ρk wSub).length = ka := by rw [canonWorkInit_length, hsub_len]
  have hwCanon_eq : wCanon = canonWorkInit ρk wSub ++ wInit.drop ka :=
    congrArg (fun x => canonWorkInit ρk x ++ wInit.drop ka) (rfl : wInit.take ka = wSub)
  have hwCanon_len : wCanon.length = wInit.length := by
    rw [hwCanon_eq, List.length_append, hc_sub_len, List.length_drop, Nat.add_sub_of_le hka_le]
  obtain ⟨htake_c, hdrop_c⟩ := list_take_drop_append_eq (ys := wInit.drop ka) hc_sub_len
  obtain ⟨hm1_split, hdj1_34⟩ := split_work_prefix_v hbuf.in_fit hbuf.work_fit hdj rfl hsub_len
    rfl rfl
  obtain ⟨hm2_split, hdj2_34⟩ := split_work_prefix_v hbuf.in_fit hbuf.work_fit hdj hwCanon_len
    hc_sub_len (by rw [hwCanon_eq, htake_c]) (by rw [hwCanon_eq, hdrop_c])
  have he_len : (wSub.take 2304).length = 2304 :=
    List.length_take_of_le (hsub_len.symm ▸ Nat.le_trans (by decide : 2304 ≤ 3456) hka3456)
  have he_eq := canonWorkInit_take_2304_v ρk wSub
  have htail_eq2 : (canonWorkInit ρk wSub).drop 3456 = wSub.drop 3456 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < ka - 3456
    · rw [List.getElem?_drop, List.getElem?_drop]; exact canonWorkInit_scalar ρk wSub
        (by unfold isKissatScalarOff
            simp [show ¬(3456 + i < 3456) from Nat.not_lt.mpr (Nat.le_add_right 3456 i)])
    · have hge := Nat.not_lt.mp hi
      rw [List.getElem?_eq_none (by rw [List.length_drop, hc_sub_len]; exact hge),
        List.getElem?_eq_none (by rw [List.length_drop, hsub_len]; exact hge)]
  have hFull := vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  obtain ⟨wOut₂, f_sb2, hw2_len, hm2_out, hrun2⟩ :=
    vibesat_wasmMemInv_post_m2 hFull hops_g hbuf hsh hbuf_ka hm₂_inv
  exact same_placement_wasm_scalar_eq_aux hModOk hnd hops_g hbuf hdj hka_le hka3456 hbuf_ka
    hdj_ka hfl0 hsub_len hc_sub_len he_len rfl he_eq rfl htail_eq2 rfl hm1_split hm2_split
    hdj1_34 hdj2_34 hw2_len hm2_out hrun2
end LeanQbe.T.Examples.Vibesat.DetReloc
