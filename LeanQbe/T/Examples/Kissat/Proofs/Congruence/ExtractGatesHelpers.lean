/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorExtHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Arena.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Helpers & Callee Wrappers for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesHelpers`)

Pure `BitVec`, clause-collection, hash-table, CAS-9 sort, `EgInv`, `ArrSet` carve/overlay,
and callee wrappers (`0` `FullMem`, `0` `Src.*`, `0` `Proof.*`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Arena
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

private theorem eg_arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs :=
  fun a ha => (hl a ha).trans (expectedArrLen_congr_hdr hc a).symm

/-! ## 1. Pure `BitVec`, Nodup, Parity, Packing & Hash-Table Arithmetic Helpers -/

public theorem eg_nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : xs[j]'(by simp at hj; omega) ∈ xs := List.getElem_mem _
    have hx : x = xs[j]'(by simp at hj; omega) := by simpa using heq
    exact absurd (hx ▸ hmem) hcons.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : xs[i]'(by simp at hi; omega) ∈ xs := List.getElem_mem _
    have hx : x = xs[i]'(by simp at hi; omega) := by simpa using heq.symm
    exact absurd (hx ▸ hmem) hcons.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (eg_nodup_getElem_inj hcons.2 i j (by simp at hi; omega)
      (by simp at hj; omega) heq)

public theorem eg_nodup_map_on {α β : Type _} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => .nil
  | a :: xs, hnd, hinj => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, eg_nodup_map_on hcons.2 fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
    rw [List.mem_map] at hmem; obtain ⟨b, hb, hfb⟩ := hmem
    have hba := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    exact hcons.1 (hba ▸ hb)

public theorem eg_list_nodup_filter_map (f : Nat → Nat) {idxs : List Nat}
    {ar : List (BitVec 32)} {sz p : Nat}
    (hnd : ((List.range sz).map fun q => (ar[p + 3 + q]?.getD 0#32).toNat / 2).Nodup)
    (hid_nd : idxs.Nodup) (hid_lt : ∀ q ∈ idxs, q < sz)
    (hf : ∀ q, f q = (ar[p + 3 + q]?.getD 0#32).toNat / 2) :
    (idxs.map f).Nodup := by
  refine eg_nodup_map_on hid_nd fun a ha b hb hab => ?_
  rw [hf a, hf b] at hab
  have ha_s := hid_lt a ha; have hb_s := hid_lt b hb
  exact eg_nodup_getElem_inj hnd a b (by simp; omega) (by simp; omega)
    (by simpa [List.getElem_map] using hab)

public theorem eg_nat_xor1_mod2 (n : Nat) : (n ^^^ 1) % 2 = (n % 2) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have hlt : (n % 2) ^^^ 1 < 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    simp [Nat.testBit_succ, Nat.div_eq_of_lt hlt]

public theorem eg_bv32_bit1_ne0_mod2 {l neg_p : BitVec 32} :
    ((if (l &&& 1#32) != 0#32 then neg_p ^^^ 1#32 else neg_p) &&& 1#32).toNat =
      (neg_p &&& 1#32).toNat ^^^ (l.toNat % 2) := by
  have hl1 : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_one_is_mod l.toNat
  rcases Nat.mod_two_eq_zero_or_one l.toNat with hm | hm
  · have hb : (l &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [hl1, hm]; rfl)
    simp [hb, hm]
  · have hb : (l &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq (by rw [hl1, hm]; rfl)
    have hne1 : ((1#32 : BitVec 32) != 0#32) = true := rfl
    simp only [hb, hne1, ↓reduceIte]
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_xor,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.and_one_is_mod, hm, eg_nat_xor1_mod2]

public theorem eg_pack32_lo (a b : BitVec 32) :
    (a.setWidth 64 ||| (b.setWidth 64 <<< 32)).setWidth 32 = a := by
  ext i hi; simp

public theorem eg_pack32_hi (a b : BitVec 32) :
    ((a.setWidth 64 ||| (b.setWidth 64 <<< 32)) >>> 32).setWidth 32 = b := by
  ext i hi
  simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, show i < 64 by omega,
    BitVec.getLsbD_eq_getElem, hi]

public theorem eg_pack64_lo {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)) &&& 0xFFFFFFFF#64 = a := by
  have hm : ∀ j, j < 64 → Nat.testBit 4294967295 j = decide (j < 32) := by decide
  ext i hi
  have hmask : (0xFFFFFFFF#64 : BitVec 64)[i] = decide (i < 32) := by
    rw [BitVec.getElem_eq_testBit_toNat]; exact hm i hi
  by_cases h32 : i < 32
  · simp [h32, hmask]
  · simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
    rw [hmask]
    simp [h32, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (show a.toNat < 2 ^ i from
        Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]

public theorem eg_pack64_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)) >>> 32 = b := by
  ext i hi
  by_cases h32 : 32 + i < 64
  · simp [h32]
    by_cases hi32 : i < 32
    · simp [BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_lt_two_pow (show a.toNat < 2 ^ (32 + i) from
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
    · omega
  · simp [BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (show a.toNat < 2 ^ (32 + i) from
        Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (show (b.toNat <<< 32 % 2 ^ 64) < 2 ^ (32 + i) from
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (show b.toNat < 2 ^ i from
        Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

public theorem eg_bv64_add1_lt {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem eg_bv64_add_zext32 {p : BitVec 64} {a k : BitVec 32}
    (hp : p.toNat + k.toNat + a.toNat < 2 ^ 64) :
    (p + k.setWidth 64 + a.setWidth 64).toNat = p.toNat + k.toNat + a.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat,
    Common.bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem eg_list_getElem_congr {α : Type _} {l : List α} {i j : Nat}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

public theorem eg_p0_gt4_of_ne {u : BitVec 32} (h0 : u ≠ 0#32) (h1 : u ≠ 1#32)
    (h2 : u ≠ 2#32) (h3 : u ≠ 3#32) (h4 : u ≠ 4#32) : 4 < u.toNat := by bv_omega

@[expose] public noncomputable def egHtEmptyCnt (scr : List (BitVec 32)) (ht_off ht_sz : Nat) :
    Nat :=
  (List.range ht_sz).countP fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32

public theorem eg_ht_empty_init {scr : List (BitVec 32)} {ht_off ht_sz : Nat}
    (h : ∀ idx < ht_sz, scr[ht_off + idx]? = some 0xFFFFFFFF#32) :
    egHtEmptyCnt scr ht_off ht_sz = ht_sz := by
  unfold egHtEmptyCnt
  have hgo : ∀ n ≤ ht_sz,
      (List.range n).countP (fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32) = n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.countP_append, ih (by omega), List.countP_cons, List.countP_nil]
      simp [h n (by omega)]
  exact hgo ht_sz (Nat.le_refl _)

public theorem eg_ht_empty_pos {scr : List (BitVec 32)} {ht_off ht_sz : Nat}
    (hpos : 0 < egHtEmptyCnt scr ht_off ht_sz) :
    ∃ e < ht_sz, scr[ht_off + e]? = some 0xFFFFFFFF#32 := by
  unfold egHtEmptyCnt at hpos
  obtain ⟨e, he_mem, he_pred⟩ := List.countP_pos_iff.mp hpos
  rw [List.mem_range] at he_mem
  exact ⟨e, he_mem, beq_iff_eq.mp he_pred⟩

public theorem eg_ht_empty_set {scr : List (BitVec 32)} {ht_off ht_sz slot : Nat}
    {v : BitVec 32} (hslot : slot < ht_sz) :
    egHtEmptyCnt scr ht_off ht_sz ≤
      egHtEmptyCnt (scr.set (ht_off + slot) v) ht_off ht_sz + 1 := by
  unfold egHtEmptyCnt
  have hgo : ∀ n : Nat,
      (List.range n).countP (fun idx => scr[ht_off + idx]? == some 0xFFFFFFFF#32) ≤
      (List.range n).countP
        (fun idx => (scr.set (ht_off + slot) v)[ht_off + idx]? == some 0xFFFFFFFF#32) +
        (if slot < n then 1 else 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_append,
        List.countP_cons, List.countP_cons, List.countP_nil, List.countP_nil]
      by_cases hsn : slot = n
      · have hs_not : ¬ slot < n := by omega
        have hs_lt : slot < n + 1 := by omega
        have he : (if (scr[ht_off + n]? == some 0xFFFFFFFF#32) = true then 1 else 0) ≤ 1 := by
          split <;> decide
        simp only [hs_not, hs_lt, ↓reduceIte] at ih ⊢
        omega
      · have heq_b : ((scr.set (ht_off + slot) v)[ht_off + n]? == some 0xFFFFFFFF#32) =
            (scr[ht_off + n]? == some 0xFFFFFFFF#32) := by
          rw [List.getElem?_set_ne (by omega)]
        rw [heq_b]
        have hiff : (slot < n + 1) ↔ (slot < n) := by omega
        by_cases hlt : slot < n
        · simp only [hlt, hiff.mpr hlt, ↓reduceIte] at ih ⊢; omega
        · have hn1 : ¬ slot < n + 1 := fun h => hlt (hiff.mp h)
          simp only [hlt, hn1, ↓reduceIte] at ih ⊢; omega
  have hs_lt : slot < ht_sz := hslot
  simpa [hs_lt] using hgo ht_sz

public theorem eg_ht_lim_lt {ht_sz : BitVec 64} (h64 : 64 ≤ ht_sz.toNat)
    (hsc : ht_sz.toNat < 2 ^ 28) :
    ((ht_sz * 3#64) >>> 2#64).toNat = (ht_sz.toNat * 3) / 4 ∧
    ((ht_sz * 3#64) >>> 2#64).toNat < ht_sz.toNat := by
  have hm : (ht_sz * 3#64).toNat = ht_sz.toNat * 3 := by
    rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hs : ((ht_sz * 3#64) >>> 2#64).toNat = (ht_sz.toNat * 3) / 4 := by
    rw [show ((ht_sz * 3#64) >>> 2#64 : BitVec 64) = (ht_sz * 3#64) >>> (2 : Nat) from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm]
  exact ⟨hs, by omega⟩

public theorem eg_ht_probe_step_ok {ht_sz slot : BitVec 64} {e p : Nat}
    (_hp : 6 ≤ p) (hsz : ht_sz.toNat = 2 ^ p) (hsz_lt : ht_sz.toNat < 2 ^ 30)
    (he : e < ht_sz.toNat) (hsl : slot.toNat < ht_sz.toNat) (hne : slot.toNat ≠ e) :
    let slot' := (slot + 1#64) &&& (ht_sz - 1#64)
    slot'.toNat < ht_sz.toNat ∧
    (e + ht_sz.toNat - slot'.toNat) % ht_sz.toNat <
      (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat := by
  intro slot'
  have hmask : (ht_sz - 1#64).toNat = 2 ^ p - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ ht_sz.toNat; rw [hsz]; exact Nat.two_pow_pos p))]
    change ht_sz.toNat - 1 = 2 ^ p - 1; omega
  have hs1 : (slot + 1#64).toNat = slot.toNat + 1 := eg_bv64_add1_lt (by omega)
  have hnx : slot'.toNat = (slot.toNat + 1) % ht_sz.toNat := by
    dsimp only [slot']
    rw [BitVec.toNat_and, hs1, hmask, Nat.and_two_pow_sub_one_eq_mod, hsz]
  refine ⟨by rw [hnx]; exact Nat.mod_lt _ (by omega), ?_⟩
  rw [hnx]
  by_cases hwrap : slot.toNat + 1 < ht_sz.toNat
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases hse : slot.toNat < e
    · have h1 : (e + ht_sz.toNat - (slot.toNat + 1)) % ht_sz.toNat = e - (slot.toNat + 1) := by
        rw [show e + ht_sz.toNat - (slot.toNat + 1) = ht_sz.toNat + (e - (slot.toNat + 1)) by
          omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat = e - slot.toNat := by
        rw [show e + ht_sz.toNat - slot.toNat = ht_sz.toNat + (e - slot.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hes : e < slot.toNat := by omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hlast : slot.toNat + 1 = ht_sz.toNat := by omega
    rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt he]
    have hlt_e : e < slot.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega

public theorem eg_ht_slot_lt {ht_sz hv : BitVec 64} {p : Nat}
    (_hp : 6 ≤ p) (hsz : ht_sz.toNat = 2 ^ p) :
    ((hv ^^^ (hv >>> 16#64)) &&& (ht_sz - 1#64)).toNat < ht_sz.toNat := by
  have hmask : (ht_sz - 1#64).toNat = 2 ^ p - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ ht_sz.toNat; rw [hsz]; exact Nat.two_pow_pos p))]
    change ht_sz.toNat - 1 = 2 ^ p - 1; omega
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsz]
  exact Nat.mod_lt _ (Nat.two_pow_pos p)

/-! ## 2. CAS-9 Sorting Network & Pass-0 Candidate Helpers -/

@[expose] public noncomputable def egCas2 (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  if b < a then (b, a) else (a, b)

public theorem eg_cas2_perm (a b : BitVec 32) :
    [(egCas2 a b).1, (egCas2 a b).2].Perm [a, b] := by
  unfold egCas2; split
  · exact List.Perm.swap a b []
  · exact List.Perm.refl _

public theorem eg_cas2_max_right {a b : BitVec 32} (hb : b = 0xFFFFFFFF#32) :
    (egCas2 a b).2 = 0xFFFFFFFF#32 := by
  subst hb; unfold egCas2
  have hnl : ¬ (0xFFFFFFFF#32 : BitVec 32) < a := by bv_omega
  simp [hnl]

public theorem eg_cas2_max_both {a b : BitVec 32} (ha : a = 0xFFFFFFFF#32)
    (hb : b = 0xFFFFFFFF#32) : egCas2 a b = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := by
  subst ha; subst hb; unfold egCas2; simp

@[expose] public noncomputable def egCas9 (x0 x1 x2 x3 x4 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (a0, a1) := egCas2 x0 x1
  let (b3, b4) := egCas2 x3 x4
  let (c2, c4) := egCas2 x2 b4
  let (d2, d3) := egCas2 c2 b3
  let (e1, e4) := egCas2 a1 c4
  let (f0, f3) := egCas2 a0 d3
  let (g0, g2) := egCas2 f0 d2
  let (h1, h3) := egCas2 e1 f3
  let (i1, i2) := egCas2 h1 g2
  (g0, i1, i2, h3, e4)

public theorem eg_cas9_perm_max (x0 x1 x2 x3 x4 : BitVec 32) :
    let r := egCas9 x0 x1 x2 x3 x4
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2].Perm [x0, x1, x2, x3, x4] ∧
    (x3 = 0xFFFFFFFF#32 → x4 = 0xFFFFFFFF#32 →
      r.2.2.2.1 = 0xFFFFFFFF#32 ∧ r.2.2.2.2 = 0xFFFFFFFF#32) ∧
    (x4 = 0xFFFFFFFF#32 → r.2.2.2.2 = 0xFFFFFFFF#32) := by
  dsimp only [egCas9]
  let a := egCas2 x0 x1; let b := egCas2 x3 x4
  let c := egCas2 x2 b.2; let d := egCas2 c.1 b.1
  let e := egCas2 a.2 c.2; let f := egCas2 a.1 d.2
  let g := egCas2 f.1 d.1; let h := egCas2 e.1 f.2
  let i := egCas2 h.1 g.2
  have ha := eg_cas2_perm x0 x1; have hb := eg_cas2_perm x3 x4
  have hc := eg_cas2_perm x2 b.2; have hd := eg_cas2_perm c.1 b.1
  have he := eg_cas2_perm a.2 c.2; have hf := eg_cas2_perm a.1 d.2
  have hg := eg_cas2_perm f.1 d.1; have hh := eg_cas2_perm e.1 f.2
  have hi := eg_cas2_perm h.1 g.2
  have hperm : [g.1, i.1, i.2, h.2, e.2].Perm [x0, x1, x2, x3, x4] := by
    have p0 := (hi.append (List.Perm.refl [h.2, e.2])).cons g.1
    have p1 := ((List.Perm.swap h.2 g.2 [e.2]).cons h.1).cons g.1
    have p2 := (hh.append (List.Perm.refl [g.2, e.2])).cons g.1
    have p3 := ((List.Perm.swap g.2 f.2 [e.2]).cons e.1).cons g.1
    have p4 := (List.Perm.swap g.2 e.1 [f.2, e.2]).cons g.1
    have p5 := hg.append (List.Perm.refl [e.1, f.2, e.2])
    have p6 := ((List.Perm.swap f.2 e.1 [e.2]).cons d.1).cons f.1
    have p7 := (List.Perm.swap f.2 d.1 [e.1, e.2]).cons f.1
    have p8 := hf.append (List.Perm.refl [d.1, e.1, e.2])
    have p9 := (List.Perm.refl [a.1, d.2, d.1]).append he
    have p10 := (List.Perm.swap d.1 d.2 [a.2, c.2]).cons a.1
    have p11 := ((List.Perm.swap a.2 d.2 [c.2]).cons d.1).cons a.1
    have p12 := (List.Perm.swap a.2 d.1 [d.2, c.2]).cons a.1
    have p13 := ha.append (List.Perm.refl [d.1, d.2, c.2])
    have p14 := (List.Perm.refl [x0, x1]).append (hd.append (List.Perm.refl [c.2]))
    have p15 := (((List.Perm.swap c.2 b.1 []).cons c.1).cons x1).cons x0
    have p16 := (List.Perm.refl [x0, x1]).append (hc.append (List.Perm.refl [b.1]))
    have p17 := (List.Perm.refl [x0, x1, x2]).append ((List.Perm.swap b.1 b.2 []).trans hb)
    exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans
      (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans
        (p16.trans p17))))))))))))))))
  refine ⟨hperm, fun hx3 hx4 => ?_, fun hx4 => ?_⟩
  · have hb_eq : egCas2 x3 x4 = (0xFFFFFFFF#32, 0xFFFFFFFF#32) := eg_cas2_max_both hx3 hx4
    have hc4 := eg_cas2_max_right (a := x2) (congrArg Prod.snd hb_eq)
    have hd3 := eg_cas2_max_right (a := (egCas2 x2 (egCas2 x3 x4).2).1)
      (congrArg Prod.fst hb_eq)
    have he4 := eg_cas2_max_right (a := (egCas2 x0 x1).2) hc4
    have hf3 := eg_cas2_max_right (a := (egCas2 x0 x1).1) hd3
    have hh3 := eg_cas2_max_right
      (a := (egCas2 (egCas2 x0 x1).2 (egCas2 x2 (egCas2 x3 x4).2).2).1) hf3
    exact ⟨hh3, he4⟩
  · have hb4 := eg_cas2_max_right (a := x3) hx4
    have hc4 := eg_cas2_max_right (a := x2) hb4
    exact eg_cas2_max_right (a := (egCas2 x0 x1).2) hc4

public theorem eg_cas9_u32_ok {cv : Nat} (_hcv : cv < 2 ^ 29)
    {usz x0 x1 x2 x3 x4 : BitVec 32} (hu3 : 3 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5)
    (hlt : ∀ r < usz.toNat, ([x0, x1, x2, x3, x4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    (hc3 : usz.toNat ≤ 3 → x3 = 0xFFFFFFFF#32 ∧ x4 = 0xFFFFFFFF#32)
    (hc4 : usz.toNat ≤ 4 → x4 = 0xFFFFFFFF#32) :
    let r := egCas9 x0 x1 x2 x3 x4
    r.1.toNat < 2 * cv ∧ r.2.1.toNat < 2 * cv ∧ r.2.2.1.toNat < 2 * cv ∧
    (4 ≤ usz.toNat → r.2.2.2.1.toNat < 2 * cv) ∧
    (5 ≤ usz.toNat → r.2.2.2.2.toNat < 2 * cv) := by
  intro r
  obtain ⟨hperm, hmax3, hmax4⟩ := eg_cas9_perm_max x0 x1 x2 x3 x4
  have hmem_all : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2],
      z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := fun z hz => by
    have := hperm.mem_iff.mp hz
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using this
  have hx0 : x0.toNat < 2 * cv := hlt 0 (by omega)
  have hx1 : x1.toNat < 2 * cv := hlt 1 (by omega)
  have hx2 : x2.toNat < 2 * cv := hlt 2 (by omega)
  by_cases h4 : 4 ≤ usz.toNat
  · by_cases h5 : 5 ≤ usz.toNat
    · have hx3 : x3.toNat < 2 * cv := hlt 3 (by omega)
      have hx4 : x4.toNat < 2 * cv := hlt 4 (by omega)
      have hall : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2], z.toNat < 2 * cv :=
        fun z hz => by rcases hmem_all z hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      exact ⟨hall _ (by simp), hall _ (by simp), hall _ (by simp),
        fun _ => hall _ (by simp), fun _ => hall _ (by simp)⟩
    · have hu4 : usz.toNat = 4 := by omega
      have he4_ff : r.2.2.2.2 = 0xFFFFFFFF#32 := hmax4 (hc4 (by omega))
      have hp4 : [r.1, r.2.1, r.2.2.1, r.2.2.2.1].Perm [x0, x1, x2, x3] := by
        have hperm' : ([r.1, r.2.1, r.2.2.1, r.2.2.2.1] ++ [0xFFFFFFFF#32]).Perm
            ([x0, x1, x2, x3] ++ [0xFFFFFFFF#32]) := by
          have hx4_ff := hc4 (by omega); subst hx4_ff
          dsimp only [r]; rw [he4_ff] at hperm
          simpa only [List.cons_append, List.nil_append] using hperm
        exact (List.perm_cons 0xFFFFFFFF#32).mp
          ((List.perm_append_singleton 0xFFFFFFFF#32
            [r.1, r.2.1, r.2.2.1, r.2.2.2.1]).symm.trans
            (hperm'.trans (List.perm_append_singleton 0xFFFFFFFF#32 [x0, x1, x2, x3])))
      have hx3 : x3.toNat < 2 * cv := hlt 3 (by omega)
      have hall4 : ∀ z ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1], z.toNat < 2 * cv := fun z hz => by
        rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using
          hp4.mem_iff.mp hz : z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3) with
          rfl | rfl | rfl | rfl <;> assumption
      exact ⟨hall4 _ (by simp), hall4 _ (by simp), hall4 _ (by simp),
        fun _ => hall4 _ (by simp), fun hc => absurd hc (by omega)⟩
  · have hu3_eq : usz.toNat = 3 := by omega
    obtain ⟨hx3_ff, hx4_ff⟩ := hc3 (by omega)
    obtain ⟨hh3_ff, he4_ff⟩ := hmax3 hx3_ff hx4_ff
    have hp3 : [r.1, r.2.1, r.2.2.1].Perm [x0, x1, x2] := by
      have hperm' : ([r.1, r.2.1, r.2.2.1, 0xFFFFFFFF#32] ++ [0xFFFFFFFF#32]).Perm
          ([x0, x1, x2, 0xFFFFFFFF#32] ++ [0xFFFFFFFF#32]) := by
        subst hx3_ff; subst hx4_ff
        dsimp only [r]; rw [hh3_ff, he4_ff] at hperm
        simpa only [List.cons_append, List.nil_append] using hperm
      have h4 : ([r.1, r.2.1, r.2.2.1] ++ [0xFFFFFFFF#32]).Perm
          ([x0, x1, x2] ++ [0xFFFFFFFF#32]) :=
        (List.perm_cons 0xFFFFFFFF#32).mp
          ((List.perm_append_singleton 0xFFFFFFFF#32
            [r.1, r.2.1, r.2.2.1, 0xFFFFFFFF#32]).symm.trans
            (hperm'.trans (List.perm_append_singleton 0xFFFFFFFF#32
              [x0, x1, x2, 0xFFFFFFFF#32])))
      exact (List.perm_cons 0xFFFFFFFF#32).mp
        ((List.perm_append_singleton 0xFFFFFFFF#32 [r.1, r.2.1, r.2.2.1]).symm.trans
          (h4.trans (List.perm_append_singleton 0xFFFFFFFF#32 [x0, x1, x2])))
    have hall3 : ∀ z ∈ [r.1, r.2.1, r.2.2.1], z.toNat < 2 * cv := fun z hz => by
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using
        hp3.mem_iff.mp hz : z = x0 ∨ z = x1 ∨ z = x2) with rfl | rfl | rfl <;> assumption
    exact ⟨hall3 _ (by simp), hall3 _ (by simp), hall3 _ (by simp),
      fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩

@[expose] public def egPass0C5Ok (cv : Nat) (usz c0 c1 c2 c3 c4 : BitVec 32) : Prop :=
  usz.toNat ≤ 5 →
  (∀ r < usz.toNat, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
  (usz.toNat ≤ 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
  (usz.toNat ≤ 4 → c4 = 0xFFFFFFFF#32)

@[expose] public def egPass0C5Step (cv : Nat) (usz lk c0 c1 c2 c3 c4 : BitVec 32)
    (a0 a1 a2 a3 a4 : BitVec 32) : Prop :=
  lk.toNat < 2 * cv ∧ egPass0C5Ok cv usz c0 c1 c2 c3 c4 →
  egPass0C5Ok cv (usz + 1#32) a0 a1 a2 a3 a4

public theorem eg_pass0_c5_init_ok (cv : Nat) :
    egPass0C5Ok cv 0#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0xFFFFFFFF#32 :=
  fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

public theorem eg_pass0_c5_step_upd {cv : Nat} {usz lk c0 c1 c2 c3 c4 : BitVec 32}
    (_hu_le : usz.toNat ≤ 1000001) :
    (usz = 0#32 → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 lk c1 c2 c3 c4) ∧
    (usz = 1#32 → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 lk c2 c3 c4) ∧
    (usz = 2#32 → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 lk c3 c4) ∧
    (usz = 3#32 → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 lk c4) ∧
    (usz = 4#32 → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 c3 lk) ∧
    (4 < usz.toNat → egPass0C5Step cv usz lk c0 c1 c2 c3 c4 c0 c1 c2 c3 c4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨_, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 1 := by simpa using hr
      rcases (by omega : r = 0) with rfl; exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 2 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact h0 0 (by decide)
      · exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, hc3, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 3 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact hlk,
      fun _ => hc3 (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, _, hc4⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 4 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact h0 2 (by decide)
      · exact hlk,
      fun h => absurd h (by decide), fun _ => hc4 (by decide)⟩
  · rintro rfl ⟨hlk, hpre⟩ _; obtain ⟨h0, _, _⟩ := hpre (by decide)
    exact ⟨fun r hr => by
      have hr' : r < 5 := by simpa using hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
        rfl | rfl | rfl | rfl | rfl
      · exact h0 0 (by decide)
      · exact h0 1 (by decide)
      · exact h0 2 (by decide)
      · exact h0 3 (by decide)
      · exact hlk,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · intro hgt _ hle; have : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
    omega

/-! ## 3. Small-Footprint Extract-Gates State & Arena Collection Helpers -/

/-- Small-footprint invariant preserved throughout `kissat_congruence_extract_gates`. -/
public structure EgInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  bounds : DenseHdrBounds h
  caps : CongCapBounds h
  arr_lens : ArrLensOk h congExtractGatesArrs vs
  arena_inv : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  watches : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
    vs.arena vs.watch_vec vs.watch_stk
  vals_sound : CongValsSound F_cur h.cur_vars.toNat vs.values
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  marks_clr : CongLitMarksClear h.max_vars.toNat vs.lit_mark
  lvl0 : h.cur_level = 0#64
  dense_nz : h.dense_mode ≠ 0#64

public theorem egInv_with_ws1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs)
    {ws1' : List (BitVec 32)} (hws1 : ws1'.length = 2 * h.max_vars.toNat) :
    EgInv F0 F_cur h (vs.set .work_stk1 ws1') :=
  { bounds := inv.bounds
    caps := inv.caps
    arr_lens := cg_arrLensOk_set inv.arr_lens hws1
    arena_inv := inv.arena_inv
    arena_nodup := inv.arena_nodup
    watches := inv.watches
    vals_sound := inv.vals_sound
    ext_sound := inv.ext_sound
    marks_clr := inv.marks_clr
    lvl0 := inv.lvl0
    dense_nz := inv.dense_nz }

public theorem egInv_with_ws2 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs)
    {ws2' : List (BitVec 32)} (hws2 : ws2'.length = 2 * h.max_vars.toNat) :
    EgInv F0 F_cur h (vs.set .work_stk2 ws2') :=
  { bounds := inv.bounds
    caps := inv.caps
    arr_lens := cg_arrLensOk_set inv.arr_lens hws2
    arena_inv := inv.arena_inv
    arena_nodup := inv.arena_nodup
    watches := inv.watches
    vals_sound := inv.vals_sound
    ext_sound := inv.ext_sound
    marks_clr := inv.marks_clr
    lvl0 := inv.lvl0
    dense_nz := inv.dense_nz }

public theorem egInv_with_tr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs)
    {tr' : List (BitVec 32)} (htr : tr'.length = 2 * h.max_vars.toNat) :
    EgInv F0 F_cur h (vs.set .tarjan_reach tr') :=
  { bounds := inv.bounds
    caps := inv.caps
    arr_lens := cg_arrLensOk_set inv.arr_lens htr
    arena_inv := inv.arena_inv
    arena_nodup := inv.arena_nodup
    watches := inv.watches
    vals_sound := inv.vals_sound
    ext_sound := inv.ext_sound
    marks_clr := inv.marks_clr
    lvl0 := inv.lvl0
    dense_nz := inv.dense_nz }

public theorem egInv_with_scr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs)
    {scr' : List (BitVec 32)} (hscr : scr'.length = h.scratch_cap.toNat) :
    EgInv F0 F_cur h (vs.set .scratch_buf scr') :=
  { bounds := inv.bounds
    caps := inv.caps
    arr_lens := cg_arrLensOk_set inv.arr_lens hscr
    arena_inv := inv.arena_inv
    arena_nodup := inv.arena_nodup
    watches := inv.watches
    vals_sound := inv.vals_sound
    ext_sound := inv.ext_sound
    marks_clr := inv.marks_clr
    lvl0 := inv.lvl0
    dense_nz := inv.dense_nz }

public theorem egInv_with_rr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs)
    {rr' : List (BitVec 32)} (hrr : rr'.length = h.red_cap.toNat) :
    EgInv F0 F_cur h (vs.set .red_refs rr') :=
  { bounds := inv.bounds
    caps := inv.caps
    arr_lens := cg_arrLensOk_set inv.arr_lens hrr
    arena_inv := inv.arena_inv
    arena_nodup := inv.arena_nodup
    watches := inv.watches
    vals_sound := inv.vals_sound
    ext_sound := inv.ext_sound
    marks_clr := inv.marks_clr
    lvl0 := inv.lvl0
    dense_nz := inv.dense_nz }

public theorem eg_arena0_mem {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena) :
    0 = h.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
  if h0 : 0 < h.arena_len.toNat then Or.inr (cg_arenaClauseRefs_zero_mem har h0)
  else Or.inl (by omega)

public theorem eg_clause_hdr_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs) {p : BitVec 64}
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hp_arr : p.toNat < vs.arena.length) (hp2_n : (p + 2#64).toNat = p.toNat + 2)
    (hp2_arr : (p + 2#64).toNat < vs.arena.length)
    (hng_red : (vs.arena[p.toNat]'hp_arr &&& 0x00480000#32) = 0#32) :
    arenaClauseGarb vs.arena p.toNat = false ∧
    arenaClauseSize vs.arena p.toNat = (vs.arena[(p + 2#64).toNat]'hp2_arr).toNat ∧
    p.toNat + 3 + (vs.arena[(p + 2#64).toNat]'hp2_arr).toNat ≤ vs.arena.length := by
  have hp_wf := inv.arena_inv.refs_wf p.toNat hp_ref
  have hng : arenaClauseGarb vs.arena p.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hp_arr, Option.getD_some]
    simp [bv32_and_garb_red_eq_zero hng_red]
  have hsz_p2 : vs.arena[(p + 2#64).toNat]'hp2_arr = vs.arena[p.toNat + 2]'(by omega) :=
    eg_list_getElem_congr hp2_n hp2_arr (by omega)
  have hsz_eq : arenaClauseSize vs.arena p.toNat = (vs.arena[(p + 2#64).toNat]'hp2_arr).toNat := by
    unfold arenaClauseSize
    rw [hsz_p2, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hbd : p.toNat + 3 + (vs.arena[(p + 2#64).toNat]'hp2_arr).toNat ≤ vs.arena.length := by
    have harl : vs.arena.length = h.arena_cap.toNat := inv.arr_lens .arena (by decide)
    have hale := inv.bounds.arena_len_le
    have hwf1 := hp_wf.2.2.1
    have hwf2 := hp_wf.2.2.2.1
    rw [← hsz_eq]; omega
  exact ⟨hng, hsz_eq, hbd⟩

public theorem eg_arena_next_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs) {p : BitVec 64}
    (hp_lt : p.toNat < h.arena_len.toNat)
    (hp_mem : p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    let np := (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
      (p.setWidth 32).toNat)).setWidth 64
    (p.setWidth 32).toNat = p.toNat ∧ np.toNat ≤ h.arena_len.toNat ∧
    (np.toNat = h.arena_len.toNat ∨ np.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
    p.toNat < np.toNat := by
  intro np
  have hac := inv.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hale := inv.bounds.arena_len_le
  have hp_ref := hp_mem.resolve_left (by omega)
  have hp_wf := inv.arena_inv.refs_wf p.toNat hp_ref
  have hp_tr : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  have hnp_bd := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat)
    (cref := p.toNat) hp_wf.1
  have hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat := by
    dsimp only [np]; rw [hp_tr, Common.bv32_setWidth64_toNat, bv32_ofNat_toNat (by omega)]
  refine ⟨hp_tr, by rw [hnp_n]; exact hnp_bd.2, ?_, ?_⟩
  · rw [hnp_n]; exact cg_arenaClauseRefs_next_or_end inv.arena_inv hp_ref
  · rw [hnp_n]; have := hp_wf.2.1; have := hp_wf.2.2.1; omega

public theorem eg_arena_np_toNat {ar : List (BitVec 32)} {alen : Nat} {p : BitVec 64}
    (hp_wf : p.toNat + 3 ≤ alen) (halen : alen < 2 ^ 32)
    (hptr : (p.setWidth 32).toNat = p.toNat) :
    ((BitVec.ofNat 32 (arenaNextOff ar alen (p.setWidth 32).toNat)).setWidth 64).toNat =
      arenaNextOff ar alen (p.setWidth 32).toNat := by
  rw [Common.bv32_setWidth64_toNat, hptr]
  have hbd := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := p.toNat) hp_wf
  exact bv32_ofNat_toNat (by omega)

public theorem eg_arena_lit_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (inv : EgInv F0 F_cur h vs) {p : BitVec 64} {sz_bv k : BitVec 32}
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs.arena.length)
    (hk_lt : k.toNat < sz_bv.toNat)
    (hp3k_n : (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat)
    (hp3k_arr : (p + 3#64 + k.setWidth 64).toNat < vs.arena.length) :
    let lk := vs.arena[(p + 3#64 + k.setWidth 64).toNat]'hp3k_arr
    lk = vs.arena[p.toNat + 3 + k.toNat]'(by omega) ∧
    lk.toNat < 2 * h.cur_vars.toNat ∧
    (lk.setWidth 64).toNat < vs.values.length ∧
    (vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
     vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
     vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8) := by
  intro lk
  have hlk_eq : lk = vs.arena[p.toNat + 3 + k.toNat]'(by omega) :=
    eg_list_getElem_congr hp3k_n hp3k_arr (by omega)
  have hlk_lt : lk.toNat < 2 * h.cur_vars.toNat := by
    have hmem_lk : lk.toNat ∈ arenaClauseLits vs.arena p.toNat := by
      unfold arenaClauseLits
      simp only [List.mem_map]; refine ⟨lk, ?_, rfl⟩
      have hget : ((vs.arena.drop (p.toNat + 3)).take
          (arenaClauseSize vs.arena p.toNat))[k.toNat]'(by
            simp [List.length_take, List.length_drop, hsz_eq]; omega) = lk := by
        simp [List.getElem_take, List.getElem_drop, hlk_eq]
      rw [← hget]; exact List.getElem_mem _
    exact inv.arena_inv.lits_lt p.toNat hp_ref hng lk.toNat hmem_lk
  have hcv_le := inv.bounds.cur_vars_le
  have hvals_l : vs.values.length = 2 * h.max_vars.toNat := inv.arr_lens .values (by decide)
  have hlk_v : (lk.setWidth 64).toNat < vs.values.length := by
    rw [Common.bv32_setWidth64_toNat]; omega
  refine ⟨hlk_eq, hlk_lt, hlk_v, ?_⟩
  rw [Common.bv32_setWidth64_toNat]; exact inv.vals_sound.domain lk.toNat hlk_lt

public theorem eg_collect_append_ok {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv p_n k_n usz_n : Nat} {ws2 : List (BitVec 32)} {idxs : List Nat} {lk : BitVec 32}
    (hu_ws2 : usz_n < ws2.length) (hbd_k : p_n + 3 + k_n < ar.length)
    (hlk_eq : lk = ar[p_n + 3 + k_n]'hbd_k)
    (hlk_lt : lk.toNat < 2 * cv)
    (hlt_u : ∀ j < usz_n, (ws2[j]?.getD 0#32).toNat < 2 * cv)
    (hid_len : idxs.length = usz_n) (hid_nd : idxs.Nodup)
    (hid_lt : ∀ q ∈ idxs, q < k_n)
    (hws2_map : ∀ j < usz_n, ws2[j]? = ar[p_n + 3 + (idxs[j]?.getD 0)]?)
    (hcov_k : ∀ q < k_n, q ∈ idxs ∨
      vals[(ar[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    let ws2' := ws2.set usz_n lk
    (∀ j < usz_n + 1, (ws2'[j]?.getD 0#32).toNat < 2 * cv) ∧
    (∃ idxs' : List Nat, idxs'.length = usz_n + 1 ∧ idxs'.Nodup ∧
      (∀ q ∈ idxs', q < k_n + 1) ∧
      (∀ j < usz_n + 1, ws2'[j]? = ar[p_n + 3 + (idxs'[j]?.getD 0)]?) ∧
      (∀ q < k_n + 1, q ∈ idxs' ∨
        vals[(ar[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)) := by
  intro ws2'; refine ⟨fun j hj => ?_, idxs ++ [k_n], by simp [hid_len], ?_, ?_, ?_, ?_⟩
  · dsimp only [ws2']; by_cases hju : j = usz_n
    · rw [hju, List.getElem?_set_self hu_ws2, Option.getD_some]; exact hlk_lt
    · rw [List.getElem?_set_ne (Ne.symm hju)]; exact hlt_u j (by omega)
  · rw [List.nodup_append]; refine ⟨hid_nd, by simp, fun q hq b hb _ => ?_⟩
    cases hb with
    | head => have := hid_lt q hq; omega
    | tail _ ht => cases ht
  · intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · have := hid_lt q hq; omega
    · omega
  · intro j hj; dsimp only [ws2']
    by_cases hju : j = usz_n
    · rw [hju, List.getElem?_set_self hu_ws2]
      have hid_e : (idxs ++ [k_n])[usz_n]? = some k_n := by
        rw [List.getElem?_append_right (by omega), hid_len, Nat.sub_self]; simp
      rw [hid_e, Option.getD_some, List.getElem?_eq_getElem hbd_k, hlk_eq]
    · rw [List.getElem?_set_ne (Ne.symm hju), List.getElem?_append_left (by omega)]
      exact hws2_map j (by omega)
  · intro q hq; simp only [List.mem_append, List.mem_singleton]
    by_cases hqk : q = k_n
    · rw [hqk]; exact Or.inl (Or.inr rfl)
    · rcases hcov_k q (by omega) with hin | hff
      · exact Or.inl (Or.inl hin)
      · exact Or.inr hff

public theorem eg_collect_negp_step {ws2 : List (BitVec 32)} {usz_n : Nat}
    {lk neg_p : BitVec 32} (hu_ws2 : usz_n < ws2.length)
    (hneg_u : (neg_p &&& 1#32).toNat = (List.range usz_n).foldl
      (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0) :
    ((if (lk &&& 1#32) != 0#32 then neg_p ^^^ 1#32 else neg_p) &&& 1#32).toNat =
      (List.range (usz_n + 1)).foldl
        (fun acc i => acc ^^^ (((ws2.set usz_n lk)[i]?.getD 0#32).toNat % 2)) 0 := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfold_eq : ∀ n ≤ usz_n,
      List.foldl (fun acc i => acc ^^^ (((ws2.set usz_n lk)[i]?.getD 0#32).toNat % 2))
        0 (List.range n) =
      List.foldl (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0 (List.range n) := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      congr 2; rw [List.getElem?_set_ne (by omega)]
  rw [hfold_eq usz_n (Nat.le_refl _), ← hneg_u, List.getElem?_set_self hu_ws2, Option.getD_some]
  exact eg_bv32_bit1_ne0_mod2

public theorem eg_collect_false_ok {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {p_n k_n : Nat} {idxs : List Nat} {lk : BitVec 32}
    (hbd_k : p_n + 3 + k_n < ar.length) (hlk_eq : lk = ar[p_n + 3 + k_n]'hbd_k)
    (hdom : vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
      vals[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
      vals[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8)
    (hnsgt : ¬ (0#32 : BitVec 32).slt
      ((vals[(lk.setWidth 64).toNat]?.getD 0#8).signExtend 32) = true)
    (hne0 : (vals[(lk.setWidth 64).toNat]?.getD 0#8).signExtend 32 ≠ 0#32)
    (hcov_k : ∀ q < k_n, q ∈ idxs ∨
      vals[(ar[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    ∀ q < k_n + 1, q ∈ idxs ∨
      vals[(ar[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  intro q hq
  by_cases hqk : q = k_n
  · rw [hqk]; right
    have hk_ar : ar[p_n + 3 + k_n]?.getD 0#32 = lk := by
      rw [List.getElem?_eq_getElem hbd_k, Option.getD_some, hlk_eq]
    rw [hk_ar, ← Common.bv32_setWidth64_toNat lk]
    exact bv8_dom_neg_of_not_pos_ne0 hdom hnsgt hne0
  · exact hcov_k q (by omega)

public theorem eg_clause_collect_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {p sz_n usz_n : Nat} {ws2 : List (BitVec 32)} {idxs : List Nat}
    (inv : EgInv F0 F_cur h vs)
    (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false)
    (hsz_eq : arenaClauseSize vs.arena p = sz_n)
    (hbd_sz : p + 3 + sz_n ≤ vs.arena.length)
    (hws2_le : usz_n ≤ ws2.length)
    (hid_len : idxs.length = usz_n) (hid_nd : idxs.Nodup) (hid_lt : ∀ q ∈ idxs, q < sz_n)
    (hws2_map : ∀ j < usz_n, ws2[j]? = vs.arena[p + 3 + (idxs[j]?.getD 0)]?)
    (hcov_k : ∀ q < sz_n, q ∈ idxs ∨
      vs.values[(vs.arena[p + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (∀ j < usz_n, ∀ j2 < usz_n, j ≠ j2 →
      (ws2[j]?.getD 0#32).toNat / 2 ≠ (ws2[j2]?.getD 0#32).toNat / 2) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range usz_n).map fun j => (ws2[j]?.getD 0#32).toNat)) := by
  have hcov_all : ∀ l ∈ arenaClauseLits vs.arena p,
      vs.values[l]?.getD 0#8 = 0xFF#8 ∨ l ∈
        ((List.range usz_n).map fun j => (ws2[j]?.getD 0#32).toNat) := by
    intro l hl
    unfold arenaClauseLits at hl; rw [hsz_eq] at hl
    rw [List.mem_map] at hl; obtain ⟨bv, hbv, rfl⟩ := hl
    obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hbv
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hq
    have hbd_q : p + 3 + q < vs.arena.length := by omega
    rw [List.getElem_take, List.getElem_drop] at hget
    rcases hcov_k q hq with hin | hff
    · right; obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hin
      have hj_u : j < usz_n := by omega
      have hm_j := hws2_map j hj_u
      have hid_j : (idxs[j]?.getD 0) = q := by
        rw [List.getElem?_eq_getElem hj, Option.getD_some, hgetj]
      rw [hid_j, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hbd_q, hget] at hm_j
      rw [List.mem_map]; refine ⟨j, List.mem_range.mpr hj_u, ?_⟩
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact congrArg BitVec.toNat (Option.some.inj hm_j)
    · left; rw [List.getElem?_eq_getElem hbd_q, Option.getD_some, hget] at hff; exact hff
  have hent_u := cg_unassigned_clause_entails inv.arena_inv inv.vals_sound hp_ref hng hcov_all
  have hnd_u : (idxs.map fun q => (vs.arena[p + 3 + q]?.getD 0#32).toNat / 2).Nodup := by
    have hnd_sp := inv.arena_nodup p hp_ref hng
    have har_lits : arenaClauseLits vs.arena p =
        ((List.range sz_n).map fun q => (vs.arena[p + 3 + q]?.getD 0#32).toNat) := by
      unfold arenaClauseLits; rw [hsz_eq]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
        exact Nat.min_eq_left (by omega)
      · intro q hq _
        simp only [List.length_map, List.length_take, List.length_drop] at hq
        rw [Nat.min_eq_left (by omega)] at hq
        have hbd_q : p + 3 + q < vs.arena.length := by omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
        rw [List.getElem?_eq_getElem hbd_q, Option.getD_some]
    rw [har_lits, List.map_map] at hnd_sp
    exact eg_list_nodup_filter_map (fun q => (vs.arena[p + 3 + q]?.getD 0#32).toNat / 2)
      hnd_sp hid_nd hid_lt (fun _ => rfl)
  refine ⟨fun j hj j2 hj2 hne => ?_, hent_u⟩
  rw [hws2_map j hj, hws2_map j2 hj2]
  have hind := eg_nodup_getElem_inj hnd_u j j2 (by simp [hid_len, hj]) (by simp [hid_len, hj2])
  intro heq
  have hij1 : idxs[j]?.getD 0 = idxs[j]'(by simp [hid_len, hj]) := by
    rw [List.getElem?_eq_getElem (by simp [hid_len, hj]), Option.getD_some]
  have hij2 : idxs[j2]?.getD 0 = idxs[j2]'(by simp [hid_len, hj2]) := by
    rw [List.getElem?_eq_getElem (by simp [hid_len, hj2]), Option.getD_some]
  rw [hij1, hij2] at heq
  exact hne (hind (by simp only [List.getElem_map]; exact heq))

public theorem eg_rr_push_ok {ar : List (BitVec 32)} {alen : Nat} {rr : List (BitVec 32)}
    {wn p : BitVec 64} (hwn_rr : wn.toNat < rr.length) (hp_tr : (p.setWidth 32).toNat = p.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar alen)
    (hrr_p : ∀ idx < wn.toNat, (rr[idx]?.getD 0#32).toNat ∈ arenaClauseRefs ar alen) :
    ∀ idx < wn.toNat + 1,
      ((rr.set wn.toNat (p.setWidth 32))[idx]?.getD 0#32).toNat ∈ arenaClauseRefs ar alen := by
  intro idx hidx
  by_cases hidx_w : idx = wn.toNat
  · rw [hidx_w, List.getElem?_set_self hwn_rr, Option.getD_some, hp_tr]; exact hp_ref
  · rw [List.getElem?_set_ne (Ne.symm hidx_w)]; exact hrr_p idx (by omega)

public theorem eg_clht_frame_scr {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)}
    {ht_off ht_sz : Nat} (hht : CongClHtInv h vs ht_off ht_sz)
    (hscr : ∀ idx, ht_off ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) :
    CongClHtInv h (vs.set .scratch_buf scr') ht_off ht_sz := by
  intro h64
  obtain ⟨hbd, hpow, ⟨e, he, hemp⟩, hrefs⟩ := hht h64
  refine ⟨hbd, hpow, ⟨e, he, ?_⟩, fun idx hidx => ?_⟩
  · change scr'[ht_off + e]? = some 0xFFFFFFFF#32
    rw [hscr (ht_off + e) (by omega)]; exact hemp
  · change (let cr := scr'[ht_off + idx]?.getD 0xFFFFFFFF#32;
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    dsimp only; rw [hscr (ht_off + idx) (by omega)]
    exact hrefs idx hidx

public theorem eg_vals_nsgt {vals : List (BitVec 8)} {i1 i2 : Nat}
    {hi1 : i1 < vals.length} (hi2 : i2 < vals.length) (heq : i1 = i2)
    (hc : (0#32 : BitVec 32).slt ((vals[i1]'hi1).signExtend 32) = false) :
    ¬ (0#32 : BitVec 32).slt ((vals[i2]?.getD 0#8).signExtend 32) = true := by
  subst heq; rw [List.getElem?_eq_getElem hi2, Option.getD_some, hc]; decide

public theorem eg_vals_ne0 {vals : List (BitVec 8)} {i1 i2 : Nat}
    {hi1 : i1 < vals.length} (hi2 : i2 < vals.length) (heq : i1 = i2)
    (hc : (vals[i1]'hi1).signExtend 32 ≠ 0#32) :
    (vals[i2]?.getD 0#8).signExtend 32 ≠ 0#32 := by
  subst heq; rw [List.getElem?_eq_getElem hi2, Option.getD_some]; exact hc

/-! ## 4. Invariant Definitions & `ArrSet` Carve/Scan Separation -/

@[expose] public def eg_scan_mem (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆
  array (t := i8) h.values vs.values ⋆
  array (t := i32) h.work_stk1 vs.work_stk1 ⋆
  array (t := i32) h.work_stk2 vs.work_stk2 ⋆
  array (t := i32) h.red_refs vs.red_refs ⋆
  array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
  array (t := i32) h.scratch_buf vs.scratch_buf ⋆
  ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs

public theorem eg_mem_eq_scan (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs = eg_scan_mem h vs := by
  let sub : List ArrayFieldTag :=
    [.arena, .values, .work_stk1, .work_stk2, .red_refs, .tarjan_reach, .scratch_buf]
  have hsub : sub ⊆ congExtractGatesArrs := by decide
  have hnd : sub.Nodup := by decide
  rw [ArrSet.carve (h := h) (as := congExtractGatesArrs) sub hsub
    congExtractGatesArrs_nodup hnd]
  have hf : congExtractGatesArrs.filter (· ∉ sub) =
      [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] := by decide
  rw [hf]
  unfold eg_scan_mem
  simp only [sub, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  ac_rfl

@[expose] public def egPass0Inv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (ar_init : List (BitVec 32)) (g_start g_cap ht_sz ht_lim rsz : BitVec 64)
    (R : Mem 64 → Prop) (ht_cnt p0 : BitVec 64) (mp : Mem 64) : Prop :=
  p0.toNat ≤ h.arena_len.toNat ∧
  (p0.toNat = h.arena_len.toNat ∨ p0.toNat ∈ arenaClauseRefs ar_init h.arena_len.toNat) ∧
  ∃ vs0 : ArrVals,
    EgInv F0 F_cur h vs0 ∧
    vs0.arena = ar_init ∧
    (∀ idx < g_start.toNat, vs0.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
    CongClHtInv h vs0 g_cap.toNat ht_sz.toNat ∧
    (64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat) ∧
    CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp

@[expose] public def egPass0Inv' (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs1 : ArrVals) (g_start g_cap ht_sz ht_lim rsz : BitVec 64)
    (R : Mem 64 → Prop) (ht_cnt p0 : BitVec 64) (mp : Mem 64) : Prop :=
  p0.toNat ≤ h.arena_len.toNat ∧
  (p0.toNat = h.arena_len.toNat ∨ p0.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
  ∃ vs0 : ArrVals,
    EgInv F0 F_cur h vs0 ∧
    vs0.arena = vs1.arena ∧
    vs0.values = vs1.values ∧
    vs0.watch_vec = vs1.watch_vec ∧
    vs0.watch_stk = vs1.watch_stk ∧
    (∀ idx < g_start.toNat, vs0.scratch_buf[idx]? = vs1.scratch_buf[idx]?) ∧
    CongClHtInv h vs0 g_cap.toNat ht_sz.toNat ∧
    (64 ≤ ht_sz.toNat → ht_cnt.toNat ≤ ht_lim.toNat ∧
      ht_sz.toNat ≤ ht_cnt.toNat + egHtEmptyCnt vs0.scratch_buf g_cap.toNat ht_sz.toNat) ∧
    CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp

@[expose] public def egPass1Inv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs1 : ArrVals) (g_start g_cap ht_sz : BitVec 64)
    (R : Mem 64 → Prop) (p gl wn rsz : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ vp : ArrVals,
    EgInv F0 F_cur h vp ∧
    vp.arena = vs1.arena ∧ vp.values = vs1.values ∧
    vp.watch_vec = vs1.watch_vec ∧ vp.watch_stk = vs1.watch_stk ∧
    p.toNat ≤ h.arena_len.toNat ∧
    (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
    g_start.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧ wn.toNat ≤ h.red_cap.toNat ∧
    (∀ idx < wn.toNat, (vp.red_refs[idx]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h.arena_len.toNat) ∧
    CongClHtInv h vp g_cap.toNat ht_sz.toNat ∧
    CongGateSeqOk 64 F_cur h.cur_vars.toNat vp.scratch_buf gl.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vp ⋆ R) mp

@[expose] public def egPass2Inv (hp : BitVec 64) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs1 vp1 : ArrVals) (g_start g_cap wn : BitVec 64)
    (R : Mem 64 → Prop) (gl wi rsz : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ vp : ArrVals,
    EgInv F0 F_cur h vp ∧
    vp.arena = vs1.arena ∧ vp.values = vs1.values ∧
    vp.watch_vec = vs1.watch_vec ∧ vp.watch_stk = vs1.watch_stk ∧
    vp.red_refs = vp1.red_refs ∧
    wi.toNat ≤ wn.toNat ∧ g_start.toNat ≤ gl.toNat ∧ gl.toNat ≤ g_cap.toNat ∧
    CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vp.scratch_buf gl.toNat 0 ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vp ⋆ R) mp

@[expose] public def egCollectBase (max_vars cv : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (p_n sz_n : Nat) (usz k : BitVec 32)
    (ws2 : List (BitVec 32)) : Prop :=
  ws2.length = 2 * max_vars ∧ k.toNat ≤ sz_n ∧
  usz.toNat ≤ 1000001 ∧ usz.toNat ≤ k.toNat ∧ usz.toNat ≤ cv ∧
  (∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cv) ∧
  (∃ idxs : List Nat, idxs.length = usz.toNat ∧ idxs.Nodup ∧
    (∀ q ∈ idxs, q < k.toNat) ∧
    (∀ j < usz.toNat, ws2[j]? = ar[p_n + 3 + (idxs[j]?.getD 0)]?) ∧
    (∀ q < k.toNat, q ∈ idxs ∨
      vals[(ar[p_n + 3 + q]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8))

@[expose] public def egCollectDone (F_cur : List (List Nat)) (cv : Nat) (usz : BitVec 32)
    (ws2 : List (BitVec 32)) : Prop :=
  usz.toNat ≤ 1000001 ∧ usz.toNat ≤ cv ∧
  (∀ j < usz.toNat, (ws2[j]?.getD 0#32).toNat < 2 * cv) ∧
  (∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
    (ws2[j]?.getD 0#32).toNat / 2 ≠ (ws2[j2]?.getD 0#32).toNat / 2) ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause
    ((List.range usz.toNat).map fun j => (ws2[j]?.getD 0#32).toNat))

@[expose] public def egNegPBit (ws2 : List (BitVec 32)) (u np : BitVec 32) : Prop :=
  (np &&& 1#32).toNat = (List.range u.toNat).foldl
    (fun acc i => acc ^^^ ((ws2[i]?.getD 0#32).toNat % 2)) 0

public theorem eg_collect_init {max_vars cv : Nat} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {p_n sz_n : Nat} {ws2 : List (BitVec 32)}
    (hws2 : ws2.length = 2 * max_vars) :
    egCollectBase max_vars cv ar vals p_n sz_n 0#32 0#32 ws2 :=
  ⟨hws2, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, (fun _ h => by cases h),
   ⟨[], rfl, .nil, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## 5. Callee Wrappers (`count_binaries`, `arena_next`, `extract_and`, `try_xor_ite`, `xor_k`) -/

private theorem eg_carve_countBins (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs =
      (ArrSet h congCountBinsArrs vs ⋆
       ArrSet h (congExtractGatesArrs.filter (· ∉ congCountBinsArrs)) vs) :=
  ArrSet.carve congCountBinsArrs congCountBinsArrs_sub_extractGates
    congExtractGatesArrs_nodup congCountBinsArrs_nodup

private theorem eg_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       ArrSet h (congExtractGatesArrs.filter (· ∉ [.arena])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractGatesArrs) (vs := vs) [.arena]
    (by decide) congExtractGatesArrs_nodup (by decide)
  rw [h1]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, sep_emp]
  rfl

private theorem eg_carve_extractAnd (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs =
      (ArrSet h congExtractAndArrs vs ⋆
       ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractAndArrs)) vs) :=
  ArrSet.carve congExtractAndArrs congExtractAndArrs_sub_extractGates
    congExtractGatesArrs_nodup congExtractAndArrs_nodup

private theorem eg_carve_hasClauseK (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs =
      (ArrSet h congHasClauseKArrs vs ⋆
       ArrSet h (congExtractGatesArrs.filter (· ∉ congHasClauseKArrs)) vs) :=
  ArrSet.carve congHasClauseKArrs congHasClauseKArrs_sub_extractGates
    congExtractGatesArrs_nodup congHasClauseKArrs_nodup

private theorem eg_carve_extractXorK (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractGatesArrs vs =
      (ArrSet h congExtractXorKArrs vs ⋆
       ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractXorKArrs)) vs) :=
  ArrSet.carve congExtractXorKArrs congExtractXorKArrs_sub_extractGates
    congExtractGatesArrs_nodup congExtractXorKArrs_nodup

public theorem eg_call_countBins {Γ : Env}
    (hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [] → Expr Val Cont bs}
    (inv : EgInv F0 F_cur h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hcont : ∀ (ws1' : List (BitVec 32)) (m' : Mem 64),
      let vs' := vs.set .work_stk1 ws1'
      ws1'.length = 2 * h.max_vars.toNat →
      EgInv F0 F_cur h vs' →
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "kissat_congruence_count_binaries"
      (Arg.var hp, ()) cont) m := by
  have hwb : WatchHdrBounds h := cg_watchHdrBounds_of_denseHdr inv.bounds
  have hwt_bd : ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wcap.toNat := fun l hl => by
    have hwt := inv.watches; unfold ModeWatchesInv at hwt
    split at hwt
    · exact Nat.le_trans (hwt.layout.bounds l hl) inv.bounds.wlen_le
    · exact Nat.le_trans (hwt.layout.bounds l hl) inv.bounds.wlen_le
  have hm_cb : (Eq (h.At hp) ⋆ ArrSet h congCountBinsArrs vs ⋆
      (ArrSet h (congExtractGatesArrs.filter (· ∉ congCountBinsArrs)) vs ⋆ R)) m := by
    rw [eg_carve_countBins] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hCountBins
  refine ⟨h, vs, _, hwb, arrLensOk_mono congCountBinsArrs_sub_extractGates inv.arr_lens,
    hwt_bd, hm_cb, ?_⟩
  intro ws1' m' hws1' hm'
  let vs' := vs.set .work_stk1 ws1'
  have hm_pack : (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' := by
    have hcb_eq : ArrSet h congCountBinsArrs (vs.set .work_stk1 ws1') =
        ArrSet h congCountBinsArrs vs' := rfl
    have hrest : ArrSet h (congExtractGatesArrs.filter (· ∉ congCountBinsArrs)) vs =
        ArrSet h (congExtractGatesArrs.filter (· ∉ congCountBinsArrs)) vs' :=
      ArrSet.congr_vals fun a ha => by
        have hf : a ∉ congCountBinsArrs := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
        cases a <;> first
          | exact absurd (by decide : ArrayFieldTag.work_stk1 ∈ congCountBinsArrs) hf
          | rfl
    rw [eg_carve_countBins, ← hcb_eq, ← hrest]
    exact sep_cast hm' (by ac_rfl)
  exact hcont ws1' m' hws1' (egInv_with_ws1 inv hws1') hm_pack

public theorem eg_call_arenaNext {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp rsz : BitVec 64} {cref : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i32] → Expr Val Cont bs}
    (inv : EgInv F0 F_cur h vs)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hcont :
      wp Γ Q X (cont (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()))
        m) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) cont) m := by
  let h_cur := h.set_res_sz rsz
  have hcfg : h.CfgEq h_cur := rfl
  have har_len : vs.arena.length = h_cur.arena_cap.toNat := inv.arr_lens .arena (by decide)
  have hok : ArenaOk h_cur vs.arena :=
    cg_arenaOk_of_dense (cg_denseHdrBounds_of_same inv.bounds hcfg rfl rfl rfl rfl rfl) har_len
  have hm_ar : (Eq (h_cur.At hp) ⋆ array (t := i32) h_cur.arena vs.arena ⋆
      (ArrSet h (congExtractGatesArrs.filter (· ∉ [.arena])) vs ⋆ R)) m := by
    rw [eg_carve_arena] at hm
    exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
  exact ⟨h_cur, vs.arena, _, hok, hm_ar, by cases h; exact hcont⟩

public theorem eg_call_extractAnd {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {maxA : Nat} {hp rsz g_len g_cap tick_lim : BitVec 64} {usz : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hmaxA : maxA ≤ congAndArityMax) (inv : EgInv F0 F_cur h vs)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hlt : ∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hdiff : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)))
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hcont : ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      vs'.red_refs = vs.red_refs →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (ret, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64, i64, i64]) (bs := [i64])
      "kissat_congruence_extract_and_clause"
      (Arg.var hp, Arg.var usz, Arg.var g_len, Arg.var g_cap, Arg.var tick_lim, ()) cont) m := by
  let h_cur := h.set_res_sz rsz
  have hcfg : h.CfgEq h_cur := rfl
  have hwb : WatchHdrBounds h_cur :=
    cg_watchHdrBounds_of_denseHdr (cg_denseHdrBounds_of_same inv.bounds hcfg rfl rfl rfl rfl rfl)
  have hcb : CongCapBounds h_cur := cg_congCapBounds_of_cfgEq inv.caps hcfg
  have hlen_ea : ArrLensOk h_cur congExtractAndArrs vs :=
    eg_arrLensOk_congr_hdr hcfg (arrLensOk_mono congExtractAndArrs_sub_extractGates inv.arr_lens)
  have hm_ea : (Eq (h_cur.At hp) ⋆ ArrSet h_cur congExtractAndArrs vs ⋆
      (ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractAndArrs)) vs ⋆ R)) m := by
    rw [eg_carve_extractAnd] at hm
    rw [ArrSet.congr_hdr hcfg]
    exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hExtAnd
  refine ⟨maxA, F_cur, h_cur, h.arena_len.toNat, vs.arena, vs, _,
    hmaxA, hwb, hcb, hlen_ea, inv.watches, inv.marks_clr, husz3, husz_maxA, husz_cv,
    hg_le, hg_cap, hseq, hlt, hdiff, hent, hm_ea, ?_⟩
  intro ret rsz' tmp' lm' mclr' wsort' scr' m' _h_sub' _vs_sub' hlen' hmk' hlo hhi hpre hpost
    hseq' hm'
  let vs_sub := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
    .wsort wsort').set .scratch_buf scr'
  let vs' := cgOverlay congExtractAndArrs vs_sub vs
  have hhrs : h_cur.set_res_sz rsz' = h.set_res_sz rsz' := by cases h; rfl
  change ArrLensOk (h.set_res_sz rsz') congExtractAndArrs vs_sub at hlen'
  change CongLitMarksClear (h.set_res_sz rsz').max_vars.toNat lm' at hmk'
  change (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet (h.set_res_sz rsz') congExtractAndArrs
    vs_sub ⋆ (ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractAndArrs)) vs ⋆ R)) m' at hm'
  have heq_sub : ∀ a ∈ congExtractAndArrs, vs' a = vs_sub a := fun a ha => cgOverlay_mem ha
  have hna_ar : ArrayFieldTag.arena ∉ congExtractAndArrs := by decide
  have hna_va : ArrayFieldTag.values ∉ congExtractAndArrs := by decide
  have hna_rr : ArrayFieldTag.red_refs ∉ congExtractAndArrs := by decide
  have har' : vs'.arena = vs.arena := by
    change vs' .arena = vs .arena; rw [cgOverlay_not_mem hna_ar]
  have hva' : vs'.values = vs.values := by
    change vs' .values = vs .values; rw [cgOverlay_not_mem hna_va]
  have hrr' : vs'.red_refs = vs.red_refs := by
    change vs' .red_refs = vs .red_refs; rw [cgOverlay_not_mem hna_rr]
  have hwv' : vs'.watch_vec = vs.watch_vec := by
    change vs' .watch_vec = vs .watch_vec; rw [heq_sub .watch_vec (by decide)]; rfl
  have hws' : vs'.watch_stk = vs.watch_stk := by
    change vs' .watch_stk = vs .watch_stk; rw [heq_sub .watch_stk (by decide)]; rfl
  have hws1' : vs'.work_stk1 = vs.work_stk1 := by
    change vs' .work_stk1 = vs .work_stk1; rw [heq_sub .work_stk1 (by decide)]; rfl
  have hws2' : vs'.work_stk2 = vs.work_stk2 := by
    change vs' .work_stk2 = vs .work_stk2; rw [heq_sub .work_stk2 (by decide)]; rfl
  have hlm' : vs'.lit_mark = lm' := by
    change vs' .lit_mark = lm'; rw [heq_sub .lit_mark (by decide)]; rfl
  have hscr' : vs'.scratch_buf = scr' := by
    change vs' .scratch_buf = scr'; rw [heq_sub .scratch_buf (by decide)]; rfl
  have hlen_full : ArrLensOk h congExtractGatesArrs vs' :=
    eg_arrLensOk_congr_hdr (by cases h; rfl : (h.set_res_sz rsz').CfgEq h)
      (cgOverlay_arrLensOk (by cases h; rfl) hlen' inv.arr_lens)
  have inv' : EgInv F0 F_cur h vs' :=
    { bounds := inv.bounds
      caps := inv.caps
      arr_lens := hlen_full
      arena_inv := by rw [har']; exact inv.arena_inv
      arena_nodup := by rw [har']; exact inv.arena_nodup
      watches := by rw [har', hwv', hws']; exact inv.watches
      vals_sound := by rw [hva']; exact inv.vals_sound
      ext_sound := inv.ext_sound
      marks_clr := by rw [hlm']; exact hmk'
      lvl0 := inv.lvl0
      dense_nz := inv.dense_nz }
  have hm_pack : (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractAndArrs)) vs =
        ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractAndArrs)) vs' :=
      ArrSet.congr_vals fun a ha => by
        have hf : a ∉ congExtractAndArrs := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
        exact (cgOverlay_not_mem hf).symm
    have hcarve_sub : ArrSet (h.set_res_sz rsz') congExtractAndArrs vs_sub =
        ArrSet h congExtractAndArrs vs' := by
      rw [ArrSet.congr_hdr (by cases h; rfl : (h.set_res_sz rsz').CfgEq h)]
      exact ArrSet.congr_vals fun a ha => (cgOverlay_mem ha).symm
    rw [eg_carve_extractAnd, ← hcarve_sub, ← hrest]
    exact sep_cast hm' (by ac_rfl)
  exact hcont ret rsz' vs' m' inv' har' hva' hwv' hws' hws1' hws2' hrr' hlo hhi
    (fun idx hidx => by rw [hscr']; exact hpre idx hidx)
    (fun idx hidx => by rw [hscr']; exact hpost idx hidx)
    (by rw [hscr']; exact hseq') hm_pack

public theorem eg_call_tryXorIte {Γ : Env}
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    {maxA : Nat} {hp rsz g_len g_cap ht_off ht_sz : BitVec 64} {a b cl : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hmaxA : 2 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax) (inv : EgInv F0 F_cur h vs)
    (ha : a.toNat < 2 * h.cur_vars.toNat) (hb : b.toNat < 2 * h.cur_vars.toNat)
    (hc : cl.toNat < 2 * h.cur_vars.toNat)
    (hab : a.toNat / 2 ≠ b.toNat / 2) (hac : a.toNat / 2 ≠ cl.toNat / 2)
    (hbc : b.toNat / 2 ≠ cl.toNat / 2)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat]))
    (hg5 : g_len.toNat + 5 ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hg_ht : g_cap.toNat ≤ ht_off.toNat)
    (hht : CongClHtInv h vs ht_off.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hcont : ∀ (ret : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      vs'.red_refs = vs.red_refs → vs'.tarjan_reach = vs.tarjan_reach →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongClHtInv h vs' ht_off.toNat ht_sz.toNat →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (ret, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i32, i64, i64, i64]) (bs := [i64])
      "kissat_congruence_try_xor_ite"
      (Arg.var hp, Arg.var (a.setWidth 64 ||| (b.setWidth 64 <<< 32)), Arg.var cl,
       Arg.var (g_len ||| (g_cap <<< 32)), Arg.var ht_off, Arg.var ht_sz, ()) cont) m := by
  let h_cur := h.set_res_sz rsz
  have hcfg : h.CfgEq h_cur := rfl
  have hsc := inv.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hdb : DenseHdrBounds h_cur := cg_denseHdrBounds_of_same inv.bounds hcfg rfl rfl rfl rfl rfl
  have hcb : CongCapBounds h_cur := cg_congCapBounds_of_cfgEq inv.caps hcfg
  have hlen_hk : ArrLensOk h_cur congHasClauseKArrs vs :=
    eg_arrLensOk_congr_hdr hcfg (arrLensOk_mono congHasClauseKArrs_sub_extractGates inv.arr_lens)
  have hm_hk : (Eq (h_cur.At hp) ⋆ ArrSet h_cur congHasClauseKArrs vs ⋆
      (ArrSet h (congExtractGatesArrs.filter (· ∉ congHasClauseKArrs)) vs ⋆ R)) m := by
    rw [eg_carve_hasClauseK] at hm
    rw [ArrSet.congr_hdr hcfg]
    exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hTryXorIte
  dsimp only [congTryXorIteSpec]
  rw [eg_pack32_lo, eg_pack32_hi, eg_pack64_lo (by omega), eg_pack64_hi (by omega) (by omega)]
  refine ⟨maxA, F0, F_cur, h_cur, vs, _, hmaxA, hmaxA_hi, hdb, hcb, hlen_hk,
    inv.arena_inv, inv.arena_nodup, inv.watches, inv.vals_sound.domain, inv.vals_sound.false_sound,
    inv.ext_sound, inv.marks_clr, inv.lvl0, ha, hb, hc, hab, hac, hbc, hent, hg5, hgcap, hht,
    hseq, hm_hk, ?_⟩
  intro ret tmp' lm' scr' m' htl' hlml' hscrl' hmk' hlo hhi hpre hpost hseq' hm'
  let vs_sub := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
  let vs' := cgOverlay congHasClauseKArrs vs_sub vs
  have heq_sub : ∀ x ∈ congHasClauseKArrs, vs' x = vs_sub x := fun x hx => cgOverlay_mem hx
  have hlen_sub : ArrLensOk h_cur congHasClauseKArrs vs_sub := by
    intro x hx; cases x <;> first
      | (change tmp'.length = _; exact htl')
      | (change lm'.length = _; exact hlml')
      | (change scr'.length = _; exact hscrl')
      | exact hlen_hk _ hx
  have hlen_full : ArrLensOk h congExtractGatesArrs vs' :=
    eg_arrLensOk_congr_hdr (by cases h; rfl : h_cur.CfgEq h)
      (cgOverlay_arrLensOk (by cases h; rfl) hlen_sub inv.arr_lens)
  have har' : vs'.arena = vs.arena := by
    change vs' .arena = vs .arena; rw [heq_sub .arena (by decide)]; rfl
  have hva' : vs'.values = vs.values := by
    change vs' .values = vs .values; rw [heq_sub .values (by decide)]; rfl
  have hwv' : vs'.watch_vec = vs.watch_vec := by
    change vs' .watch_vec = vs .watch_vec; rw [heq_sub .watch_vec (by decide)]; rfl
  have hws' : vs'.watch_stk = vs.watch_stk := by
    change vs' .watch_stk = vs .watch_stk; rw [heq_sub .watch_stk (by decide)]; rfl
  have hws1' : vs'.work_stk1 = vs.work_stk1 := cgOverlay_not_mem (a := .work_stk1) (by decide)
  have hws2' : vs'.work_stk2 = vs.work_stk2 := cgOverlay_not_mem (a := .work_stk2) (by decide)
  have hrr' : vs'.red_refs = vs.red_refs := cgOverlay_not_mem (a := .red_refs) (by decide)
  have htr' : vs'.tarjan_reach = vs.tarjan_reach :=
    cgOverlay_not_mem (a := .tarjan_reach) (by decide)
  have hlm' : vs'.lit_mark = lm' := by
    change vs' .lit_mark = lm'; rw [heq_sub .lit_mark (by decide)]; rfl
  have hscr' : vs'.scratch_buf = scr' := by
    change vs' .scratch_buf = scr'; rw [heq_sub .scratch_buf (by decide)]; rfl
  have inv' : EgInv F0 F_cur h vs' :=
    { bounds := inv.bounds
      caps := inv.caps
      arr_lens := hlen_full
      arena_inv := by rw [har']; exact inv.arena_inv
      arena_nodup := by rw [har']; exact inv.arena_nodup
      watches := by rw [har', hwv', hws']; exact inv.watches
      vals_sound := by rw [hva']; exact inv.vals_sound
      ext_sound := inv.ext_sound
      marks_clr := by rw [hlm']; exact hmk'
      lvl0 := inv.lvl0
      dense_nz := inv.dense_nz }
  have hht' : CongClHtInv h vs' ht_off.toNat ht_sz.toNat := by
    intro h64; obtain ⟨h1, h2, ⟨e, he, hemp⟩, hrefs⟩ := hht h64
    refine ⟨h1, h2, ⟨e, he, by rw [hscr', hpost (ht_off.toNat + e) (by omega)]; exact hemp⟩,
      fun idx hidx => by
        dsimp only; rw [hscr', har', hpost (ht_off.toNat + idx) (by omega)]
        exact hrefs idx hidx⟩
  have hm_pack : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congExtractGatesArrs.filter (· ∉ congHasClauseKArrs)) vs =
        ArrSet h (congExtractGatesArrs.filter (· ∉ congHasClauseKArrs)) vs' :=
      ArrSet.congr_vals fun x hx => by
        have hf : x ∉ congHasClauseKArrs := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hx).2
        exact (cgOverlay_not_mem hf).symm
    have hcarve_sub : ArrSet h_cur congHasClauseKArrs vs_sub =
        ArrSet h congHasClauseKArrs vs' := by
      rw [ArrSet.congr_hdr (by cases h; rfl : h_cur.CfgEq h)]
      exact ArrSet.congr_vals fun x hx => (cgOverlay_mem hx).symm
    rw [eg_carve_hasClauseK, ← hcarve_sub, ← hrest]
    exact sep_cast hm' (by ac_rfl)
  exact hcont ret vs' m' inv' har' hva' hwv' hws' hws1' hws2' hrr' htr' hlo hhi
    (fun idx hidx => by rw [hscr']; exact hpre idx hidx)
    (fun idx hidx => by rw [hscr']; exact hpost idx hidx)
    hht' (by rw [hscr']; exact hseq') hm_pack

public theorem eg_call_extractXorK {Γ : Env}
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec)
    {maxA : Nat} {hp rsz g_len g_cap ht_off ht_sz : BitVec 64} {usz neg_p : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hmaxA : 4 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax) (inv : EgInv F0 F_cur h vs)
    (hu4 : 4 ≤ usz.toNat) (hu5 : usz.toNat ≤ 5) (hucv : usz.toNat ≤ h.cur_vars.toNat)
    (hgl : g_len.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hg_ht : g_cap.toNat ≤ ht_off.toNat)
    (hht : CongClHtInv h vs ht_off.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hlt : ∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hneg : egNegPBit vs.work_stk2 usz neg_p)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)))
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hcont : ∀ (ret : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      vs'.red_refs = vs.red_refs →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongClHtInv h vs' ht_off.toNat ht_sz.toNat →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (cont (ret, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "kissat_congruence_extract_xor_k"
      (Arg.var hp, Arg.var (usz.setWidth 64 ||| (neg_p.setWidth 64 <<< 32)),
       Arg.var g_len, Arg.var g_cap, Arg.var ht_off, Arg.var ht_sz, ()) cont) m := by
  let h_cur := h.set_res_sz rsz
  have hcfg : h.CfgEq h_cur := rfl
  have hdb : DenseHdrBounds h_cur := cg_denseHdrBounds_of_same inv.bounds hcfg rfl rfl rfl rfl rfl
  have hcb : CongCapBounds h_cur := cg_congCapBounds_of_cfgEq inv.caps hcfg
  have hlen_xk : ArrLensOk h_cur congExtractXorKArrs vs :=
    eg_arrLensOk_congr_hdr hcfg (arrLensOk_mono congExtractXorKArrs_sub_extractGates inv.arr_lens)
  have hm_xk : (Eq (h_cur.At hp) ⋆ ArrSet h_cur congExtractXorKArrs vs ⋆
      (ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractXorKArrs)) vs ⋆ R)) m := by
    rw [eg_carve_extractXorK] at hm
    rw [ArrSet.congr_hdr hcfg]
    exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hExtractXorK
  dsimp only [congExtractXorKSpec]
  rw [eg_pack32_lo, eg_pack32_hi]
  refine ⟨maxA, F0, F_cur, h_cur, vs, _, hmaxA, hmaxA_hi, hdb, hcb, hlen_xk,
    inv.arena_inv, inv.arena_nodup, inv.watches, inv.vals_sound.domain, inv.vals_sound.false_sound,
    inv.ext_sound, inv.marks_clr, inv.lvl0, by omega, hu5, hucv, hgl, hgcap, hht, hseq, hlt,
    hneg, hent, hm_xk, ?_⟩
  intro ret tmp' lm' scr' m' htl' hlml' hscrl' hmk' hlo hhi hpre hpost hseq' hm'
  let vs_sub := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
  let vs' := cgOverlay congExtractXorKArrs vs_sub vs
  have heq_sub : ∀ x ∈ congExtractXorKArrs, vs' x = vs_sub x := fun x hx => cgOverlay_mem hx
  have hlen_sub : ArrLensOk h_cur congExtractXorKArrs vs_sub := by
    intro x hx; cases x <;> first
      | (change tmp'.length = _; exact htl')
      | (change lm'.length = _; exact hlml')
      | (change scr'.length = _; exact hscrl')
      | exact hlen_xk _ hx
  have hlen_full : ArrLensOk h congExtractGatesArrs vs' :=
    eg_arrLensOk_congr_hdr (by cases h; rfl : h_cur.CfgEq h)
      (cgOverlay_arrLensOk (by cases h; rfl) hlen_sub inv.arr_lens)
  have har' : vs'.arena = vs.arena := by
    change vs' .arena = vs .arena; rw [heq_sub .arena (by decide)]; rfl
  have hva' : vs'.values = vs.values := by
    change vs' .values = vs .values; rw [heq_sub .values (by decide)]; rfl
  have hwv' : vs'.watch_vec = vs.watch_vec := by
    change vs' .watch_vec = vs .watch_vec; rw [heq_sub .watch_vec (by decide)]; rfl
  have hws' : vs'.watch_stk = vs.watch_stk := by
    change vs' .watch_stk = vs .watch_stk; rw [heq_sub .watch_stk (by decide)]; rfl
  have hws1' : vs'.work_stk1 = vs.work_stk1 := by
    change vs' .work_stk1 = vs .work_stk1; rw [heq_sub .work_stk1 (by decide)]; rfl
  have hws2' : vs'.work_stk2 = vs.work_stk2 := by
    change vs' .work_stk2 = vs .work_stk2; rw [heq_sub .work_stk2 (by decide)]; rfl
  have hrr' : vs'.red_refs = vs.red_refs := cgOverlay_not_mem (a := .red_refs) (by decide)
  have hlm' : vs'.lit_mark = lm' := by
    change vs' .lit_mark = lm'; rw [heq_sub .lit_mark (by decide)]; rfl
  have hscr' : vs'.scratch_buf = scr' := by
    change vs' .scratch_buf = scr'; rw [heq_sub .scratch_buf (by decide)]; rfl
  have inv' : EgInv F0 F_cur h vs' :=
    { bounds := inv.bounds
      caps := inv.caps
      arr_lens := hlen_full
      arena_inv := by rw [har']; exact inv.arena_inv
      arena_nodup := by rw [har']; exact inv.arena_nodup
      watches := by rw [har', hwv', hws']; exact inv.watches
      vals_sound := by rw [hva']; exact inv.vals_sound
      ext_sound := inv.ext_sound
      marks_clr := by rw [hlm']; exact hmk'
      lvl0 := inv.lvl0
      dense_nz := inv.dense_nz }
  have hht' : CongClHtInv h vs' ht_off.toNat ht_sz.toNat := by
    intro h64; obtain ⟨h1, h2, ⟨e, he, hemp⟩, hrefs⟩ := hht h64
    refine ⟨h1, h2, ⟨e, he, by rw [hscr', hpost (ht_off.toNat + e) (by omega)]; exact hemp⟩,
      fun idx hidx => by
        dsimp only; rw [hscr', har', hpost (ht_off.toNat + idx) (by omega)]
        exact hrefs idx hidx⟩
  have hm_pack : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractXorKArrs)) vs =
        ArrSet h (congExtractGatesArrs.filter (· ∉ congExtractXorKArrs)) vs' :=
      ArrSet.congr_vals fun x hx => by
        have hf : x ∉ congExtractXorKArrs := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hx).2
        exact (cgOverlay_not_mem hf).symm
    have hcarve_sub : ArrSet h_cur congExtractXorKArrs vs_sub =
        ArrSet h congExtractXorKArrs vs' := by
      rw [ArrSet.congr_hdr (by cases h; rfl : h_cur.CfgEq h)]
      exact ArrSet.congr_vals fun x hx => (cgOverlay_mem hx).symm
    rw [eg_carve_extractXorK, ← hcarve_sub, ← hrest]
    exact sep_cast hm' (by ac_rfl)
  exact hcont ret vs' m' inv' har' hva' hwv' hws' hws1' hws2' hrr' hlo hhi
    (fun idx hidx => by rw [hscr']; exact hpre idx hidx)
    (fun idx hidx => by rw [hscr']; exact hpost idx hidx)
    hht' (by rw [hscr']; exact hseq') hm_pack

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
