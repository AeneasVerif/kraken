/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath

/-!
# Mode 1 (`LcnfC0BigNum`) Shared Slicing, Frame & Semantic Helpers (`ProofsBnHelpers`)

Pure helper lemmas (`<= std3`, zero `sorry`) shared across all Mode 1 WP proof files:
- `BnMetaCfg` numeric bounds and overflow-free address arithmetic
- List splice (`ws.take off ++ ys ++ ws.drop (off + len)`) preservation for `sbnSlotWf`,
  `decodeSbnAt`, `accBnWf`, `accBnVal`, `decodeBnFact`, `bnFactSlotsWf`, `decodeBnFrame`,
  `bnFrameSlotsWf`
- 6-slot `tmp` buffer partition/rejoin (`bn_tmp_split6` / `bn_tmp_join6`)
- `BnSemInv` preservation on fact append (`BnSemInv_append_fact`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open Int.Internal.Linear (Context)

/-! ## 0. Compact Pure Arithmetic & Shift Helpers -/

private theorem add_lt_of_le {a b c k : Nat} (h : a + b ≤ c) (hk : k < b) : a + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h

private theorem le_left_of_add {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem add_2_sub1_assoc {a n : Nat} (h : 0 < n) : a + 2 + n - 1 = a + (2 + n - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h) with ⟨k, rfl⟩
  rw [Nat.add_succ (a + 2) k, Nat.succ_sub_one, Nat.add_succ 2 k, Nat.succ_sub_one, Nat.add_assoc]

private theorem two_add_sub1_lt {n m : Nat} (hp : 0 < n) (hle : n ≤ m) : 2 + n - 1 < m + 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨k, rfl⟩
  rw [Nat.add_succ, Nat.succ_sub_one, Nat.add_comm 2 k]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 1) (Nat.lt_succ_self (m + 1))

private theorem two_add_sub1_eq {n : Nat} (hp : 0 < n) : 2 + (n - 1) = 2 + n - 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one, Nat.add_succ, Nat.succ_sub_one]

private theorem add_assoc_comm2 (a b : Nat) : a + 2 + b = a + (b + 2) := by
  rw [Nat.add_assoc, Nat.add_comm 2 b]

private theorem add_2_k_lt {k n : Nat} (hk : k < n) : 2 + k < n + 2 := by
  rw [Nat.add_comm 2 k]; exact Nat.add_lt_add_right hk 2

private theorem drop_take_len_getD (ws : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ ws.length) :
    ((ws.drop off).take len).length = len ∧
    ∀ k, k < len → ((ws.drop off).take len).getD k 0#64 = ws.getD (off + k) 0#64 := by
  have hl : ((ws.drop off).take len).length = len :=
    List.length_take_of_le (List.length_drop .. ▸ Nat.le_sub_of_add_le' hb)
  refine ⟨hl, fun k hk => ?_⟩
  rw [getD0_eq_getElem _ k (by rw [hl]; exact hk),
    getD0_eq_getElem ws (off + k) (add_lt_of_le hb hk), List.getElem_take, List.getElem_drop]

private theorem list_take_drop_eq_of_getD (xs ys : List (BitVec 64)) (off off' n : Nat)
    (hx : off + n ≤ xs.length) (hy : off' + n ≤ ys.length)
    (h : ∀ k, k < n → xs.getD (off + k) 0#64 = ys.getD (off' + k) 0#64) :
    (xs.drop off).take n = (ys.drop off').take n := by
  have hlx : ((xs.drop off).take n).length = n :=
    List.length_take_of_le (List.length_drop .. ▸ Nat.le_sub_of_add_le' hx)
  have hly : ((ys.drop off').take n).length = n :=
    List.length_take_of_le (List.length_drop .. ▸ Nat.le_sub_of_add_le' hy)
  refine List.ext_getElem (hlx.trans hly.symm) fun k hk1 _ => ?_
  have hk : k < n := hlx ▸ hk1
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
    ← getD0_eq_getElem xs (off + k) (add_lt_of_le hx hk),
    ← getD0_eq_getElem ys (off' + k) (add_lt_of_le hy hk)]
  exact h k hk

private theorem sbnSlotWf_of_shift (ws ws' : List (BitVec 64)) (off off' maxLimbs : Nat)
    (hlen : off' + 2 + maxLimbs ≤ ws'.length)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off' + k) 0#64 = ws.getD (off + k) 0#64)
    (hwf : sbnSlotWf ws off maxLimbs) : sbnSlotWf ws' off' maxLimbs := by
  rcases hwf with ⟨_, hneg, hle, hz, hnz⟩
  have h0 : ws'.getD off' 0#64 = ws.getD off 0#64 := by
    have := h 0 (Nat.add_pos_right maxLimbs Nat.zero_lt_two)
    rwa [Nat.add_zero, Nat.add_zero] at this
  have h1 : ws'.getD (off' + 1) 0#64 = ws.getD (off + 1) 0#64 :=
    h 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 maxLimbs))
  refine ⟨hlen, h0 ▸ hneg, h1 ▸ hle, fun hlen0 => h0 ▸ hz (h1 ▸ hlen0), fun hpos => ?_⟩
  rw [h1] at hpos ⊢
  have heq := h (2 + (ws.getD (off + 1) 0#64).toNat - 1) (two_add_sub1_lt hpos hle)
  rw [add_2_sub1_assoc hpos, heq, ← add_2_sub1_assoc hpos]
  exact hnz hpos

private theorem decodeSbnAt_of_shift (ws ws' : List (BitVec 64)) (off off' maxLimbs : Nat)
    (hws : off + 2 + maxLimbs ≤ ws.length) (hws' : off' + 2 + maxLimbs ≤ ws'.length)
    (hle : (ws.getD (off + 1) 0#64).toNat ≤ maxLimbs)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off' + k) 0#64 = ws.getD (off + k) 0#64) :
    decodeSbnAt ws' off' = decodeSbnAt ws off := by
  unfold decodeSbnAt; dsimp only
  have h0 : ws'.getD off' 0#64 = ws.getD off 0#64 := by
    have := h 0 (Nat.add_pos_right maxLimbs Nat.zero_lt_two)
    rwa [Nat.add_zero, Nat.add_zero] at this
  have h1 : ws'.getD (off' + 1) 0#64 = ws.getD (off + 1) 0#64 :=
    h 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 maxLimbs))
  rw [h0, h1]
  have htake := list_take_drop_eq_of_getD ws' ws (off' + 2) (off + 2)
    (ws.getD (off + 1) 0#64).toNat
    (Nat.le_trans (Nat.add_le_add_left hle (off' + 2)) hws')
    (Nat.le_trans (Nat.add_le_add_left hle (off + 2)) hws) fun k hk => by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact h (2 + k) (add_2_k_lt (Nat.lt_of_lt_of_le hk hle))
  rw [htake]

private theorem accBnWf_of_shift (as as' : List (BitVec 64)) (off off' cap : Nat)
    (hlen : off' + 2 * (cap + 1) ≤ as'.length)
    (h : ∀ k, k < 2 * (cap + 1) → as'.getD (off' + k) 0#64 = as.getD (off + k) 0#64)
    (hwf : accBnWf as off cap) : accBnWf as' off' cap := by
  rcases hwf with ⟨_, hp, hn⟩
  have h0 : as'.getD off' 0#64 = as.getD off 0#64 := by
    have := h 0 (Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos cap))
    rwa [Nat.add_zero, Nat.add_zero] at this
  have hcLt : cap + 1 < 2 * (cap + 1) :=
    Nat.two_mul (cap + 1) ▸ Nat.lt_add_of_pos_right (Nat.succ_pos cap)
  have h1 : as'.getD (off' + cap + 1) 0#64 = as.getD (off + cap + 1) 0#64 := by
    rw [Nat.add_assoc off' cap 1, Nat.add_assoc off cap 1]; exact h (cap + 1) hcLt
  exact ⟨hlen, h0 ▸ hp, h1 ▸ hn⟩

private theorem accBnVal_of_shift (as as' : List (BitVec 64)) (off off' cap : Nat)
    (hlen : off' + 2 * (cap + 1) ≤ as'.length)
    (h : ∀ k, k < 2 * (cap + 1) → as'.getD (off' + k) 0#64 = as.getD (off + k) 0#64)
    (hwf : accBnWf as off cap) : accBnVal as' off' cap = accBnVal as off cap := by
  rcases hwf with ⟨hasLen, hp, hn⟩
  have h2c : ∀ b, b + 1 + cap ≤ b + 2 * (cap + 1) := fun b => by
    rw [Nat.add_assoc, Nat.two_mul, Nat.add_comm 1 cap]
    exact Nat.add_le_add_left (Nat.le_add_right (cap + 1) (cap + 1)) b
  have h2c' : ∀ b, b + cap + 2 + cap = b + 2 * (cap + 1) := fun b => by
    rw [Nat.two_mul, Nat.add_assoc b cap 2, Nat.add_assoc b (cap + 2) cap]
    congr 1; rw [show cap + 2 = cap + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 cap]
  have h0 : as'.getD off' 0#64 = as.getD off 0#64 := by
    have := h 0 (Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos cap))
    rwa [Nat.add_zero, Nat.add_zero] at this
  have hcLt : cap + 1 < 2 * (cap + 1) :=
    Nat.two_mul (cap + 1) ▸ Nat.lt_add_of_pos_right (Nat.succ_pos cap)
  have h1 : as'.getD (off' + cap + 1) 0#64 = as.getD (off + cap + 1) 0#64 := by
    rw [Nat.add_assoc off' cap 1, Nat.add_assoc off cap 1]; exact h (cap + 1) hcLt
  unfold accBnVal; dsimp only; rw [h0, h1]
  have hpTake := list_take_drop_eq_of_getD as' as (off' + 1) (off + 1) (as.getD off 0#64).toNat
    (Nat.le_trans (Nat.add_le_add_left hp _) (Nat.le_trans (h2c off') hlen))
    (Nat.le_trans (Nat.add_le_add_left hp _) (Nat.le_trans (h2c off) hasLen)) fun k hk => by
    rw [Nat.add_assoc, Nat.add_assoc]
    have hlt : 1 + k < 2 * (cap + 1) := by
      rw [Nat.add_comm 1 k, Nat.two_mul]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hk hp) 1)
        (Nat.le_add_right (cap + 1) (cap + 1))
    exact h (1 + k) hlt
  have hnTake := list_take_drop_eq_of_getD as' as (off' + cap + 2) (off + cap + 2)
    (as.getD (off + cap + 1) 0#64).toNat
    (Nat.le_trans (Nat.add_le_add_left hn _) (h2c' off' ▸ hlen))
    (Nat.le_trans (Nat.add_le_add_left hn _) (h2c' off ▸ hasLen)) fun k hk => by
    rw [Nat.add_assoc off' cap 2, Nat.add_assoc off' (cap + 2) k,
      Nat.add_assoc off cap 2, Nat.add_assoc off (cap + 2) k]
    have hlt : cap + 2 + k < 2 * (cap + 1) := by
      have heq : cap + 2 + cap = 2 * (cap + 1) := by
        rw [Nat.two_mul, show cap + 2 = cap + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 cap]
      exact heq ▸ Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk hn) (cap + 2)
    exact h (cap + 2 + k) hlt
  rw [hpTake, hnTake]

/-! ## 1. List Splice Indexing & `sbnSlotWf` / `decodeSbnAt` Slice Lemmas -/

public theorem list_splice_length (ws ys : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) :
    (ws.take off ++ ys ++ ws.drop (off + len)).length = ws.length := by
  rw [List.length_append, List.length_append, List.length_take_of_le (le_left_of_add hb), hy,
    List.length_drop, Nat.add_sub_of_le hb]

public theorem list_splice_getD_lt (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hk : k < off) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD k 0#64 = ws.getD k 0#64 := by
  have htl : (ws.take off).length = off := List.length_take_of_le (le_left_of_add hb)
  have h1 : k < (ws.take off ++ ys).length := by
    rw [List.length_append, htl]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right off ys.length)
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h1, List.getElem?_append_left (htl.symm ▸ hk),
    List.getElem?_take_of_lt hk]

private theorem list_splice_getD_ge (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) (hk : off + len ≤ k) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD k 0#64 = ws.getD k 0#64 := by
  have htl : (ws.take off ++ ys).length = off + len := by
    rw [List.length_append, List.length_take_of_le (le_left_of_add hb), hy]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (htl.symm ▸ hk), htl, List.getElem?_drop,
    Nat.add_sub_of_le hk]

public theorem list_splice_getD_mid (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) (hk : k < len) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD (off + k) 0#64 = ys.getD k 0#64 := by
  have htl : (ws.take off).length = off := List.length_take_of_le (le_left_of_add hb)
  have h1 : off + k < (ws.take off ++ ys).length := by
    rw [List.length_append, htl, hy]; exact Nat.add_lt_add_left hk off
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h1, List.getElem?_append_right (htl.symm ▸ Nat.le_add_right off k),
    htl, Nat.add_sub_cancel_left]

public theorem sbnSlotWf_of_eq_range (ws ws' : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws'.length)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off + k) 0#64 = ws.getD (off + k) 0#64)
    (hwf : sbnSlotWf ws off maxLimbs) : sbnSlotWf ws' off maxLimbs :=
  sbnSlotWf_of_shift ws ws' off off maxLimbs hlen h hwf

public theorem decodeSbnAt_of_eq_range (ws ws' : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws'.length)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off + k) 0#64 = ws.getD (off + k) 0#64)
    (hwf : sbnSlotWf ws off maxLimbs) : decodeSbnAt ws' off = decodeSbnAt ws off :=
  decodeSbnAt_of_shift ws ws' off off maxLimbs hwf.1 hlen hwf.2.2.1 h

public theorem sbnSlotWf_slice_of (ws : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length)
    (hwf : sbnSlotWf ws off maxLimbs) :
    sbnSlotWf ((ws.drop off).take ss) 0 maxLimbs := by
  have ⟨hslLen, hget⟩ := drop_take_len_getD ws off ss hb
  exact sbnSlotWf_of_shift ws _ off 0 maxLimbs
    (by rw [hslLen, hss, Nat.zero_add, Nat.add_comm]; exact Nat.le_refl _)
    (fun k hk => by rw [Nat.zero_add]; exact hget k (hss.symm ▸ hk)) hwf

public theorem decodeSbnAt_slice (ws : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length)
    (hle : (ws.getD (off + 1) 0#64).toNat ≤ maxLimbs) :
    decodeSbnAt ((ws.drop off).take ss) 0 = decodeSbnAt ws off := by
  have ⟨hslLen, hget⟩ := drop_take_len_getD ws off ss hb
  exact decodeSbnAt_of_shift ws _ off 0 maxLimbs
    (add_assoc_comm2 off maxLimbs ▸ hss ▸ hb)
    (by rw [hslLen, hss, Nat.zero_add, Nat.add_comm]; exact Nat.le_refl _) hle
    fun k hk => by rw [Nat.zero_add]; exact hget k (hss.symm ▸ hk)

public theorem sbnSlotWf_splice_self (ws ys : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length) (hy : ys.length = ss)
    (hwf : sbnSlotWf ys 0 maxLimbs) :
    sbnSlotWf (ws.take off ++ ys ++ ws.drop (off + ss)) off maxLimbs :=
  sbnSlotWf_of_shift ys _ 0 off maxLimbs
    (by rw [list_splice_length ws ys off ss hb hy, add_assoc_comm2, ← hss]; exact hb)
    (fun k hk => by rw [Nat.zero_add]; exact list_splice_getD_mid ws ys off ss k hb hy (hss ▸ hk))
    hwf

public theorem decodeSbnAt_splice_self (ws ys : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length) (hy : ys.length = ss)
    (hwf : sbnSlotWf ys 0 maxLimbs) :
    decodeSbnAt (ws.take off ++ ys ++ ws.drop (off + ss)) off = decodeSbnAt ys 0 :=
  decodeSbnAt_of_shift ys _ 0 off maxLimbs hwf.1
    (by rw [list_splice_length ws ys off ss hb hy, add_assoc_comm2, ← hss]; exact hb)
    hwf.2.2.1
    fun k hk => by rw [Nat.zero_add]; exact list_splice_getD_mid ws ys off ss k hb hy (hss ▸ hk)

private theorem splice_disjoint_getD {ws ys : List (BitVec 64)} {off len off' span : Nat}
    (hb : off + len ≤ ws.length) (hy : ys.length = len)
    (hdisj : off' + span ≤ off ∨ off + len ≤ off') :
    ∀ k, k < span →
      (ws.take off ++ ys ++ ws.drop (off + len)).getD (off' + k) 0#64 = ws.getD (off' + k) 0#64 :=
  fun k hk => hdisj.elim
    (fun hlt => list_splice_getD_lt ws ys off len (off' + k) hb (add_lt_of_le hlt hk))
    (fun hge => list_splice_getD_ge ws ys off len (off' + k) hb hy
      (Nat.le_trans hge (Nat.le_add_right off' k)))

public theorem sbnSlotWf_splice_disjoint (ws ys : List (BitVec 64))
    (off len off' maxLimbs : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len)
    (hdisj : off' + maxLimbs + 2 ≤ off ∨ off + len ≤ off')
    (hwf : sbnSlotWf ws off' maxLimbs) :
    sbnSlotWf (ws.take off ++ ys ++ ws.drop (off + len)) off' maxLimbs :=
  sbnSlotWf_of_eq_range ws _ off' maxLimbs
    (list_splice_length ws ys off len hb hy ▸ hwf.1)
    (splice_disjoint_getD hb hy (Nat.add_assoc off' maxLimbs 2 ▸ hdisj)) hwf

public theorem decodeSbnAt_splice_disjoint (ws ys : List (BitVec 64))
    (off len off' maxLimbs : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len)
    (hdisj : off' + maxLimbs + 2 ≤ off ∨ off + len ≤ off')
    (hwf : sbnSlotWf ws off' maxLimbs) :
    decodeSbnAt (ws.take off ++ ys ++ ws.drop (off + len)) off' = decodeSbnAt ws off' :=
  decodeSbnAt_of_eq_range ws _ off' maxLimbs
    (list_splice_length ws ys off len hb hy ▸ hwf.1)
    (splice_disjoint_getD hb hy (Nat.add_assoc off' maxLimbs 2 ▸ hdisj)) hwf

/-! ## 2. Accumulator Slice & Splice Lemmas -/

public theorem accBnWf_slice_of (as : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length)
    (hwf : accBnWf as off cap) :
    accBnWf ((as.drop off).take astr) 0 cap := by
  have ⟨hslLen, hget⟩ := drop_take_len_getD as off astr hb
  exact accBnWf_of_shift as _ off 0 cap
    (by rw [hslLen, hastr, Nat.zero_add]; exact Nat.le_refl _)
    (fun k hk => by rw [Nat.zero_add]; exact hget k (hastr.symm ▸ hk)) hwf

public theorem accBnVal_slice (as : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length)
    (hwf : accBnWf as off cap) :
    accBnVal ((as.drop off).take astr) 0 cap = accBnVal as off cap := by
  have ⟨hslLen, hget⟩ := drop_take_len_getD as off astr hb
  exact accBnVal_of_shift as _ off 0 cap
    (by rw [hslLen, hastr, Nat.zero_add]; exact Nat.le_refl _)
    (fun k hk => by rw [Nat.zero_add]; exact hget k (hastr.symm ▸ hk)) hwf

public theorem accBnWf_splice_self (as ys : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length) (hy : ys.length = astr)
    (hwf : accBnWf ys 0 cap) :
    accBnWf (as.take off ++ ys ++ as.drop (off + astr)) off cap :=
  accBnWf_of_shift ys _ 0 off cap
    (by rw [list_splice_length as ys off astr hb hy, ← hastr]; exact hb)
    (fun k hk => by
      rw [Nat.zero_add]; exact list_splice_getD_mid as ys off astr k hb hy (hastr ▸ hk))
    hwf

public theorem accBnVal_splice_self (as ys : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length) (hy : ys.length = astr)
    (hwf : accBnWf ys 0 cap) :
    accBnVal (as.take off ++ ys ++ as.drop (off + astr)) off cap = accBnVal ys 0 cap :=
  accBnVal_of_shift ys _ 0 off cap
    (by rw [list_splice_length as ys off astr hb hy, ← hastr]; exact hb)
    (fun k hk => by
      rw [Nat.zero_add]; exact list_splice_getD_mid as ys off astr k hb hy (hastr ▸ hk))
    hwf

public theorem accBnWf_splice_disjoint (as ys : List (BitVec 64))
    (off len off' cap : Nat)
    (hb : off + len ≤ as.length) (hy : ys.length = len)
    (hdisj : off' + 2 * (cap + 1) ≤ off ∨ off + len ≤ off')
    (hwf : accBnWf as off' cap) :
    accBnWf (as.take off ++ ys ++ as.drop (off + len)) off' cap :=
  accBnWf_of_shift as _ off' off' cap
    (list_splice_length as ys off len hb hy ▸ hwf.1)
    (splice_disjoint_getD hb hy hdisj) hwf

public theorem accBnVal_splice_disjoint (as ys : List (BitVec 64))
    (off len off' cap : Nat)
    (hb : off + len ≤ as.length) (hy : ys.length = len)
    (hdisj : off' + 2 * (cap + 1) ≤ off ∨ off + len ≤ off')
    (hwf : accBnWf as off' cap) :
    accBnVal (as.take off ++ ys ++ as.drop (off + len)) off' cap = accBnVal as off' cap :=
  accBnVal_of_shift as _ off' off' cap
    (list_splice_length as ys off len hb hy ▸ hwf.1)
    (splice_disjoint_getD hb hy hdisj) hwf

/-! ## 3. Fact & Branch-Frame Region Preservation + `BnSemInv` -/

private theorem region_slot_bnds {nVars maxLimbs ss stride hdr idx s len : Nat}
    (hss : ss = maxLimbs + 2) (hstr : stride = hdr + (nVars + 2) * ss)
    (hlen : (idx + 1) * stride ≤ len) (hs : s < nVars + 2) :
    idx * stride + hdr + s * ss + 2 + maxLimbs ≤ len ∧
    ∀ k, k < maxLimbs + 2 → hdr + s * ss + k < stride := by
  have hmul : s * ss + ss ≤ (nVars + 2) * ss := mul_step_le hs
  refine ⟨?_, fun k hk => ?_⟩
  · have h1 : idx * stride + hdr + s * ss + 2 + maxLimbs =
        idx * stride + (hdr + (s * ss + ss)) := by
      rw [add_assoc_comm2, ← hss, Nat.add_assoc (idx * stride) hdr (s * ss),
        Nat.add_assoc (idx * stride) (hdr + s * ss), Nat.add_assoc hdr (s * ss)]
    rw [h1]
    exact Nat.le_trans
      (Nat.add_le_add_left (hstr.symm ▸ Nat.add_le_add_left hmul hdr) (idx * stride))
      (Nat.succ_mul idx stride ▸ hlen)
  · rw [hstr, Nat.add_assoc hdr]
    exact Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hss.symm ▸ hk) (s * ss)) hmul) hdr

private theorem region_slot_eq_getD {xs xs' : List (BitVec 64)} {stride ss hdr idx s k : Nat}
    (h : ∀ m, m < stride → xs'.getD (idx * stride + m) 0#64 = xs.getD (idx * stride + m) 0#64)
    (hm : hdr + s * ss + k < stride) :
    xs'.getD (idx * stride + hdr + s * ss + k) 0#64 =
      xs.getD (idx * stride + hdr + s * ss + k) 0#64 := by
  rw [Nat.add_assoc (idx * stride) hdr, Nat.add_assoc (idx * stride)]
  exact h _ hm

public theorem bnFactSlotsWf_of_eq_region (fs fs' : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (idx + 1) * fstr ≤ fs'.length)
    (h : ∀ k, k < fstr → fs'.getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    bnFactSlotsWf fs' nVars maxLimbs ss fstr idx := fun j hj =>
  let ⟨hb, hlt⟩ := region_slot_bnds hss hfstr hlen hj
  sbnSlotWf_of_eq_range fs fs' (idx * fstr + 1 + j * ss) maxLimbs hb
    (fun k hk => region_slot_eq_getD h (hlt k hk)) (hwf j hj)

public theorem decodeBnFact_of_eq_region (fs fs' : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (idx + 1) * fstr ≤ fs'.length)
    (h : ∀ k, k < fstr → fs'.getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    decodeBnFact fs' nVars ss fstr idx = decodeBnFact fs nVars ss fstr idx := by
  have hslot : ∀ j, j < nVars + 2 →
      decodeSbnAt fs' (idx * fstr + 1 + j * ss) = decodeSbnAt fs (idx * fstr + 1 + j * ss) :=
    fun j hj =>
      let ⟨hb, hlt⟩ := region_slot_bnds hss hfstr hlen hj
      decodeSbnAt_of_eq_range fs fs' (idx * fstr + 1 + j * ss) maxLimbs hb
        (fun k hk => region_slot_eq_getD h (hlt k hk)) (hwf j hj)
  have hfPos : 0 < fstr := hfstr ▸ Nat.add_pos_left Nat.zero_lt_one _
  have hk0 : fs'.getD (idx * fstr) 0#64 = fs.getD (idx * fstr) 0#64 :=
    Nat.add_zero (idx * fstr) ▸ h 0 hfPos
  have hd : decodeSbnAt fs' (idx * fstr + 1) = decodeSbnAt fs (idx * fstr + 1) := by
    have := hslot 0 (Nat.add_pos_right nVars Nat.zero_lt_two)
    rwa [Nat.zero_mul, Nat.add_zero] at this
  have hc : decodeSbnAt fs' (idx * fstr + 1 + ss) = decodeSbnAt fs (idx * fstr + 1 + ss) := by
    have := hslot 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 nVars))
    rwa [Nat.one_mul] at this
  unfold decodeBnFact; dsimp only; rw [hk0, hd, hc]; congr 1
  exact List.map_congr_left fun v hv => hslot (2 + v) (add_2_k_lt (List.mem_range.mp hv))

public theorem bnFrameSlotsWf_of_eq_region (bs bs' : List (BitVec 64))
    (nVars maxLimbs ss fstr j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (j + 1) * (fstr + 1) ≤ bs'.length)
    (h : ∀ k, k < fstr + 1 →
      bs'.getD (j * (fstr + 1) + k) 0#64 = bs.getD (j * (fstr + 1) + k) 0#64)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    bnFrameSlotsWf bs' nVars maxLimbs ss fstr j := by
  have hstr : fstr + 1 = 2 + (nVars + 2) * ss := by
    rw [hfstr, Nat.add_comm 1, Nat.add_assoc, Nat.add_comm]
  exact fun s hs =>
    let ⟨hb, hlt⟩ := region_slot_bnds hss hstr hlen hs
    sbnSlotWf_of_eq_range bs bs' (j * (fstr + 1) + 2 + s * ss) maxLimbs hb
      (fun k hk => region_slot_eq_getD h (hlt k hk)) (hwf s hs)

public theorem decodeBnFrame_of_eq_region (bs bs' : List (BitVec 64))
    (nVars maxLimbs ss fstr j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (j + 1) * (fstr + 1) ≤ bs'.length)
    (h : ∀ k, k < fstr + 1 →
      bs'.getD (j * (fstr + 1) + k) 0#64 = bs.getD (j * (fstr + 1) + k) 0#64)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := by
  have hstr : fstr + 1 = 2 + (nVars + 2) * ss := by
    rw [hfstr, Nat.add_comm 1, Nat.add_assoc, Nat.add_comm]
  have hslot : ∀ s, s < nVars + 2 →
      decodeSbnAt bs' (j * (fstr + 1) + 2 + s * ss) =
        decodeSbnAt bs (j * (fstr + 1) + 2 + s * ss) :=
    fun s hs =>
      let ⟨hb, hlt⟩ := region_slot_bnds hss hstr hlen hs
      decodeSbnAt_of_eq_range bs bs' (j * (fstr + 1) + 2 + s * ss) maxLimbs hb
        (fun k hk => region_slot_eq_getD h (hlt k hk)) (hwf s hs)
  have h0 : bs'.getD (j * (fstr + 1)) 0#64 = bs.getD (j * (fstr + 1)) 0#64 :=
    Nat.add_zero (j * (fstr + 1)) ▸ h 0 (Nat.succ_pos fstr)
  have h1 : bs'.getD (j * (fstr + 1) + 1) 0#64 = bs.getD (j * (fstr + 1) + 1) 0#64 :=
    h 1 (hstr ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right 2 _))
  have hd : decodeSbnAt bs' (j * (fstr + 1) + 2) = decodeSbnAt bs (j * (fstr + 1) + 2) := by
    have := hslot 0 (Nat.add_pos_right nVars Nat.zero_lt_two)
    rwa [Nat.zero_mul, Nat.add_zero] at this
  have hc : decodeSbnAt bs' (j * (fstr + 1) + 2 + ss) =
      decodeSbnAt bs (j * (fstr + 1) + 2 + ss) := by
    have := hslot 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 nVars))
    rwa [Nat.one_mul] at this
  unfold decodeBnFrame; dsimp only; rw [h0, h1, hd, hc]; congr 2
  exact List.map_congr_left fun v hv => hslot (2 + v) (add_2_k_lt (List.mem_range.mp hv))

/-! ## 4. 6-Slot `tmp` Partition/Rejoin & Common `sbnSlot` Write Lemmas -/

private theorem tmp_addr_step (tmp : BitVec 64) (tstr k : Nat) :
    tmp + BitVec.ofNat 64 (8 * (k * tstr)) + BitVec.ofNat 64 (8 * tstr) =
      tmp + BitVec.ofNat 64 (8 * ((k + 1) * tstr)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.add_mod, ← Nat.mul_add, ← Nat.succ_mul]

private theorem tmp_drop_le {ts : List (BitVec 64)} {tstr k : Nat}
    (hlen : ts.length = 6 * tstr) (hk : k + 1 ≤ 6) : tstr ≤ (ts.drop (k * tstr)).length := by
  rw [List.length_drop, hlen]
  exact Nat.le_sub_of_add_le' (Nat.succ_mul k tstr ▸ Nat.mul_le_mul_right tstr hk)

public theorem bn_tmp_split6 (tmp : BitVec 64) (ts : List (BitVec 64)) (tstr : Nat)
    (hlen : ts.length = 6 * tstr) :
    array64 tmp ts =
      (array64 tmp (ts.take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * tstr)) ((ts.drop tstr).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) ((ts.drop (2 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) ((ts.drop (3 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) ((ts.drop (4 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) (ts.drop (5 * tstr))) := by
  have ha1 : tmp + BitVec.ofNat 64 (8 * tstr) + BitVec.ofNat 64 (8 * tstr) =
      tmp + BitVec.ofNat 64 (8 * (2 * tstr)) := by
    have h := tmp_addr_step tmp tstr 1; rwa [Nat.one_mul] at h
  have h1 : tstr ≤ ts.length := by rw [hlen]; exact Nat.le_mul_of_pos_left tstr (by decide)
  have hd1 : tstr ≤ (ts.drop tstr).length := by
    have h := tmp_drop_le hlen (k := 1) (by decide); rwa [Nat.one_mul] at h
  rw [array64_split_at tmp ts tstr h1]
  rw [array64_split_at _ (ts.drop tstr) tstr hd1, ha1, List.drop_drop, ← Nat.two_mul]
  rw [array64_split_at _ (ts.drop (2 * tstr)) tstr (tmp_drop_le hlen (k := 2) (by decide)),
    tmp_addr_step tmp tstr 2, List.drop_drop, ← Nat.succ_mul]
  rw [array64_split_at _ (ts.drop (3 * tstr)) tstr (tmp_drop_le hlen (k := 3) (by decide)),
    tmp_addr_step tmp tstr 3, List.drop_drop, ← Nat.succ_mul]
  rw [array64_split_at _ (ts.drop (4 * tstr)) tstr (tmp_drop_le hlen (k := 4) (by decide)),
    tmp_addr_step tmp tstr 4, List.drop_drop, ← Nat.succ_mul]
  simp only [Std.ExtHashMap.sep_assoc]

public theorem bn_tmp_join6 (tmp : BitVec 64)
    (t0 t1 t2 t3 t4 t5 : List (BitVec 64)) (tstr : Nat)
    (h0 : t0.length = tstr) (h1 : t1.length = tstr) (h2 : t2.length = tstr)
    (h3 : t3.length = tstr) (h4 : t4.length = tstr) (h5 : t5.length = tstr) :
    (array64 tmp t0 ⋆
     array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
     array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
     array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
     array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
     array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5) =
      array64 tmp (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5) := by
  have _ := h5
  have ha1 : tmp + BitVec.ofNat 64 (8 * tstr) + BitVec.ofNat 64 (8 * tstr) =
      tmp + BitVec.ofNat 64 (8 * (2 * tstr)) := by
    have h := tmp_addr_step tmp tstr 1; rwa [Nat.one_mul] at h
  have hassoc : t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 = t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ t5)))) := by
    simp only [List.append_assoc]
  rw [hassoc, array64_append, h0, array64_append, h1, ha1, array64_append, h2,
    tmp_addr_step tmp tstr 2, array64_append, h3, tmp_addr_step tmp tstr 3,
    array64_append, h4, tmp_addr_step tmp tstr 4]
  simp only [Std.ExtHashMap.sep_assoc]

public theorem sbnSlotWf_u64_pos (os : List (BitVec 64)) (d : BitVec 64) (maxLimbs : Nat)
    (hml : 1 ≤ maxLimbs) (hlen : maxLimbs + 2 ≤ os.length) (hd : d ≠ 0#64) :
    sbnSlotWf (((os.set 0 0#64).set 1 1#64).set 2 d) 0 maxLimbs ∧
      decodeSbnAt (((os.set 0 0#64).set 1 1#64).set 2 d) 0 = Int.ofNat d.toNat := by
  have h3 : 3 ≤ os.length := Nat.le_trans (Nat.add_le_add_right hml 2) hlen
  have h0 : 0 < os.length := Nat.lt_of_lt_of_le (by decide) h3
  have h1 : 1 < os.length := Nat.lt_of_lt_of_le (by decide) h3
  have h2 : 2 < os.length := Nat.lt_of_lt_of_le (by decide) h3
  have hg0 : (((os.set 0 0#64).set 1 1#64).set 2 d).getD 0 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ h0]
  have hg1 : (((os.set 0 0#64).set 1 1#64).set 2 d).getD 1 0#64 = 1#64 := by
    rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (by rw [List.length_set]; exact h1)]
  have hg2 : (((os.set 0 0#64).set 1 1#64).set 2 d).getD 2 0#64 = d :=
    getD0_set_self _ _ _ (by rw [List.length_set, List.length_set]; exact h2)
  have hlen3 : (((os.set 0 0#64).set 1 1#64).set 2 d).length = os.length := by
    rw [List.length_set, List.length_set, List.length_set]
  constructor
  · refine ⟨by rw [hlen3, Nat.zero_add, Nat.add_comm]; exact hlen,
      Or.inl (by rw [hg0]; rfl), by rw [Nat.zero_add, hg1]; exact hml,
      fun hz => by rw [Nat.zero_add, hg1] at hz; exact absurd hz (by decide),
      fun _ => by rw [Nat.zero_add, hg1, show 2 + (1#64 : BitVec 64).toNat - 1 = 2 from rfl, hg2]
                  exact hd⟩
  · unfold decodeSbnAt; rw [Nat.zero_add, hg0, hg1]
    have htake : ((((os.set 0 0#64).set 1 1#64).set 2 d).drop 2).take 1 = [d] :=
      match os, h3 with | _ :: _ :: _ :: _, _ => rfl
    change (if (0#64 : BitVec 64).toNat = 0 then Int.ofNat (limbsVal (((((os.set 0 0#64).set 1
      1#64).set 2 d).drop 2).take 1)) else _) = Int.ofNat d.toNat
    rw [htake]; simp only [BitVec.toNat_ofNat, ↓reduceIte, limbsVal, Nat.mul_zero, Nat.add_zero]

public theorem BnSemInv_append_fact (ctx : Context) (ms ms' fs fs' bs : List (BitVec 64))
    (hsame : BnMetaSameCfg ms ms')
    (hsp : ms'.getD 3 0#64 = ms.getD 3 0#64)
    (hnf : (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1)
    (hmax : (ms.getD 1 0#64).toNat + 1 ≤ (ms.getD 2 0#64).toNat)
    (hpres : ∀ i, i < (ms.getD 1 0#64).toNat →
      decodeBnFact fs' (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat i =
      decodeBnFact fs (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat i)
    (hwf' : ∀ i, i < (ms.getD 1 0#64).toNat + 1 →
      bnFactSlotsWf fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat
        (ms.getD 6 0#64).toNat (ms.getD 7 0#64).toNat i)
    (hnew : (∀ i, i < (ms.getD 1 0#64).toNat →
      (decodeBnFact fs (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat i).holds ctx) →
      (decodeBnFact fs' (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat (ms.getD 1 0#64).toNat).holds ctx)
    (hInv : BnSemInv ctx ms fs bs) :
    BnSemInv ctx ms' fs' bs := by
  rcases hsame with ⟨_, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  rw [GrindScalarCoeff.bnSemInv_eq] at hInv ⊢
  rw [hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9, hsp, hnf]
  exact GrindScalarCoeff.semInv_append_fact _ ctx fs fs' bs _ _ hmax hpres hwf' hnew hInv

/-! ## 5. Shared Mode 1 `signedInt` Bridge, Meta, Slot-Copy, & Region Preservation Lemmas -/

public theorem decodeSbnAt_eq_signedInt (ws : List (BitVec 64)) (off : Nat) :
    decodeSbnAt ws off =
      signedInt (decide ((ws.getD off 0#64).toNat ≠ 0))
        (limbsVal ((ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat)) := by
  unfold decodeSbnAt signedInt; dsimp only
  by_cases h : (ws.getD off 0#64).toNat = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

public theorem slot_idx01 (xs : List (BitVec 64)) (h : 2 ≤ xs.length) :
    xs[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_two h) = xs.getD 0 0#64 ∧
    xs[0 / 8]'(Nat.lt_of_lt_of_le Nat.zero_lt_two h) = xs.getD 0 0#64 ∧
    xs[8 / 8]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h) = xs.getD 1 0#64 :=
  have g0 := (getD0_eq_getElem xs 0 (Nat.lt_of_lt_of_le Nat.zero_lt_two h)).symm
  ⟨g0, g0, (getD0_eq_getElem xs 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h)).symm⟩

public theorem bn_meta_finish_set1 (ms msJ : List (BitVec 64))
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hnfLt : (ms.getD 1 0#64).toNat + 1 < 2 ^ 64)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := msJ.set 1 (ms.getD 1 0#64 + 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧ ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
    (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  let ms' := msJ.set 1 (ms.getD 1 0#64 + 1#64)
  have hlen : ms'.length = 16 := (List.length_set ..).trans hmsJ
  have hg : ∀ k, k < 16 → k ≠ 1 → ms'.getD k 0#64 = msJ.getD k 0#64 :=
    fun k _ hne => getD0_set_ne msJ 1 k _ hne
  have hs : ∀ k, k < 16 ∧ k ≠ 1 ∧ k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64 :=
    fun k ⟨hk, h1, h10⟩ => (hg k hk h1).trans (hPres k hk h10)
  refine ⟨hlen, ⟨hlen, hs 0 (by decide), hs 2 (by decide), hs 4 (by decide), hs 5 (by decide),
    hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide)⟩, hs 3 (by decide),
    ?_, hg 10 (by decide) (by decide)⟩
  rw [getD0_set_self msJ 1 _ (hmsJ ▸ by decide)]; exact bv64_add1_toNat _ hnfLt

private theorem bn_meta_set13_core (ms msJ : List (BitVec 64)) (v1 v3 : BitVec 64)
    (hmsJ : msJ.length = 16)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := (msJ.set 1 v1).set 3 v3
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧ ms'.getD 1 0#64 = v1 ∧ ms'.getD 3 0#64 = v3 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  let ms1 := msJ.set 1 v1; let ms' := ms1.set 3 v3
  have hlen1 : ms1.length = 16 := (List.length_set ..).trans hmsJ
  have hlen : ms'.length = 16 := (List.length_set ..).trans hlen1
  have hs : ∀ k, k < 16 ∧ k ≠ 1 ∧ k ≠ 3 ∧ k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64 :=
    fun k ⟨hk, h1, h3, h10⟩ => by
      rw [getD0_set_ne ms1 3 k _ h3, getD0_set_ne msJ 1 k _ h1, hPres k hk h10]
  refine ⟨hlen, ⟨hlen, hs 0 (by decide), hs 2 (by decide), hs 4 (by decide), hs 5 (by decide),
    hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide)⟩, ?_, ?_, ?_⟩
  · rw [getD0_set_ne ms1 3 1 _ (by decide), getD0_set_self msJ 1 _ (hmsJ ▸ by decide)]
  · exact getD0_set_self ms1 3 _ (hlen1 ▸ by decide)
  · rw [getD0_set_ne ms1 3 10 _ (by decide), getD0_set_ne msJ 1 10 _ (by decide)]

public theorem bn_meta_branch_set13 (ms msJ : List (BitVec 64))
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hnfLt : (ms.getD 1 0#64).toNat < 4096) (hspLt : (ms.getD 3 0#64).toNat < 256)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := (msJ.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧
    (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    (ms'.getD 3 0#64).toNat = (ms.getD 3 0#64).toNat + 1 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  have ⟨hl, hc, h1, h3, h10⟩ :=
    bn_meta_set13_core ms msJ (ms.getD 1 0#64 + 1#64) (ms.getD 3 0#64 + 1#64) hmsJ hPres
  exact ⟨hl, hc,
    by rw [h1]; exact bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hnfLt) (by decide)),
    by rw [h3]; exact bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hspLt) (by decide)), h10⟩

public theorem bn_meta_pop_set13 (ms msJ : List (BitVec 64)) (savedN : BitVec 64)
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hsnLt : savedN.toNat < 4096) (hspPos : 0 < (ms.getD 3 0#64).toNat)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := (msJ.set 1 (savedN + 1#64)).set 3 (ms.getD 3 0#64 - 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧
    (ms'.getD 1 0#64).toNat = savedN.toNat + 1 ∧
    (ms'.getD 3 0#64).toNat + 1 = (ms.getD 3 0#64).toNat ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  have ⟨hl, hc, h1, h3, h10⟩ :=
    bn_meta_set13_core ms msJ (savedN + 1#64) (ms.getD 3 0#64 - 1#64) hmsJ hPres
  exact ⟨hl, hc,
    by rw [h1]; exact bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hsnLt) (by decide)),
    by rw [h3, bv64_sub1_toNat hspPos]; exact Nat.sub_add_cancel hspPos, h10⟩

public theorem sbnSlotWf_of_zero_hdr (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws.length)
    (h0 : ws.getD off 0#64 = 0#64) (h1 : ws.getD (off + 1) 0#64 = 0#64) :
    sbnSlotWf ws off maxLimbs :=
  ⟨hlen, Or.inl (by rw [h0]; rfl), by rw [h1]; exact Nat.zero_le _,
    fun _ => by rw [h0]; rfl, fun hp => by rw [h1] at hp; exact absurd hp (by decide)⟩

public theorem decodeSbnAt_zero_of_len_zero (ws : List (BitVec 64)) (off : Nat)
    (h1 : ws.getD (off + 1) 0#64 = 0#64) : decodeSbnAt ws off = 0 := by
  unfold decodeSbnAt; rw [h1]
  change (if (ws.getD off 0#64).toNat = 0 then (0 : Int) else -(0 : Int)) = 0
  exact ite_self (0 : Int)

public theorem slot_disj (base s t maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hne : s ≠ t) :
    (base + s * ss) + maxLimbs + 2 ≤ base + t * ss ∨ base + t * ss + ss ≤ base + s * ss := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left; rw [Nat.add_assoc (base + s * ss), ← hss, Nat.add_assoc base]
    exact Nat.add_le_add_left (mul_step_le hlt) base
  · right; rw [Nat.add_assoc base]; exact Nat.add_le_add_left (mul_step_le hgt) base

public theorem sbnSlot_msb_nz (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) (hpos : 0 < (xs.getD 1 0#64).toNat) :
    let ln := (xs.getD 1 0#64).toNat
    (xs.drop 2)[ln - 1]! ≠ 0#64 ∧ 0 < limbsVal ((xs.drop 2).take ln) ∧
    limbLenNat (limbsVal ((xs.drop 2).take ln)) = ln := by
  rcases hwf with ⟨hblen, _, hle, _, hnz⟩; rw [Nat.zero_add] at hblen hle hnz
  let ln := (xs.getD 1 0#64).toNat
  have hlnD : ln ≤ (xs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hle (Nat.le_sub_of_add_le' hblen)
  have hsubLt : ln - 1 < ln := Nat.sub_lt hpos Nat.zero_lt_one
  have hsubD : ln - 1 < (xs.drop 2).length := Nat.lt_of_lt_of_le hsubLt hlnD
  have h2subLt : 2 + (ln - 1) < xs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hsubLt hle) 2) hblen
  have hms : (xs.drop 2)[ln - 1]! ≠ 0#64 := by
    have h1 := hnz hpos
    have h2sub : 2 + ln - 1 < xs.length := two_add_sub1_eq hpos ▸ h2subLt
    rw [getD0_eq_getElem xs _ h2sub] at h1
    rw [getElem!_pos (xs.drop 2) (ln - 1) hsubD, List.getElem_drop,
      ← getElem!_pos xs (2 + (ln - 1)) h2subLt, two_add_sub1_eq hpos,
      getElem!_pos xs (2 + ln - 1) h2sub]
    exact h1
  have hne : (xs.drop 2).take ln ≠ [] := fun he => by
    have h := congrArg List.length he
    rw [List.length_take_of_le hlnD, List.length_nil] at h; exact Nat.ne_of_gt hpos h
  have hlast : ((xs.drop 2).take ln).getLast! ≠ 0#64 := by
    rw [LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.list_getLast!_eq_getLast _ hne,
      List.getLast_eq_getElem hne]
    simp only [List.length_take_of_le hlnD, List.getElem_take]
    rwa [← getElem!_pos (xs.drop 2) (ln - 1) hsubD]
  have htrim : limbLenNat (limbsVal ((xs.drop 2).take ln)) = ln := by
    have h := LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbLenNat_eq_length_of_trimmed hne hlast
    rwa [List.length_take_of_le hlnD] at h
  exact ⟨hms, LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbLenNat_pos_iff.mp (htrim ▸ hpos), htrim⟩

public theorem sbnSlotWf_hdr_copy (h0 : BitVec 64) (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length)
    (h01 : h0.toNat = 0 ∨ h0.toNat = 1) (h0z : (src.getD 1 0#64).toNat = 0 → h0.toNat = 0) :
    let s1 := src.getD 1 0#64
    let out := h0 :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs ∧
      decodeSbnAt out 0 = if h0.toNat = 0 then Int.ofNat (limbsVal ((src.drop 2).take s1.toNat))
        else -Int.ofNat (limbsVal ((src.drop 2).take s1.toNat)) := by
  rcases hwf with ⟨hsrcLen, _, hlenLe, _, hnz⟩
  rw [Nat.zero_add] at hsrcLen hlenLe hnz; dsimp only; let s1 := src.getD 1 0#64
  have h2d : 2 ≤ dst.length := le_left_of_add hdst
  have hltS : s1.toNat ≤ (src.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hlenLe (Nat.le_sub_of_add_le' hsrcLen)
  have hltD : s1.toNat ≤ (dst.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hlenLe (Nat.le_sub_of_add_le' hdst)
  let body' := (src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat
  have hbodyLen : body'.length = dst.length - 2 := by
    rw [List.length_append, List.length_take_of_le hltS, List.length_drop,
      Nat.add_sub_of_le hltD, List.length_drop]
  have houtLen : (h0 :: s1 :: body').length = dst.length := by
    rw [List.length_cons, List.length_cons, hbodyLen, Nat.add_comm (dst.length - 2) 1,
      Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel h2d]
  have htake : body'.take s1.toNat = (src.drop 2).take s1.toNat := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hltS]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine ⟨houtLen, ⟨Nat.zero_add _ ▸ houtLen.symm ▸ hdst, h01, hlenLe, h0z, fun hpos => ?_⟩,
    by rw [decodeSbnAt_cons2, htake]⟩
  have hpos' : 0 < s1.toNat := hpos
  change ((h0 :: s1 :: body').getD (2 + s1.toNat - 1) 0#64) ≠ 0#64
  have hsubLt : s1.toNat - 1 < s1.toNat := Nat.sub_lt hpos' Nat.zero_lt_one
  have hsubB : s1.toNat - 1 < body'.length :=
    hbodyLen.symm ▸ Nat.lt_of_lt_of_le hsubLt (List.length_drop .. ▸ hltD)
  have h2subEq : 2 + s1.toNat - 1 = s1.toNat - 1 + 2 := by
    rw [← two_add_sub1_eq hpos', Nat.add_comm]
  rw [h2subEq, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_eq_getElem hsubB, Option.getD_some,
    List.getElem_append_left (by rw [List.length_take_of_le hltS]; exact hsubLt),
    List.getElem_take, List.getElem_drop]
  have hnz' := hnz hpos'
  have h2subSrc : 2 + (s1.toNat - 1) < src.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hsubLt hlenLe) 2) hsrcLen
  have h2subSrc' : 2 + s1.toNat - 1 < src.length := two_add_sub1_eq hpos' ▸ h2subSrc
  rw [getD0_eq_getElem src _ h2subSrc'] at hnz'
  rw [← getElem!_pos src (2 + (s1.toNat - 1)) h2subSrc, two_add_sub1_eq hpos',
    getElem!_pos src (2 + s1.toNat - 1) h2subSrc']
  exact hnz'

public theorem sbn_slot_copy_wf (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (_hmlLe : maxLimbs ≤ 64) (hwf : sbnSlotWf src 0 maxLimbs) (hdst : maxLimbs + 2 ≤ dst.length) :
    let ng := src.getD 0 0#64; let ln := src.getD 1 0#64
    let body' := (src.drop 2).take ln.toNat ++ (dst.drop 2).drop ln.toNat
    (ng :: ln :: body').length = dst.length ∧
    sbnSlotWf (ng :: ln :: body') 0 maxLimbs ∧
    decodeSbnAt (ng :: ln :: body') 0 = decodeSbnAt src 0 := by
  have ⟨hL, hW, hD⟩ := sbnSlotWf_hdr_copy (src.getD 0 0#64) src dst maxLimbs hwf
    (Nat.add_comm maxLimbs 2 ▸ hdst) hwf.2.1 hwf.2.2.2.1
  exact ⟨hL, hW, hD.trans (decodeSbnAt_eq_of_wf src maxLimbs hwf).2.2.2.2.2.symm⟩

public theorem limbsVal_pos_of_sbnSlotWf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    0 < limbsVal ((ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat) := by
  have hb : off + (maxLimbs + 2) ≤ ws.length := add_assoc_comm2 off maxLimbs ▸ hwf.1
  have hwfSl := sbnSlotWf_slice_of ws off maxLimbs (maxLimbs + 2) rfl hb hwf
  have ⟨hslLen, hget⟩ := drop_take_len_getD ws off (maxLimbs + 2) hb
  have h1 : ((ws.drop off).take (maxLimbs + 2)).getD 1 0#64 = ws.getD (off + 1) 0#64 :=
    hget 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 maxLimbs))
  have hpos := (sbnSlot_msb_nz _ maxLimbs hwfSl (h1 ▸ bv64_pos_of_ne0 hne)).2.1
  have hle := hwf.2.2.1
  have htk := list_take_drop_eq_of_getD ((ws.drop off).take (maxLimbs + 2)) ws 2 (off + 2)
    (ws.getD (off + 1) 0#64).toNat
    (hslLen.symm ▸ Nat.add_comm maxLimbs 2 ▸ Nat.add_le_add_left hle 2)
    (Nat.le_trans (Nat.add_le_add_left hle (off + 2)) hwf.1) fun k hk => by
    rw [Nat.add_assoc]; exact hget (2 + k) (add_2_k_lt (Nat.lt_of_lt_of_le hk hle))
  rwa [h1, htk] at hpos

public theorem bn_slice1_ex (facts ptr : BitVec 64) (fs : List (BitVec 64)) (off ss : Nat)
    (hb : off + ss ≤ fs.length) (hp : ptr = facts + BitVec.ofNat 64 (8 * off)) :
    ∃ G : Mem 64 → Prop, array64 facts fs = (array64 ptr ((fs.drop off).take ss) ⋆ G) ∧
      ∀ sl' : List (BitVec 64), sl'.length = ss →
        (array64 ptr sl' ⋆ G) = array64 facts (fs.take off ++ sl' ++ fs.drop (off + ss)) :=
  ⟨array64 facts (fs.take off) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off + ss))) (fs.drop (off + ss)),
   hp ▸ array64_slice_out facts fs off ss hb,
   fun sl' hsl => hp ▸ array64_slice_in facts fs sl' off ss hb hsl⟩

public theorem bnFact_splice_preserves_lt (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ fs.length) (hy : ys.length = len) (hoffGe : nFacts * fstr ≤ off)
    (hwfAll : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + len)
    ∀ i, i < nFacts →
      decodeBnFact fs' nVars ss fstr i = decodeBnFact fs nVars ss fstr i ∧
      bnFactSlotsWf fs' nVars maxLimbs ss fstr i := by
  intro fs' i hi
  have hlen' : fs'.length = fs.length := list_splice_length fs ys off len hb hy
  have hiOff : (i + 1) * fstr ≤ off := Nat.le_trans (Nat.mul_le_mul_right fstr hi) hoffGe
  have hiLen : (i + 1) * fstr ≤ fs'.length :=
    hlen'.symm ▸ Nat.le_trans hiOff (le_left_of_add hb)
  have heq : ∀ k, k < fstr → fs'.getD (i * fstr + k) 0#64 = fs.getD (i * fstr + k) 0#64 :=
    fun k hk => list_splice_getD_lt fs ys off len (i * fstr + k) hb
      (add_lt_of_le (Nat.succ_mul i fstr ▸ hiOff) hk)
  exact ⟨decodeBnFact_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr hiLen heq
      (hwfAll i hi),
    bnFactSlotsWf_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr hiLen heq (hwfAll i hi)⟩

public theorem sbnSlotWf_splice_cons (fs odiv : List (BitVec 64)) (kW : BitVec 64)
    (off maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hb : off + (1 + ss) ≤ fs.length)
    (ho : odiv.length = ss) (hwf : sbnSlotWf odiv 0 maxLimbs) :
    let fs' := fs.take off ++ (kW :: odiv) ++ fs.drop (off + (1 + ss))
    fs'.length = fs.length ∧ fs'.getD off 0#64 = kW ∧
    sbnSlotWf fs' (off + 1) maxLimbs ∧ decodeSbnAt fs' (off + 1) = decodeSbnAt odiv 0 := by
  intro fs'
  have hy : (kW :: odiv).length = 1 + ss := by rw [List.length_cons, ho, Nat.add_comm]
  have hlen : fs'.length = fs.length := list_splice_length fs (kW :: odiv) off (1 + ss) hb hy
  have h0 : fs'.getD off 0#64 = kW := by
    have := list_splice_getD_mid fs (kW :: odiv) off (1 + ss) 0 hb hy
      (Nat.add_pos_left Nat.zero_lt_one ss)
    rwa [Nat.add_zero] at this
  have hslotLen : off + 1 + 2 + maxLimbs ≤ fs'.length := by
    rw [hlen, add_assoc_comm2, ← hss, Nat.add_assoc off 1 ss]; exact hb
  have hget : ∀ k, k < maxLimbs + 2 → fs'.getD (off + 1 + k) 0#64 = odiv.getD (0 + k) 0#64 :=
    fun k hk => by
      rw [Nat.zero_add, Nat.add_assoc off 1 k]
      have h1 := list_splice_getD_mid fs (kW :: odiv) off (1 + ss) (1 + k) hb hy
        (Nat.add_lt_add_left (hss.symm ▸ hk) 1)
      rw [h1, Nat.add_comm 1 k, List.getD_cons_succ]
  exact ⟨hlen, h0, sbnSlotWf_of_shift odiv fs' 0 (off + 1) maxLimbs hslotLen hget hwf,
    decodeSbnAt_of_shift odiv fs' 0 (off + 1) maxLimbs hwf.1 hslotLen hwf.2.2.1 hget⟩

private theorem bv64_eq_ofNat {x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hx, Nat.mod_eq_of_lt x.isLt])

public theorem ptr_off_add3_eq (p a b c : BitVec 64) (na nb nc : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc) :
    p + a * 8#64 + b * 8#64 + c * 8#64 = p + BitVec.ofNat 64 (8 * (na + nb + nc)) := by
  rw [bv64_eq_ofNat ha, bv64_eq_ofNat hb, bv64_eq_ofNat hc,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 2
  rw [Nat.mul_comm na 8, Nat.mul_comm nb 8, Nat.mul_comm nc 8, ← Nat.mul_add, ← Nat.mul_add,
    ← Nat.add_assoc]

public theorem ptr_off_add2_eq (p a b : BitVec 64) (na nb : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    p + a * 8#64 + b * 8#64 = p + BitVec.ofNat 64 (8 * (na + nb)) := by
  have h := ptr_off_add3_eq p a b 0#64 na nb 0 ha hb rfl
  rwa [BitVec.zero_mul, BitVec.add_zero, Nat.add_zero] at h

public theorem ptr_off_add1_eq (p a : BitVec 64) (na : Nat) (ha : a.toNat = na) :
    p + a * 8#64 = p + BitVec.ofNat 64 (8 * na) := by
  have h := ptr_off_add2_eq p a 0#64 na 0 ha rfl
  rwa [BitVec.zero_mul, BitVec.add_zero, Nat.add_zero] at h

private theorem tmp_ptr_k_eq (tmp capBv : BitVec 64) (cap k : Nat) (hcap : capBv.toNat = cap) :
    tmp + (BitVec.ofNat 64 k * (capBv + 2#64)) * 8#64 =
      tmp + BitVec.ofNat 64 (8 * (k * (cap + 2))) := by
  rw [bv64_eq_ofNat hcap, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm _ 8]

public theorem bn_tmp_ptrs5_eq (tmp capBv : BitVec 64) (cap : Nat) (hcap : capBv.toNat = cap) :
    tmp + (capBv + 2#64) * 8#64 = tmp + BitVec.ofNat 64 (8 * (cap + 2)) ∧
    tmp + (2#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (2 * (cap + 2))) ∧
    tmp + (3#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (3 * (cap + 2))) ∧
    tmp + (4#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (4 * (cap + 2))) ∧
    tmp + (5#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (5 * (cap + 2))) :=
  ⟨by have h := tmp_ptr_k_eq tmp capBv cap 1 hcap
      rwa [show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.one_mul, Nat.one_mul] at h,
   tmp_ptr_k_eq tmp capBv cap 2 hcap, tmp_ptr_k_eq tmp capBv cap 3 hcap,
   tmp_ptr_k_eq tmp capBv cap 4 hcap, tmp_ptr_k_eq tmp capBv cap 5 hcap⟩

private theorem sep6_assoc_right {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by
  simp only [Std.ExtHashMap.sep_assoc] at h ⊢; exact h

private theorem sep6_assoc_left {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : ((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) ⋆ R) m := by
  simp only [Std.ExtHashMap.sep_assoc] at h ⊢; exact h

public theorem bn_tmp_split6_sep {tmp : BitVec 64} {ts : List (BitVec 64)} {tstr : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ts.length = 6 * tstr) (hm : (array64 tmp ts ⋆ R) m) :
    ∃ t0 t1 t2 t3 t4 t5 : List (BitVec 64), t0.length = tstr ∧ t1.length = tstr ∧
      t2.length = tstr ∧ t3.length = tstr ∧ t4.length = tstr ∧ t5.length = tstr ∧
      (array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R) m := by
  rw [bn_tmp_split6 tmp ts tstr hlen] at hm
  have hk (k : Nat) (h : k + 1 ≤ 6) : k * tstr + tstr ≤ ts.length :=
    hlen ▸ Nat.succ_mul k tstr ▸ Nat.mul_le_mul_right tstr h
  exact ⟨ts.take tstr, (ts.drop tstr).take tstr, (ts.drop (2 * tstr)).take tstr,
    (ts.drop (3 * tstr)).take tstr, (ts.drop (4 * tstr)).take tstr, ts.drop (5 * tstr),
    List.length_take_of_le (by have h := hk 0 (by decide); rwa [Nat.zero_mul, Nat.zero_add] at h),
    take_drop_len (by have h := hk 1 (by decide); rwa [Nat.one_mul] at h),
    take_drop_len (hk 2 (by decide)), take_drop_len (hk 3 (by decide)),
    take_drop_len (hk 4 (by decide)),
    by rw [List.length_drop, hlen, Nat.succ_mul 5 tstr, Nat.add_sub_cancel_left],
    sep6_assoc_right hm⟩

public theorem bn_tmp_rejoin6_sep {tmp : BitVec 64} {t0 t1 t2 t3 t4 t5 : List (BitVec 64)}
    {tstr : Nat} {R : Mem 64 → Prop} {m : Mem 64} (h0 : t0.length = tstr) (h1 : t1.length = tstr)
    (h2 : t2.length = tstr) (h3 : t3.length = tstr) (h4 : t4.length = tstr) (h5 : t5.length = tstr)
    (hm : (array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R) m) :
    (array64 tmp (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5) ⋆ R) m := by
  rw [← bn_tmp_join6 tmp t0 t1 t2 t3 t4 t5 tstr h0 h1 h2 h3 h4 h5]
  exact sep6_assoc_left hm

end LeanQbe.T.Examples.GrindCheckers.Cutsat
