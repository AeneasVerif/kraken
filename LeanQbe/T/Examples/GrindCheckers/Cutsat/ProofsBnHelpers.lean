/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode 1 (`LcnfC0BigNum`) Shared Slicing, Frame & Semantic Helpers (`ProofsBnHelpers`)

Pure helper lemmas (`<= std3`, zero `sorry`) shared across all Mode 1 WP proof files:
- `BnMetaCfg` numeric bounds and overflow-free address arithmetic
- List splice (`ws.take off ++ ys ++ ws.drop (off + len)`) preservation for `sbnSlotWf`,
  `decodeSbnAt`, `accBnWf`, `accBnVal`, `decodeBnFact`, `bnFactSlotsWf`, `decodeBnFrame`,
  `bnFrameSlotsWf`
- 6-slot `tmp` buffer split/rejoin (`bn_tmp_split6` / `bn_tmp_join6`)
- `BnSemInv` preservation on fact append (`BnSemInv_append_fact`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open Int.Internal.Linear (Context)

/-! ## 1. List Splice Indexing & `sbnSlotWf` / `decodeSbnAt` Slice Lemmas -/

public theorem list_splice_length (ws ys : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) :
    (ws.take off ++ ys ++ ws.drop (off + len)).length = ws.length := by
  simp [List.length_take_of_le (show off ≤ ws.length by omega), hy]; omega

public theorem list_splice_getD_lt (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hk : k < off) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD k 0#64 = ws.getD k 0#64 := by
  have htl : (ws.take off).length = off := List.length_take_of_le (by omega)
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [htl]; omega),
    List.getElem?_append_left (by rw [htl]; exact hk),
    List.getElem?_take_of_lt hk]

public theorem list_splice_getD_ge (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) (hk : off + len ≤ k) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD k 0#64 = ws.getD k 0#64 := by
  have htl : (ws.take off ++ ys).length = off + len := by
    simp [List.length_take_of_le (show off ≤ ws.length by omega), hy]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [htl]; exact hk), htl, List.getElem?_drop,
    show off + len + (k - (off + len)) = k by omega]

public theorem list_splice_getD_mid (ws ys : List (BitVec 64)) (off len k : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len) (hk : k < len) :
    (ws.take off ++ ys ++ ws.drop (off + len)).getD (off + k) 0#64 = ys.getD k 0#64 := by
  have htl : (ws.take off).length = off := List.length_take_of_le (by omega)
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [htl, hy]; omega),
    List.getElem?_append_right (by rw [htl]; omega), htl, Nat.add_sub_cancel_left]

public theorem list_take_drop_eq_of_getD (xs ys : List (BitVec 64)) (off n : Nat)
    (hx : off + n ≤ xs.length) (hy : off + n ≤ ys.length)
    (h : ∀ k, k < n → xs.getD (off + k) 0#64 = ys.getD (off + k) 0#64) :
    (xs.drop off).take n = (ys.drop off).take n := by
  apply List.ext_getElem
  · simp [List.length_take_of_le (show n ≤ (xs.drop off).length by simp; omega),
      List.length_take_of_le (show n ≤ (ys.drop off).length by simp; omega)]
  · intro k hk1 hk2
    have hk : k < n := by simp at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have heq := h k hk
    have hx' : off + k < xs.length := by omega
    have hy' : off + k < ys.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx',
      List.getElem?_eq_getElem hy', Option.getD_some] at heq
    exact heq

public theorem sbnSlotWf_of_eq_range (ws ws' : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws'.length)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off + k) 0#64 = ws.getD (off + k) 0#64)
    (hwf : sbnSlotWf ws off maxLimbs) : sbnSlotWf ws' off maxLimbs := by
  rcases hwf with ⟨_, hneg, hle, hz, hnz⟩
  have h0 : ws'.getD off 0#64 = ws.getD off 0#64 := by simpa using h 0 (by omega)
  have h1 : ws'.getD (off + 1) 0#64 = ws.getD (off + 1) 0#64 := h 1 (by omega)
  refine ⟨hlen, by rw [h0]; exact hneg, by rw [h1]; exact hle,
    fun hlen0 => by rw [h0]; exact hz (by rwa [h1] at hlen0), fun hpos => ?_⟩
  rw [h1] at hpos ⊢
  have hk : 2 + (ws.getD (off + 1) 0#64).toNat - 1 < maxLimbs + 2 := by omega
  have heq := h (2 + (ws.getD (off + 1) 0#64).toNat - 1) hk
  have hidx : off + 2 + (ws.getD (off + 1) 0#64).toNat - 1 =
      off + (2 + (ws.getD (off + 1) 0#64).toNat - 1) := by omega
  rw [hidx, heq, ← hidx]
  exact hnz hpos

public theorem decodeSbnAt_of_eq_range (ws ws' : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws'.length)
    (h : ∀ k, k < maxLimbs + 2 → ws'.getD (off + k) 0#64 = ws.getD (off + k) 0#64)
    (hwf : sbnSlotWf ws off maxLimbs) : decodeSbnAt ws' off = decodeSbnAt ws off := by
  rcases hwf with ⟨hwsLen, _, hle, _, _⟩
  unfold decodeSbnAt
  have h0 : ws'.getD off 0#64 = ws.getD off 0#64 := by simpa using h 0 (by omega)
  have h1 : ws'.getD (off + 1) 0#64 = ws.getD (off + 1) 0#64 := h 1 (by omega)
  dsimp only
  rw [h0, h1]
  have htake : (ws'.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat =
      (ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat := by
    apply list_take_drop_eq_of_getD ws' ws (off + 2) _ (by omega) (by omega)
    intro k hk
    have := h (2 + k) (by omega)
    simpa [Nat.add_assoc] using this
  rw [htake]

public theorem sbnSlotWf_slice_of (ws : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length)
    (hwf : sbnSlotWf ws off maxLimbs) :
    sbnSlotWf ((ws.drop off).take ss) 0 maxLimbs := by
  let sl := (ws.drop off).take ss
  have hslLen : sl.length = ss := by simp [sl, List.length_take_of_le (show ss ≤
    (ws.drop off).length by simp; omega)]
  have hget : ∀ k, k < ss → sl.getD k 0#64 = ws.getD (off + k) 0#64 := by
    intro k hk
    have hk1 : k < sl.length := by omega
    have hk2 : off + k < ws.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some, sl, List.getElem_take, List.getElem_drop]
  rcases hwf with ⟨_, hneg, hle, hz, hnz⟩
  have h0 : sl.getD 0 0#64 = ws.getD off 0#64 := by simpa using hget 0 (by omega)
  have h1 : sl.getD 1 0#64 = ws.getD (off + 1) 0#64 := hget 1 (by omega)
  refine ⟨by rw [hslLen]; omega, by rw [h0]; exact hneg, by rw [h1]; exact hle,
    fun h => by rw [h0]; exact hz (by rwa [h1] at h), fun hpos => ?_⟩
  rw [h1] at hpos ⊢
  have heq := hget (2 + (ws.getD (off + 1) 0#64).toNat - 1) (by omega)
  have hidx : off + (2 + (ws.getD (off + 1) 0#64).toNat - 1) =
      off + 2 + (ws.getD (off + 1) 0#64).toNat - 1 := by omega
  rw [show 0 + 2 + (ws.getD (off + 1) 0#64).toNat - 1 =
    2 + (ws.getD (off + 1) 0#64).toNat - 1 by omega, heq, hidx]
  exact hnz hpos

public theorem decodeSbnAt_slice (ws : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length)
    (hle : (ws.getD (off + 1) 0#64).toNat ≤ maxLimbs) :
    decodeSbnAt ((ws.drop off).take ss) 0 = decodeSbnAt ws off := by
  let sl := (ws.drop off).take ss
  have hslLen : sl.length = ss := by simp [sl, List.length_take_of_le (show ss ≤
    (ws.drop off).length by simp; omega)]
  have hget : ∀ k, k < ss → sl.getD k 0#64 = ws.getD (off + k) 0#64 := by
    intro k hk
    have hk1 : k < sl.length := by omega
    have hk2 : off + k < ws.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some, sl, List.getElem_take, List.getElem_drop]
  unfold decodeSbnAt
  have h0 : sl.getD 0 0#64 = ws.getD off 0#64 := by simpa using hget 0 (by omega)
  have h1 : sl.getD 1 0#64 = ws.getD (off + 1) 0#64 := hget 1 (by omega)
  dsimp only [sl] at h0 h1 ⊢
  rw [Nat.zero_add, h0, h1]
  have htake : (sl.drop 2).take (ws.getD (off + 1) 0#64).toNat =
      (ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k hk1 hk2
      have hk : k < (ws.getD (off + 1) 0#64).toNat := by
        simp only [List.length_take, List.length_drop, hslLen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, sl]
      have : off + (2 + k) = off + 2 + k := by omega
      simp [this]
  rw [htake]

public theorem sbnSlotWf_splice_self (ws ys : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length) (hy : ys.length = ss)
    (hwf : sbnSlotWf ys 0 maxLimbs) :
    sbnSlotWf (ws.take off ++ ys ++ ws.drop (off + ss)) off maxLimbs := by
  let ws' := ws.take off ++ ys ++ ws.drop (off + ss)
  have hlen : ws'.length = ws.length := list_splice_length ws ys off ss hb hy
  rcases hwf with ⟨_, hneg, hle, hz, hnz⟩
  simp only [Nat.zero_add] at hle
  have hget : ∀ k, k < ss → ws'.getD (off + k) 0#64 = ys.getD k 0#64 :=
    fun k hk => list_splice_getD_mid ws ys off ss k hb hy hk
  have h0 : ws'.getD off 0#64 = ys.getD 0 0#64 := by simpa using hget 0 (by omega)
  have h1 : ws'.getD (off + 1) 0#64 = ys.getD 1 0#64 := hget 1 (by omega)
  refine ⟨by rw [hlen]; omega, by rw [h0]; exact hneg, by rw [h1]; exact hle,
    fun h => by rw [h0]; exact hz (by rwa [h1] at h), fun hpos => ?_⟩
  rw [h1] at hpos ⊢
  have heq := hget (2 + (ys.getD 1 0#64).toNat - 1) (by omega)
  have hidx : 2 + (ys.getD 1 0#64).toNat - 1 = 0 + 2 + (ys.getD 1 0#64).toNat - 1 := by omega
  rw [show off + 2 + (ys.getD 1 0#64).toNat - 1 =
    off + (2 + (ys.getD 1 0#64).toNat - 1) by omega, heq, hidx]
  exact hnz hpos

public theorem decodeSbnAt_splice_self (ws ys : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length) (hy : ys.length = ss)
    (hwf : sbnSlotWf ys 0 maxLimbs) :
    decodeSbnAt (ws.take off ++ ys ++ ws.drop (off + ss)) off = decodeSbnAt ys 0 := by
  let ws' := ws.take off ++ ys ++ ws.drop (off + ss)
  have hlen : ws'.length = ws.length := list_splice_length ws ys off ss hb hy
  have hget : ∀ k, k < ss → ws'.getD (off + k) 0#64 = ys.getD k 0#64 :=
    fun k hk => list_splice_getD_mid ws ys off ss k hb hy hk
  rcases hwf with ⟨_, _, hle, _, _⟩
  simp only [Nat.zero_add] at hle
  unfold decodeSbnAt
  have h0 : ws'.getD off 0#64 = ys.getD 0 0#64 := by simpa using hget 0 (by omega)
  have h1 : ws'.getD (off + 1) 0#64 = ys.getD 1 0#64 := hget 1 (by omega)
  dsimp only [ws'] at h0 h1 ⊢
  rw [Nat.zero_add, h0, h1]
  have htake : (ws'.drop (off + 2)).take (ys.getD 1 0#64).toNat =
      (ys.drop 2).take (ys.getD 1 0#64).toNat := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hlen, hy]; omega
    · intro k hk1 hk2
      have hk : k < (ys.getD 1 0#64).toNat := by
        rw [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have heq := hget (2 + k) (by omega)
      have hlt1 : off + (2 + k) < ws'.length := by rw [hlen]; omega
      have hlt2 : 2 + k < ys.length := by rw [hy]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem hlt2, Option.getD_some] at heq
      have hidx : off + 2 + k = off + (2 + k) := by omega
      simpa [hidx] using heq
  dsimp only [ws'] at htake
  exact congrArg (fun l => if (ys.getD 0 0#64).toNat = 0 then Int.ofNat (limbsVal l)
    else -Int.ofNat (limbsVal l)) htake

public theorem sbnSlotWf_splice_disjoint (ws ys : List (BitVec 64))
    (off len off' maxLimbs : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len)
    (hdisj : off' + maxLimbs + 2 ≤ off ∨ off + len ≤ off')
    (hwf : sbnSlotWf ws off' maxLimbs) :
    sbnSlotWf (ws.take off ++ ys ++ ws.drop (off + len)) off' maxLimbs := by
  have hlen := list_splice_length ws ys off len hb hy
  apply sbnSlotWf_of_eq_range ws _ off' maxLimbs (by have := hwf.1; omega) _ hwf
  intro k hk
  rcases hdisj with hlt | hge
  · exact list_splice_getD_lt ws ys off len (off' + k) hb (by omega)
  · exact list_splice_getD_ge ws ys off len (off' + k) hb hy (by omega)

public theorem decodeSbnAt_splice_disjoint (ws ys : List (BitVec 64))
    (off len off' maxLimbs : Nat)
    (hb : off + len ≤ ws.length) (hy : ys.length = len)
    (hdisj : off' + maxLimbs + 2 ≤ off ∨ off + len ≤ off')
    (hwf : sbnSlotWf ws off' maxLimbs) :
    decodeSbnAt (ws.take off ++ ys ++ ws.drop (off + len)) off' = decodeSbnAt ws off' := by
  have hlen := list_splice_length ws ys off len hb hy
  apply decodeSbnAt_of_eq_range ws _ off' maxLimbs (by have := hwf.1; omega) _ hwf
  intro k hk
  rcases hdisj with hlt | hge
  · exact list_splice_getD_lt ws ys off len (off' + k) hb (by omega)
  · exact list_splice_getD_ge ws ys off len (off' + k) hb hy (by omega)

/-! ## 2. Accumulator Slice & Splice Lemmas -/

public theorem accBnWf_slice_of (as : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length)
    (hwf : accBnWf as off cap) :
    accBnWf ((as.drop off).take astr) 0 cap := by
  let sl := (as.drop off).take astr
  have hslLen : sl.length = astr := by
    simp [sl, List.length_take_of_le (show astr ≤ (as.drop off).length by simp; omega)]
  have hget : ∀ k, k < astr → sl.getD k 0#64 = as.getD (off + k) 0#64 := by
    intro k hk
    have hk1 : k < sl.length := by omega
    have hk2 : off + k < as.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some, sl, List.getElem_take, List.getElem_drop]
  rcases hwf with ⟨_, hp, hn⟩
  have h0 : sl.getD 0 0#64 = as.getD off 0#64 := by simpa using hget 0 (by omega)
  have h1 : sl.getD (0 + cap + 1) 0#64 = as.getD (off + cap + 1) 0#64 := by
    simpa [Nat.zero_add, Nat.add_assoc] using hget (cap + 1) (by omega)
  exact ⟨by rw [hslLen]; omega, by rw [h0]; exact hp, by rw [h1]; exact hn⟩

public theorem accBnVal_slice (as : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length)
    (hwf : accBnWf as off cap) :
    accBnVal ((as.drop off).take astr) 0 cap = accBnVal as off cap := by
  let sl := (as.drop off).take astr
  have hslLen : sl.length = astr := by
    simp [sl, List.length_take_of_le (show astr ≤ (as.drop off).length by simp; omega)]
  have hget : ∀ k, k < astr → sl.getD k 0#64 = as.getD (off + k) 0#64 := by
    intro k hk
    have hk1 : k < sl.length := by omega
    have hk2 : off + k < as.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some, sl, List.getElem_take, List.getElem_drop]
  rcases hwf with ⟨_, hp, hn⟩
  unfold accBnVal
  have h0 : sl.getD 0 0#64 = as.getD off 0#64 := by simpa using hget 0 (by omega)
  have h1 : sl.getD (0 + cap + 1) 0#64 = as.getD (off + cap + 1) 0#64 := by
    simpa [Nat.zero_add, Nat.add_assoc] using hget (cap + 1) (by omega)
  dsimp only [sl] at h0 h1 ⊢
  rw [h0, h1]
  have hpTake : (sl.drop (0 + 1)).take (as.getD off 0#64).toNat =
      (as.drop (off + 1)).take (as.getD off 0#64).toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k hk1 hk2
      have hk : k < (as.getD off 0#64).toNat := by
        simp only [List.length_take, List.length_drop, hslLen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, sl]
      congr 1; omega
  have hnTake : (sl.drop (0 + cap + 2)).take (as.getD (off + cap + 1) 0#64).toNat =
      (as.drop (off + cap + 2)).take (as.getD (off + cap + 1) 0#64).toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k hk1 hk2
      have hk : k < (as.getD (off + cap + 1) 0#64).toNat := by
        simp only [List.length_take, List.length_drop, hslLen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, sl]
      congr 1; omega
  dsimp only [sl] at hpTake hnTake
  rw [hpTake, hnTake]

public theorem accBnWf_splice_self (as ys : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length) (hy : ys.length = astr)
    (hwf : accBnWf ys 0 cap) :
    accBnWf (as.take off ++ ys ++ as.drop (off + astr)) off cap := by
  let as' := as.take off ++ ys ++ as.drop (off + astr)
  have hlen := list_splice_length as ys off astr hb hy
  have hget : ∀ k, k < astr → as'.getD (off + k) 0#64 = ys.getD k 0#64 :=
    fun k hk => list_splice_getD_mid as ys off astr k hb hy hk
  rcases hwf with ⟨_, hp, hn⟩
  have h0 : as'.getD off 0#64 = ys.getD 0 0#64 := by simpa using hget 0 (by omega)
  have h1 : as'.getD (off + cap + 1) 0#64 = ys.getD (0 + cap + 1) 0#64 := by
    simpa [Nat.zero_add, Nat.add_assoc] using hget (cap + 1) (by omega)
  exact ⟨by rw [hlen]; omega, by rw [h0]; exact hp, by rw [h1]; exact hn⟩

public theorem accBnVal_splice_self (as ys : List (BitVec 64)) (off cap astr : Nat)
    (hastr : astr = 2 * (cap + 1)) (hb : off + astr ≤ as.length) (hy : ys.length = astr)
    (hwf : accBnWf ys 0 cap) :
    accBnVal (as.take off ++ ys ++ as.drop (off + astr)) off cap = accBnVal ys 0 cap := by
  let as' := as.take off ++ ys ++ as.drop (off + astr)
  have hlen := list_splice_length as ys off astr hb hy
  have hget : ∀ k, k < astr → as'.getD (off + k) 0#64 = ys.getD k 0#64 :=
    fun k hk => list_splice_getD_mid as ys off astr k hb hy hk
  rcases hwf with ⟨_, hp, hn⟩
  unfold accBnVal
  have h0 : as'.getD off 0#64 = ys.getD 0 0#64 := by simpa using hget 0 (by omega)
  have h1 : as'.getD (off + cap + 1) 0#64 = ys.getD (0 + cap + 1) 0#64 := by
    simpa [Nat.zero_add, Nat.add_assoc] using hget (cap + 1) (by omega)
  dsimp only [as'] at h0 h1 ⊢
  rw [h0, h1]
  have hpTake : (as'.drop (off + 1)).take (ys.getD 0 0#64).toNat =
      (ys.drop (0 + 1)).take (ys.getD 0 0#64).toNat := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hlen, hy]; omega
    · intro k hk1 hk2
      have hk : k < (ys.getD 0 0#64).toNat := by
        rw [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have heq := hget (1 + k) (by omega)
      have h1' : off + (1 + k) < as'.length := by rw [hlen]; omega
      have h2' : 1 + k < ys.length := by rw [hy]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1',
        List.getElem?_eq_getElem h2', Option.getD_some] at heq
      simpa [Nat.add_assoc] using heq
  have hnTake : (as'.drop (off + cap + 2)).take (ys.getD (0 + cap + 1) 0#64).toNat =
      (ys.drop (0 + cap + 2)).take (ys.getD (0 + cap + 1) 0#64).toNat := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hlen, hy]; omega
    · intro k hk1 hk2
      have hk : k < (ys.getD (0 + cap + 1) 0#64).toNat := by
        rw [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have heq := hget (cap + 2 + k) (by omega)
      have h1' : off + (cap + 2 + k) < as'.length := by rw [hlen]; omega
      have h2' : cap + 2 + k < ys.length := by rw [hy]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1',
        List.getElem?_eq_getElem h2', Option.getD_some] at heq
      simpa [Nat.add_assoc] using heq
  dsimp only [as'] at hpTake hnTake
  rw [hpTake, hnTake]

public theorem accBnWf_splice_disjoint (as ys : List (BitVec 64))
    (off len off' cap : Nat)
    (hb : off + len ≤ as.length) (hy : ys.length = len)
    (hdisj : off' + 2 * (cap + 1) ≤ off ∨ off + len ≤ off')
    (hwf : accBnWf as off' cap) :
    accBnWf (as.take off ++ ys ++ as.drop (off + len)) off' cap := by
  have hlen := list_splice_length as ys off len hb hy
  rcases hwf with ⟨h1, h2, h3⟩
  have hg : ∀ k, k < 2 * (cap + 1) →
      (as.take off ++ ys ++ as.drop (off + len)).getD (off' + k) 0#64 = as.getD (off' + k) 0#64 :=
        by
    intro k hk
    rcases hdisj with hlt | hge
    · exact list_splice_getD_lt as ys off len (off' + k) hb (by omega)
    · exact list_splice_getD_ge as ys off len (off' + k) hb hy (by omega)
  have h0 : (as.take off ++ ys ++ as.drop (off + len)).getD off' 0#64 = as.getD off' 0#64 := by
    simpa using hg 0 (by omega)
  have hc : (as.take off ++ ys ++ as.drop (off + len)).getD (off' + cap + 1) 0#64 =
      as.getD (off' + cap + 1) 0#64 := by
    simpa [Nat.add_assoc] using hg (cap + 1) (by omega)
  exact ⟨by omega, by rw [h0]; exact h2, by rw [hc]; exact h3⟩

public theorem accBnVal_splice_disjoint (as ys : List (BitVec 64))
    (off len off' cap : Nat)
    (hb : off + len ≤ as.length) (hy : ys.length = len)
    (hdisj : off' + 2 * (cap + 1) ≤ off ∨ off + len ≤ off')
    (hwf : accBnWf as off' cap) :
    accBnVal (as.take off ++ ys ++ as.drop (off + len)) off' cap = accBnVal as off' cap := by
  have hlen := list_splice_length as ys off len hb hy
  rcases hwf with ⟨h1, h2, h3⟩
  let as' := as.take off ++ ys ++ as.drop (off + len)
  have hg : ∀ k, k < 2 * (cap + 1) → as'.getD (off' + k) 0#64 = as.getD (off' + k) 0#64 := by
    intro k hk
    rcases hdisj with hlt | hge
    · exact list_splice_getD_lt as ys off len (off' + k) hb (by omega)
    · exact list_splice_getD_ge as ys off len (off' + k) hb hy (by omega)
  unfold accBnVal
  have h0 : as'.getD off' 0#64 = as.getD off' 0#64 := by simpa using hg 0 (by omega)
  have hc : as'.getD (off' + cap + 1) 0#64 = as.getD (off' + cap + 1) 0#64 := by
    simpa [Nat.add_assoc] using hg (cap + 1) (by omega)
  dsimp only [as'] at h0 hc ⊢
  rw [h0, hc]
  have hpTake : (as'.drop (off' + 1)).take (as.getD off' 0#64).toNat =
      (as.drop (off' + 1)).take (as.getD off' 0#64).toNat := by
    apply list_take_drop_eq_of_getD as' as (off' + 1) _ (by rw [hlen]; omega) (by omega)
    intro k hk; simpa [Nat.add_assoc] using hg (1 + k) (by omega)
  have hnTake : (as'.drop (off' + cap + 2)).take (as.getD (off' + cap + 1) 0#64).toNat =
      (as.drop (off' + cap + 2)).take (as.getD (off' + cap + 1) 0#64).toNat := by
    apply list_take_drop_eq_of_getD as' as (off' + cap + 2) _ (by rw [hlen]; omega) (by omega)
    intro k hk; simpa [Nat.add_assoc] using hg (cap + 2 + k) (by omega)
  dsimp only [as'] at hpTake hnTake
  rw [hpTake, hnTake]

/-! ## 3. Fact & Branch-Frame Region Preservation + `BnSemInv` -/

public theorem bnFactSlotsWf_of_eq_region (fs fs' : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (idx + 1) * fstr ≤ fs'.length)
    (h : ∀ k, k < fstr → fs'.getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    bnFactSlotsWf fs' nVars maxLimbs ss fstr idx := by
  intro j hj
  have hmul : (j + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
  have hmul' : idx * fstr + 1 + j * ss + 2 + maxLimbs ≤ (idx + 1) * fstr := by
    have : (idx + 1) * fstr = idx * fstr + fstr := Nat.succ_mul idx fstr
    have : (j + 1) * ss = j * ss + ss := Nat.succ_mul j ss
    omega
  apply sbnSlotWf_of_eq_range fs fs' (idx * fstr + 1 + j * ss) maxLimbs (by omega) _ (hwf j hj)
  intro k hk
  have : 1 + j * ss + k < fstr := by
    have : (j + 1) * ss = j * ss + ss := Nat.succ_mul j ss
    omega
  simpa [Nat.add_assoc] using h (1 + j * ss + k) this

public theorem decodeBnFact_of_eq_region (fs fs' : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (idx + 1) * fstr ≤ fs'.length)
    (h : ∀ k, k < fstr → fs'.getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    decodeBnFact fs' nVars ss fstr idx = decodeBnFact fs nVars ss fstr idx := by
  have hslot : ∀ j, j < nVars + 2 →
      decodeSbnAt fs' (idx * fstr + 1 + j * ss) = decodeSbnAt fs (idx * fstr + 1 + j * ss) := by
    intro j hj
    have hmul : (j + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
    have hmul' : idx * fstr + 1 + j * ss + 2 + maxLimbs ≤ (idx + 1) * fstr := by
      have : (idx + 1) * fstr = idx * fstr + fstr := Nat.succ_mul idx fstr
      have : (j + 1) * ss = j * ss + ss := Nat.succ_mul j ss
      omega
    apply decodeSbnAt_of_eq_range fs fs' (idx * fstr + 1 + j * ss) maxLimbs (by omega) _ (hwf j hj)
    intro k hk
    have : 1 + j * ss + k < fstr := by
      have : (j + 1) * ss = j * ss + ss := Nat.succ_mul j ss
      omega
    simpa [Nat.add_assoc] using h (1 + j * ss + k) this
  unfold decodeBnFact
  dsimp only
  have hk0 : fs'.getD (idx * fstr) 0#64 = fs.getD (idx * fstr) 0#64 := by
    simpa using h 0 (by omega)
  have hd : decodeSbnAt fs' (idx * fstr + 1) = decodeSbnAt fs (idx * fstr + 1) := by
    simpa using hslot 0 (by omega)
  have hc : decodeSbnAt fs' (idx * fstr + 1 + ss) = decodeSbnAt fs (idx * fstr + 1 + ss) := by
    simpa [Nat.one_mul] using hslot 1 (by omega)
  rw [hk0, hd, hc]
  congr 1
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  exact hslot (2 + v) (by omega)

public theorem bnFrameSlotsWf_of_eq_region (bs bs' : List (BitVec 64))
    (nVars maxLimbs ss fstr j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (j + 1) * (fstr + 1) ≤ bs'.length)
    (h : ∀ k, k < fstr + 1 →
      bs'.getD (j * (fstr + 1) + k) 0#64 = bs.getD (j * (fstr + 1) + k) 0#64)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    bnFrameSlotsWf bs' nVars maxLimbs ss fstr j := by
  intro s hs
  have hmul : (s + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
  have hmul' : j * (fstr + 1) + 2 + s * ss + 2 + maxLimbs ≤ (j + 1) * (fstr + 1) := by
    have : (j + 1) * (fstr + 1) = j * (fstr + 1) + (fstr + 1) := Nat.succ_mul j (fstr + 1)
    have : (s + 1) * ss = s * ss + ss := Nat.succ_mul s ss
    omega
  apply sbnSlotWf_of_eq_range bs bs' (j * (fstr + 1) + 2 + s * ss) maxLimbs (by omega) _ (hwf s hs)
  intro k hk
  have : 2 + s * ss + k < fstr + 1 := by
    have : (s + 1) * ss = s * ss + ss := Nat.succ_mul s ss
    omega
  simpa [Nat.add_assoc] using h (2 + s * ss + k) this

public theorem decodeBnFrame_of_eq_region (bs bs' : List (BitVec 64))
    (nVars maxLimbs ss fstr j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hlen : (j + 1) * (fstr + 1) ≤ bs'.length)
    (h : ∀ k, k < fstr + 1 →
      bs'.getD (j * (fstr + 1) + k) 0#64 = bs.getD (j * (fstr + 1) + k) 0#64)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := by
  have hslot : ∀ s, s < nVars + 2 →
      decodeSbnAt bs' (j * (fstr + 1) + 2 + s * ss) =
        decodeSbnAt bs (j * (fstr + 1) + 2 + s * ss) := by
    intro s hs
    have hmul : (s + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
    have hmul' : j * (fstr + 1) + 2 + s * ss + 2 + maxLimbs ≤ (j + 1) * (fstr + 1) := by
      have : (j + 1) * (fstr + 1) = j * (fstr + 1) + (fstr + 1) := Nat.succ_mul j (fstr + 1)
      have : (s + 1) * ss = s * ss + ss := Nat.succ_mul s ss
      omega
    apply decodeSbnAt_of_eq_range bs bs' (j * (fstr + 1) + 2 + s * ss) maxLimbs (by
      omega) _ (hwf s hs)
    intro k hk
    have : 2 + s * ss + k < fstr + 1 := by
      have : (s + 1) * ss = s * ss + ss := Nat.succ_mul s ss
      omega
    simpa [Nat.add_assoc] using h (2 + s * ss + k) this
  unfold decodeBnFrame
  dsimp only
  have h0 : bs'.getD (j * (fstr + 1)) 0#64 = bs.getD (j * (fstr + 1)) 0#64 := by
    simpa using h 0 (by omega)
  have h1 : bs'.getD (j * (fstr + 1) + 1) 0#64 = bs.getD (j * (fstr + 1) + 1) 0#64 :=
    h 1 (by omega)
  have hd : decodeSbnAt bs' (j * (fstr + 1) + 2) = decodeSbnAt bs (j * (fstr + 1) + 2) := by
    simpa using hslot 0 (by omega)
  have hc : decodeSbnAt bs' (j * (fstr + 1) + 2 + ss) =
      decodeSbnAt bs (j * (fstr + 1) + 2 + ss) := by
    simpa [Nat.one_mul] using hslot 1 (by omega)
  rw [h0, h1, hd, hc]
  congr 2
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  exact hslot (2 + v) (by omega)

/-! ## 4. 6-Slot `tmp` Split/Rejoin & Common `sbnSlot` Write Lemmas -/

public theorem bn_tmp_split6 (tmp : BitVec 64) (ts : List (BitVec 64)) (tstr : Nat)
    (hlen : ts.length = 6 * tstr) :
    array64 tmp ts =
      (array64 tmp (ts.take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * tstr)) ((ts.drop tstr).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) ((ts.drop (2 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) ((ts.drop (3 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) ((ts.drop (4 * tstr)).take tstr) ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) (ts.drop (5 * tstr))) := by
  have ha : ∀ k : Nat, tmp + BitVec.ofNat 64 (8 * (k * tstr)) + BitVec.ofNat 64 (8 * tstr) =
      tmp + BitVec.ofNat 64 (8 * ((k + 1) * tstr)) := by
    intro k; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, ← Nat.mul_add, ← Nat.succ_mul]
  rw [array64_split_at tmp ts tstr (by omega)]
  rw [array64_split_at (tmp + BitVec.ofNat 64 (8 * tstr)) (ts.drop tstr) tstr (by simp; omega)]
  rw [show tmp + BitVec.ofNat 64 (8 * tstr) + BitVec.ofNat 64 (8 * tstr) =
      tmp + BitVec.ofNat 64 (8 * (2 * tstr)) by simpa [Nat.one_mul] using ha 1]
  rw [List.drop_drop, show tstr + tstr = 2 * tstr by omega]
  rw [array64_split_at (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) (ts.drop (2 * tstr)) tstr
    (by simp; omega)]
  rw [ha 2, List.drop_drop, show 2 * tstr + tstr = 3 * tstr by omega]
  rw [array64_split_at (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) (ts.drop (3 * tstr)) tstr
    (by simp; omega)]
  rw [ha 3, List.drop_drop, show 3 * tstr + tstr = 4 * tstr by omega]
  rw [array64_split_at (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) (ts.drop (4 * tstr)) tstr
    (by simp; omega)]
  rw [ha 4, List.drop_drop, show 4 * tstr + tstr = 5 * tstr by omega]
  ac_rfl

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
  have hlen : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).length = 6 * tstr := by
    simp [h0, h1, h2, h3, h4, h5]; omega
  rw [bn_tmp_split6 tmp (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5) tstr hlen]
  have ht0 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).take tstr = t0 := by
    simp only [List.append_assoc]; rw [← h0, List.take_left]
  have hd1 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop tstr = t1 ++ t2 ++ t3 ++ t4 ++ t5 := by
    simp only [List.append_assoc]; rw [← h0, List.drop_left]
  have ht1 : ((t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop tstr).take tstr = t1 := by
    rw [hd1]; simp only [List.append_assoc]; rw [← h1, List.take_left]
  have hd2 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (2 * tstr) = t2 ++ t3 ++ t4 ++ t5 := by
    have : 2 * tstr = (t0 ++ t1).length := by simp [h0, h1]; omega
    rw [this]; simp only [List.append_assoc]
    rw [show t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ t5)))) =
      (t0 ++ t1) ++ (t2 ++ (t3 ++ (t4 ++ t5))) by simp [List.append_assoc], List.drop_left]
  have ht2 : ((t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (2 * tstr)).take tstr = t2 := by
    rw [hd2]; simp only [List.append_assoc]; rw [← h2, List.take_left]
  have hd3 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (3 * tstr) = t3 ++ t4 ++ t5 := by
    have : 3 * tstr = (t0 ++ t1 ++ t2).length := by simp [h0, h1, h2]; omega
    rw [this]
    rw [show t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 =
      (t0 ++ t1 ++ t2) ++ (t3 ++ t4 ++ t5) by simp [List.append_assoc], List.drop_left]
  have ht3 : ((t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (3 * tstr)).take tstr = t3 := by
    rw [hd3]; simp only [List.append_assoc]; rw [← h3, List.take_left]
  have hd4 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (4 * tstr) = t4 ++ t5 := by
    have : 4 * tstr = (t0 ++ t1 ++ t2 ++ t3).length := by simp [h0, h1, h2, h3]; omega
    rw [this]
    rw [show t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 =
      (t0 ++ t1 ++ t2 ++ t3) ++ (t4 ++ t5) by simp [List.append_assoc], List.drop_left]
  have ht4 : ((t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (4 * tstr)).take tstr = t4 := by
    rw [hd4]; rw [← h4, List.take_left]
  have hd5 : (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5).drop (5 * tstr) = t5 := by
    have : 5 * tstr = (t0 ++ t1 ++ t2 ++ t3 ++ t4).length := by simp [h0, h1, h2, h3, h4]; omega
    rw [this, List.drop_left]
  rw [ht0, ht1, ht2, ht3, ht4, hd5]

public theorem sbnSlotWf_u64_pos (os : List (BitVec 64)) (d : BitVec 64) (maxLimbs : Nat)
    (hml : 1 ≤ maxLimbs) (hlen : maxLimbs + 2 ≤ os.length) (hd : d ≠ 0#64) :
    sbnSlotWf (((os.set 0 0#64).set 1 1#64).set 2 d) 0 maxLimbs ∧
      decodeSbnAt (((os.set 0 0#64).set 1 1#64).set 2 d) 0 = Int.ofNat d.toNat := by
  have h0 : 0 < os.length := by omega
  have h1 : 1 < os.length := by omega
  have h2 : 2 < os.length := by omega
  constructor
  · refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · left; simp [List.getD_eq_getElem?_getD, h0, List.getElem_set_ne]
    · simp [List.getD_eq_getElem?_getD, h1, List.getElem_set_ne]; omega
    · intro hz; simp [List.getD_eq_getElem?_getD, h1, List.getElem_set_ne] at hz
    · intro _; simp [List.getD_eq_getElem?_getD, h1, h2, List.getElem_set_ne, hd]
  · unfold decodeSbnAt
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.length_set, h0, h1,
      List.getElem?_eq_getElem, Option.getD_some,
      List.getElem_set_ne (by decide : 2 ≠ 0),
      List.getElem_set_ne (by decide : 1 ≠ 0),
      List.getElem_set_ne (by decide : 2 ≠ 1),
      List.getElem_set_self, BitVec.toNat_ofNat, ↓reduceIte]
    have htake : ((((os.set 0 0#64).set 1 1#64).set 2 d).drop 2).take 1 = [d] := by
      cases os with
      | nil => simp at h2
      | cons a r =>
        cases r with
        | nil => simp at h2
        | cons b s =>
          cases s with
          | nil => simp at h2
          | cons c t => rfl
    rw [htake]; simp [limbsVal]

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
  rcases hsame with ⟨_, hm0, hm2, hm4, hm5, hm6, hm7, _, _⟩
  rcases hInv with ⟨_, hbwf, hBwf, hSinv⟩
  unfold BnSemInv
  dsimp only
  rw [hm0, hm2, hm4, hm5, hm6, hm7, hsp, hnf]
  have ⟨hBwf', hSinv'⟩ := stackInv_append_derived ctx
    (decodeBnFacts fs (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
      (ms.getD 7 0#64).toNat (ms.getD 2 0#64).toNat)
    (decodeBnFacts fs' (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
      (ms.getD 7 0#64).toNat (ms.getD 2 0#64).toNat)
    (ms.getD 1 0#64).toNat
    (decodeBnBStack bs (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
      (ms.getD 7 0#64).toNat (ms.getD 4 0#64).toNat)
    (ms.getD 3 0#64).toNat
    (decodeBnFact fs' (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
      (ms.getD 7 0#64).toNat (ms.getD 1 0#64).toNat)
    hBwf hSinv
    (fun i hi => by
      rw [decodeBnFacts_getD _ _ _ _ _ _ (by omega), decodeBnFacts_getD _ _ _ _ _ _ (by omega)]
      exact hpres i hi)
    (decodeBnFacts_getD _ _ _ _ _ _ (by omega))
    (fun hAll => hnew fun i hi => by
      have := hAll i hi
      rwa [decodeBnFacts_getD _ _ _ _ _ _ (by omega)] at this)
  exact ⟨hwf', hbwf, hBwf', hSinv'⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
