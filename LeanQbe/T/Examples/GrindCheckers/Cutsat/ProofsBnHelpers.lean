/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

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

private theorem list_splice_getD_ge (ws ys : List (BitVec 64)) (off len k : Nat)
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

private theorem list_take_drop_eq_of_getD (xs ys : List (BitVec 64)) (off n : Nat)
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

private theorem drop_take_len_getD (ws : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ ws.length) :
    ((ws.drop off).take len).length = len ∧
    ∀ k, k < len → ((ws.drop off).take len).getD k 0#64 = ws.getD (off + k) 0#64 := by
  have hl : ((ws.drop off).take len).length = len := by
    simp [List.length_take_of_le (show len ≤ (ws.drop off).length by simp; omega)]
  refine ⟨hl, fun k hk => ?_⟩
  have hk1 : k < ((ws.drop off).take len).length := by omega
  have hk2 : off + k < ws.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2, Option.getD_some, List.getElem_take, List.getElem_drop]

public theorem sbnSlotWf_slice_of (ws : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ ws.length)
    (hwf : sbnSlotWf ws off maxLimbs) :
    sbnSlotWf ((ws.drop off).take ss) 0 maxLimbs := by
  have ⟨hslLen, hget⟩ := drop_take_len_getD ws off ss hb
  rcases hwf with ⟨_, hneg, hle, hz, hnz⟩
  have h0 : ((ws.drop off).take ss).getD 0 0#64 = ws.getD off 0#64 := by
    simpa using hget 0 (by omega)
  have h1 : ((ws.drop off).take ss).getD 1 0#64 = ws.getD (off + 1) 0#64 := hget 1 (by omega)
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
  have ⟨hslLen0, hget⟩ := drop_take_len_getD ws off ss hb
  have hslLen : sl.length = ss := hslLen0
  unfold decodeSbnAt
  have h0 : sl.getD 0 0#64 = ws.getD off 0#64 := by simpa using hget 0 (by omega)
  have h1 : sl.getD 1 0#64 = ws.getD (off + 1) 0#64 := hget 1 (by omega)
  dsimp only [sl] at h0 h1 ⊢
  rw [Nat.zero_add, h0, h1]
  have htake : (sl.drop 2).take (ws.getD (off + 1) 0#64).toNat =
      (ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k hk1 _
      simp only [List.getElem_take, List.getElem_drop, sl]
      congr 1; omega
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
  have ⟨hslLen, hget⟩ := drop_take_len_getD as off astr hb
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
  have ⟨hslLen0, hget⟩ := drop_take_len_getD as off astr hb
  have hslLen : sl.length = astr := hslLen0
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
    · intro k _ _; simp only [List.getElem_take, List.getElem_drop, sl]; congr 1; omega
  have hnTake : (sl.drop (0 + cap + 2)).take (as.getD (off + cap + 1) 0#64).toNat =
      (as.drop (off + cap + 2)).take (as.getD (off + cap + 1) 0#64).toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k _ _; simp only [List.getElem_take, List.getElem_drop, sl]; congr 1; omega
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
  sep_perm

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
    xs[0]'(by omega) = xs.getD 0 0#64 ∧ xs[0 / 8]'(by omega) = xs.getD 0 0#64 ∧
    xs[8 / 8]'(by omega) = xs.getD 1 0#64 :=
  have g : ∀ k (hk : k < 2), xs[k]'(by omega) = xs.getD k 0#64 := fun k _ =>
    (getD0_eq_getElem xs k (by omega)).symm
  ⟨g 0 (by decide), g 0 (by decide), g 1 (by decide)⟩

public theorem bn_meta_finish_set1 (ms msJ : List (BitVec 64))
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hnfLt : (ms.getD 1 0#64).toNat + 1 < 2 ^ 64)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := msJ.set 1 (ms.getD 1 0#64 + 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧ ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
    (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  let ms' := msJ.set 1 (ms.getD 1 0#64 + 1#64)
  have hg : ∀ k, k < 16 → k ≠ 1 → ms'.getD k 0#64 = msJ.getD k 0#64 :=
    fun k _ hne => getD0_set_ne msJ 1 k _ hne
  have hs : ∀ k, k < 16 ∧ k ≠ 1 ∧ k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64 :=
    fun k ⟨hk, h1, h10⟩ => (hg k hk h1).trans (hPres k hk h10)
  refine ⟨by simp [hmsJ], ⟨by simp [hmsJ], hs 0 (by decide), hs 2 (by decide),
    hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide),
    hs 9 (by decide)⟩, hs 3 (by decide), ?_, hg 10 (by decide) (by decide)⟩
  rw [getD0_set_self msJ 1 _ (by omega)]; exact bv64_add1_toNat _ (by omega)

public theorem bn_meta_branch_set13 (ms msJ : List (BitVec 64))
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hnfLt : (ms.getD 1 0#64).toNat < 4096) (hspLt : (ms.getD 3 0#64).toNat < 256)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := (msJ.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧
    (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    (ms'.getD 3 0#64).toNat = (ms.getD 3 0#64).toNat + 1 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  let ms1 := msJ.set 1 (ms.getD 1 0#64 + 1#64)
  let ms' := ms1.set 3 (ms.getD 3 0#64 + 1#64)
  have hs : ∀ k, k < 16 ∧ k ≠ 1 ∧ k ≠ 3 ∧ k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64 :=
    fun k ⟨hk, h1, h3, h10⟩ => by
      rw [getD0_set_ne ms1 3 k _ h3, getD0_set_ne msJ 1 k _ h1, hPres k hk h10]
  refine ⟨by simp [hmsJ], ⟨by simp [hmsJ], hs 0 (by decide), hs 2 (by decide),
    hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide),
    hs 9 (by decide)⟩, ?_, ?_, ?_⟩
  · rw [getD0_set_ne ms1 3 1 _ (by decide), getD0_set_self msJ 1 _ (by omega)]
    exact bv64_add1_toNat _ (by omega)
  · rw [getD0_set_self ms1 3 _ (by simp [ms1, hmsJ])]
    exact bv64_add1_toNat _ (by omega)
  · rw [getD0_set_ne ms1 3 10 _ (by decide), getD0_set_ne msJ 1 10 _ (by decide)]

public theorem bn_meta_pop_set13 (ms msJ : List (BitVec 64)) (savedN : BitVec 64)
    (_hms : ms.length = 16) (hmsJ : msJ.length = 16)
    (hsnLt : savedN.toNat < 4096) (hspPos : 0 < (ms.getD 3 0#64).toNat)
    (hPres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64) :
    let ms' := (msJ.set 1 (savedN + 1#64)).set 3 (ms.getD 3 0#64 - 1#64)
    ms'.length = 16 ∧ BnMetaSameCfg ms ms' ∧
    (ms'.getD 1 0#64).toNat = savedN.toNat + 1 ∧
    (ms'.getD 3 0#64).toNat + 1 = (ms.getD 3 0#64).toNat ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  let ms1 := msJ.set 1 (savedN + 1#64)
  let ms' := ms1.set 3 (ms.getD 3 0#64 - 1#64)
  have hs : ∀ k, k < 16 ∧ k ≠ 1 ∧ k ≠ 3 ∧ k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64 :=
    fun k ⟨hk, h1, h3, h10⟩ => by
      rw [getD0_set_ne ms1 3 k _ h3, getD0_set_ne msJ 1 k _ h1, hPres k hk h10]
  refine ⟨by simp [hmsJ], ⟨by simp [hmsJ], hs 0 (by decide), hs 2 (by decide),
    hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide),
    hs 9 (by decide)⟩, ?_, ?_, ?_⟩
  · rw [getD0_set_ne ms1 3 1 _ (by decide), getD0_set_self msJ 1 _ (by omega)]
    exact bv64_add1_toNat _ (by omega)
  · rw [getD0_set_self ms1 3 _ (by simp [ms1, hmsJ]), bv64_sub1_toNat hspPos]; omega
  · rw [getD0_set_ne ms1 3 10 _ (by decide), getD0_set_ne msJ 1 10 _ (by decide)]

public theorem sbnSlotWf_of_zero_hdr (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hlen : off + 2 + maxLimbs ≤ ws.length)
    (h0 : ws.getD off 0#64 = 0#64) (h1 : ws.getD (off + 1) 0#64 = 0#64) :
    sbnSlotWf ws off maxLimbs :=
  ⟨hlen, Or.inl (by rw [h0]; rfl), by rw [h1]; exact Nat.zero_le _,
    fun _ => by rw [h0]; rfl, fun hp => by rw [h1] at hp; exact absurd hp (by decide)⟩

public theorem decodeSbnAt_zero_of_len_zero (ws : List (BitVec 64)) (off : Nat)
    (h1 : ws.getD (off + 1) 0#64 = 0#64) : decodeSbnAt ws off = 0 := by
  unfold decodeSbnAt; rw [h1]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, limbsVal]
  split <;> rfl

public theorem slot_disj (base s t maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hne : s ≠ t) :
    (base + s * ss) + maxLimbs + 2 ≤ base + t * ss ∨ base + t * ss + ss ≤ base + s * ss := by
  by_cases hlt : s < t
  · left; have h1 := mul_step_le (k := ss) hlt; omega
  · right; have h1 := mul_step_le (k := ss) (show t < s by omega); omega

public theorem sbnSlot_msb_nz (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) (hpos : 0 < (xs.getD 1 0#64).toNat) :
    let ln := (xs.getD 1 0#64).toNat
    (xs.drop 2)[ln - 1]! ≠ 0#64 ∧ 0 < limbsVal ((xs.drop 2).take ln) ∧
    limbLenNat (limbsVal ((xs.drop 2).take ln)) = ln := by
  rcases hwf with ⟨hblen, _, hle, _, hnz⟩; simp only [Nat.zero_add] at hblen hle hnz
  let ln := (xs.getD 1 0#64).toNat
  have hlnD : ln ≤ (xs.drop 2).length := by simp only [List.length_drop]; omega
  have hms : (xs.drop 2)[ln - 1]! ≠ 0#64 := by
    have h1 := hnz hpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    rw [getElem!_pos (xs.drop 2) (ln - 1) (by omega), List.getElem_drop]
    simpa only [show 2 + (ln - 1) = 2 + ln - 1 by omega] using h1
  have hne : (xs.drop 2).take ln ≠ [] := fun he => by
    have := congrArg List.length he
    simp only [List.length_take_of_le hlnD, List.length_nil] at this; omega
  have hlast : ((xs.drop 2).take ln).getLast! ≠ 0#64 := by
    rw [LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.list_getLast!_eq_getLast _ hne,
      List.getLast_eq_getElem hne]
    simp only [List.length_take_of_le hlnD, List.getElem_take]
    rw [← getElem!_pos (xs.drop 2) (ln - 1) (by omega)]; exact hms
  have htrim : limbLenNat (limbsVal ((xs.drop 2).take ln)) = ln := by
    have h := LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbLenNat_eq_length_of_trimmed hne hlast
    rwa [List.length_take_of_le hlnD] at h
  exact ⟨hms, LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbLenNat_pos_iff.mp
    (by dsimp only [ln] at htrim; omega), htrim⟩

public theorem sbnSlotWf_hdr_copy (h0 : BitVec 64) (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length)
    (h01 : h0.toNat = 0 ∨ h0.toNat = 1) (h0z : (src.getD 1 0#64).toNat = 0 → h0.toNat = 0) :
    let s1 := src.getD 1 0#64
    let out := h0 :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs ∧
      decodeSbnAt out 0 = if h0.toNat = 0 then Int.ofNat (limbsVal ((src.drop 2).take s1.toNat))
        else -Int.ofNat (limbsVal ((src.drop 2).take s1.toNat)) := by
  rcases hwf with ⟨hsrcLen, _, hlenLe, _, hnz⟩
  simp only [Nat.zero_add] at hsrcLen hlenLe hnz; dsimp only; let s1 := src.getD 1 0#64
  have hs1Le : s1.toNat ≤ maxLimbs := hlenLe
  have hltS : s1.toNat ≤ (src.drop 2).length := by simp only [List.length_drop]; omega
  have hltD : s1.toNat ≤ (dst.drop 2).length := by simp only [List.length_drop]; omega
  let body' := (src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat
  have hbodyLen : ((src.drop 2).take (src.getD 1 0#64).toNat ++
      (dst.drop 2).drop (src.getD 1 0#64).toNat).length = dst.length - 2 := by
    have hltS' : (src.getD 1 0#64).toNat ≤ (src.drop 2).length := hltS
    have hltD' : (src.getD 1 0#64).toNat ≤ (dst.drop 2).length := hltD
    simp only [List.length_append, List.length_take_of_le hltS', List.length_drop]; omega
  have htake : body'.take s1.toNat = (src.drop 2).take s1.toNat := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hltS]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine ⟨by simp only [List.length_cons, hbodyLen]; omega,
    ⟨by simp only [Nat.zero_add, List.length_cons, hbodyLen]; omega, h01, hlenLe, h0z, fun hpos =>
      ?_⟩,
    by rw [decodeSbnAt_cons2, htake]⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at hpos ⊢
  have hs1Pos : 0 < s1.toNat := hpos
  change ((h0 :: s1 :: body')[2 + s1.toNat - 1]?.getD 0#64) ≠ 0#64
  rw [show 2 + s1.toNat - 1 = (s1.toNat - 1) + 2 by omega]; simp only [List.getElem?_cons_succ]
  have hbodyLen' : body'.length = dst.length - 2 := hbodyLen
  rw [List.getElem?_eq_getElem (show s1.toNat - 1 < body'.length by omega), Option.getD_some,
    List.getElem_append_left (by rw [List.length_take_of_le hltS]; omega),
    List.getElem_take, List.getElem_drop]
  have hnz' := hnz hpos
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hnz'
  have heq : src[2 + (s1.toNat - 1)]'(by omega) =
      src[2 + (src.getD 1 0#64).toNat - 1]'(by omega) := by
    have hpos' : 0 < (src.getD 1 0#64).toNat := hs1Pos
    congr 1; change 2 + ((src.getD 1 0#64).toNat - 1) = _; omega
  rw [heq]; exact hnz'

public theorem sbn_slot_copy_wf (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (_hmlLe : maxLimbs ≤ 64) (hwf : sbnSlotWf src 0 maxLimbs) (hdst : maxLimbs + 2 ≤ dst.length) :
    let ng := src.getD 0 0#64; let ln := src.getD 1 0#64
    let body' := (src.drop 2).take ln.toNat ++ (dst.drop 2).drop ln.toNat
    (ng :: ln :: body').length = dst.length ∧
    sbnSlotWf (ng :: ln :: body') 0 maxLimbs ∧
    decodeSbnAt (ng :: ln :: body') 0 = decodeSbnAt src 0 := by
  have ⟨hL, hW, hD⟩ := sbnSlotWf_hdr_copy (src.getD 0 0#64) src dst maxLimbs hwf (by omega)
    hwf.2.1 hwf.2.2.2.1
  exact ⟨hL, hW, hD.trans (decodeSbnAt_eq_of_wf src maxLimbs hwf).2.2.2.2.2.symm⟩

public theorem limbsVal_pos_of_sbnSlotWf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    0 < limbsVal ((ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat) := by
  have hb : off + (maxLimbs + 2) ≤ ws.length := by have := hwf.1; omega
  have hwfSl := sbnSlotWf_slice_of ws off maxLimbs (maxLimbs + 2) rfl hb hwf
  have ⟨hslLen, hget⟩ := drop_take_len_getD ws off (maxLimbs + 2) hb
  have h1 : ((ws.drop off).take (maxLimbs + 2)).getD 1 0#64 = ws.getD (off + 1) 0#64 :=
    hget 1 (by omega)
  have hpos := (sbnSlot_msb_nz _ maxLimbs hwfSl (by rw [h1]; exact bv64_pos_of_ne0 hne)).2.1
  have htk : (((ws.drop off).take (maxLimbs + 2)).drop 2).take (ws.getD (off + 1) 0#64).toNat =
      (ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat := by
    have hle := hwf.2.2.1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hslLen]; omega
    · intro k _ _; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  rwa [h1, htk] at hpos

public theorem bn_slice1_ex (facts ptr : BitVec 64) (fs : List (BitVec 64)) (off ss : Nat)
    (hb : off + ss ≤ fs.length) (hp : ptr = facts + BitVec.ofNat 64 (8 * off)) :
    ∃ G : Mem 64 → Prop, array64 facts fs = (array64 ptr ((fs.drop off).take ss) ⋆ G) ∧
      ∀ sl' : List (BitVec 64), sl'.length = ss →
        (array64 ptr sl' ⋆ G) = array64 facts (fs.take off ++ sl' ++ fs.drop (off + ss)) :=
  ⟨array64 facts (fs.take off) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off + ss))) (fs.drop (off + ss)),
   by rw [hp]; exact array64_slice_out facts fs off ss hb,
   fun sl' hsl => by rw [hp]; exact array64_slice_in facts fs sl' off ss hb hsl⟩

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
  have hiBnd : (i + 1) * fstr ≤ nFacts * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hiSucc : (i + 1) * fstr = i * fstr + fstr := Nat.succ_mul i fstr
  have heq : ∀ k, k < fstr → fs'.getD (i * fstr + k) 0#64 = fs.getD (i * fstr + k) 0#64 :=
    fun k hk => list_splice_getD_lt fs ys off len (i * fstr + k) hb (by omega)
  exact ⟨decodeBnFact_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr (by omega) heq
      (hwfAll i hi),
    bnFactSlotsWf_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr (by omega) heq
      (hwfAll i hi)⟩

public theorem sbnSlotWf_splice_cons (fs odiv : List (BitVec 64)) (kW : BitVec 64)
    (off maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hb : off + (1 + ss) ≤ fs.length)
    (ho : odiv.length = ss) (hwf : sbnSlotWf odiv 0 maxLimbs) :
    let fs' := fs.take off ++ (kW :: odiv) ++ fs.drop (off + (1 + ss))
    fs'.length = fs.length ∧ fs'.getD off 0#64 = kW ∧
    sbnSlotWf fs' (off + 1) maxLimbs ∧ decodeSbnAt fs' (off + 1) = decodeSbnAt odiv 0 := by
  intro fs'; have hy : (kW :: odiv).length = 1 + ss := by simp only [List.length_cons, ho]; omega
  let ws := fs.set off kW
  have heq : fs' = ws.take (off + 1) ++ odiv ++ ws.drop (off + 1 + ss) := by
    have htake : ws.take (off + 1) = fs.take off ++ [kW] := by
      apply List.ext_getElem
      · rw [List.length_take_of_le (by simp only [ws, List.length_set]; omega), List.length_append,
          List.length_take_of_le (by omega), List.length_singleton]
      · intro k hk1 _
        have hkl : k < off + 1 := by
          simp only [ws, List.length_take, List.length_set] at hk1; omega
        rw [List.getElem_take]; by_cases hlt : k < off
        · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
            List.getElem_set_ne (by omega)]
        · have hkEq : k = off := by omega
          subst hkEq
          rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
          simp [ws, List.length_take_of_le (show k ≤ fs.length by omega)]
    have hdrop : ws.drop (off + 1 + ss) = fs.drop (off + (1 + ss)) := by
      apply List.ext_getElem; · simp only [ws, List.length_drop, List.length_set]; omega
      · intro k _ _; simp only [ws, List.getElem_drop,
          List.getElem_set_ne (show off ≠ off + 1 + ss + k by omega)]; congr 1; omega
    dsimp only [fs']; rw [htake, hdrop]; simp [List.append_assoc]
  exact ⟨list_splice_length fs (kW :: odiv) off (1 + ss) hb hy,
    by simpa only [fs', Nat.add_zero, List.getD_cons_zero] using
         list_splice_getD_mid fs (kW :: odiv) off (1 + ss) 0 hb hy (by omega),
    by rw [heq]; exact sbnSlotWf_splice_self ws odiv (off + 1) maxLimbs ss hss
         (by simp only [ws, List.length_set]; omega) ho hwf,
    by rw [heq]; exact decodeSbnAt_splice_self ws odiv (off + 1) maxLimbs ss hss
         (by simp only [ws, List.length_set]; omega) ho hwf⟩

public theorem ptr_off_add3_eq (p a b c : BitVec 64) (na nb nc : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc) :
    p + a * 8#64 + b * 8#64 + c * 8#64 = p + BitVec.ofNat 64 (8 * (na + nb + nc)) := by
  have hv (x : BitVec 64) (n : Nat) (hx : x.toNat = n) : x = BitVec.ofNat 64 n :=
    hx ▸ (Common.bv64_ofNat_toNat x).symm
  rw [hv a na ha, hv b nb hb, hv c nc hc,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 2; omega

public theorem ptr_off_add2_eq (p a b : BitVec 64) (na nb : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    p + a * 8#64 + b * 8#64 = p + BitVec.ofNat 64 (8 * (na + nb)) := by
  simpa using ptr_off_add3_eq p a b 0#64 na nb 0 ha hb rfl

public theorem ptr_off_add1_eq (p a : BitVec 64) (na : Nat) (ha : a.toNat = na) :
    p + a * 8#64 = p + BitVec.ofNat 64 (8 * na) := by
  simpa using ptr_off_add2_eq p a 0#64 na 0 ha rfl

public theorem bn_tmp_ptrs5_eq (tmp capBv : BitVec 64) (cap : Nat) (hcap : capBv.toNat = cap) :
    tmp + (capBv + 2#64) * 8#64 = tmp + BitVec.ofNat 64 (8 * (cap + 2)) ∧
    tmp + (2#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (2 * (cap + 2))) ∧
    tmp + (3#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (3 * (cap + 2))) ∧
    tmp + (4#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (4 * (cap + 2))) ∧
    tmp + (5#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (5 * (cap + 2))) := by
  have hc : capBv = BitVec.ofNat 64 cap := hcap ▸ (Common.bv64_ofNat_toNat capBv).symm
  rw [hc]
  have h2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
  have h3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have h5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h2, h8]; try rw [h3]; try rw [h4]; try rw [h5]
     simp only [← BitVec.ofNat_add, ← BitVec.ofNat_mul]; congr 2; omega)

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
  exact ⟨ts.take tstr, (ts.drop tstr).take tstr, (ts.drop (2 * tstr)).take tstr,
    (ts.drop (3 * tstr)).take tstr, (ts.drop (4 * tstr)).take tstr, ts.drop (5 * tstr),
    by simp [List.length_take_of_le (show tstr ≤ ts.length by omega)],
    take_drop_len (by omega), take_drop_len (by omega), take_drop_len (by omega),
    take_drop_len (by omega), by simp [hlen]; omega, by fperm hm⟩

public theorem bn_tmp_rejoin6_sep {tmp : BitVec 64} {t0 t1 t2 t3 t4 t5 : List (BitVec 64)}
    {tstr : Nat} {R : Mem 64 → Prop} {m : Mem 64} (h0 : t0.length = tstr) (h1 : t1.length = tstr)
    (h2 : t2.length = tstr) (h3 : t3.length = tstr) (h4 : t4.length = tstr) (h5 : t5.length = tstr)
    (hm : (array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R) m) :
    (array64 tmp (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5) ⋆ R) m := by
  rw [← bn_tmp_join6 tmp t0 t1 t2 t3 t4 t5 tstr h0 h1 h2 h3 h4 h5]; fperm hm

end LeanQbe.T.Examples.GrindCheckers.Cutsat
