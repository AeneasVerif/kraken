/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Shared Gate-Word, `ConePartialMap` & Substitution Helpers (`Cec.Proofs.Common.ConeGate`)

Pure lemmas shared across `Cec.Proofs.ArtBridge` and `Cec.Proofs.ConeSim`:
- Gate/literal BitVec packing (`u32_ofBitVec_lsr1_toNat`, `decodeGate64_encodeGate64`)
- Partial cone map lookup and insertion (`conePartialMap_lookup_lt`, `conePartialMap_lookup_v_lt`,
  `conePartialMap_insert`, `coneCutMap_init_zero`, `coneCutMap_insert`)
- Target-update preservation (`substInv_set_target_same`, `substOk_set_target_eval`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.Common

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-! ## 1. BitVec Literal & Gate-Word Packing -/

public theorem u32_ofBitVec_lsr1_toNat (x : BitVec 32) :
    (UInt32.ofBitVec x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rfl

public theorem decodeGate64_encodeGate64 (l r : UInt32) :
    decodeGate64 (encodeGate64 l r) = (l, r) := by
  unfold decodeGate64 encodeGate64
  have hlo : ((l.toBitVec.zeroExtend 64 ||| (r.toBitVec.zeroExtend 64 <<< 32)).truncate 32) =
      l.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, hi]
  have hhi : (((l.toBitVec.zeroExtend 64 ||| (r.toBitVec.zeroExtend 64 <<< 32)) >>> 32).truncate
      32) = r.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, hi, show 32 + i < 64 by omega,
      show ¬ (32 + i < 32) by omega, show i < 64 by omega]
  rw [hlo, hhi]

/-! ## 2. `ConePartialMap` & Cut-Map Invariant Helpers -/

public theorem conePartialMap_lookup_lt {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 2 ^ 32) {nd : Nat} (hnd : nd < newCap) {v : BitVec 32}
    (hn2l : n2l[nd]? = some v) (hne : v ≠ cecNone32) :
    ∃ k < nv, l2n[k]? = some (BitVec.ofNat 32 nd) ∧ v = BitVec.ofNat 32 k := by
  rcases hpm with ⟨_, _, hnv, hcap, hfwd, _, hnone⟩
  by_cases hex : ∃ k, k < nv ∧ l2n[k]? = some (BitVec.ofNat 32 nd)
  · rcases hex with ⟨k, hk, hlk⟩
    obtain ⟨nd', hlk', _, hn2l'⟩ := hfwd k hk
    rw [hlk] at hlk'
    injection hlk' with hnd_eq
    have hto : nd'.toNat = nd := by
      have : nd'.toNat = (BitVec.ofNat 32 nd).toNat := by rw [← hnd_eq]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rw [hto, hn2l] at hn2l'
    injection hn2l' with hv_eq
    exact ⟨k, hk, hlk, hv_eq⟩
  · have hn := hnone nd hnd fun k hk h => hex ⟨k, hk, h⟩
    rw [hn2l] at hn
    injection hn with h
    exact absurd h hne

public theorem conePartialMap_lookup_v_lt {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hcap_lt : newCap < 2 ^ 32) {nd : Nat} (hnd : nd < newCap) {v : BitVec 32}
    (hn2l : n2l[nd]? = some v) (hne : v ≠ cecNone32) :
    v.toNat < nv := by
  obtain ⟨k, hk, _, hv⟩ := conePartialMap_lookup_lt hpm hcap_lt hnd hn2l hne
  have hnv := hpm.2.2.1
  have hcap := hpm.2.2.2.1
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

public theorem conePartialMap_insert {newLen newCap nv : Nat}
    {n2l l2n : List (BitVec 32)} (hpm : ConePartialMap newLen newCap nv n2l l2n)
    (hnv_lt : nv < newLen) (hcap_lt : newCap < 2 ^ 32)
    {nd : BitVec 32} (hnd : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    ConePartialMap newLen newCap (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) := by
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hcap_le, hfwd, hinj, hnone⟩
  have hcec_val : cecNone32.toNat = 4294967295 := rfl
  refine ⟨by simp [hn2l_len], by simp [hl2n_len], by omega, hcap_le, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkn : k = nv
    · subst hkn
      exact ⟨nd, by rw [List.getElem?_set_self (by omega)], hnd,
        by rw [List.getElem?_set_self (by omega)]⟩
    · obtain ⟨nd', hlk, hnd'_lt, hn2l'⟩ := hfwd k (by omega)
      have hne_nd : nd.toNat ≠ nd'.toNat := by
        intro heq
        rw [← heq, hn2l] at hn2l'
        injection hn2l' with hbv
        have hk_eq : (BitVec.ofNat 32 k).toNat = cecNone32.toNat := by rw [← hbv]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk_eq
        omega
      exact ⟨nd', by rw [List.getElem?_set_ne (by omega)]; exact hlk, hnd'_lt,
        by rw [List.getElem?_set_ne hne_nd]; exact hn2l'⟩
  · intro k1 k2 hk1 hk2 hne hsame
    by_cases h1 : k1 = nv
    · rw [h1] at hsame
      obtain ⟨nd2, h2, _, hn2⟩ := hfwd k2 (by omega)
      rw [List.getElem?_set_self (by omega), List.getElem?_set_ne (by omega)] at hsame
      rw [← hsame] at h2
      injection h2 with hnd_eq
      have hto : nd2.toNat = nd.toNat := by rw [← hnd_eq]
      rw [hto, hn2l] at hn2
      injection hn2 with hbv
      have hcec : cecNone32.toNat = (BitVec.ofNat 32 k2).toNat := by rw [hbv]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcec
      omega
    · by_cases h2 : k2 = nv
      · rw [h2] at hsame
        obtain ⟨nd1, h1', _, hn1⟩ := hfwd k1 (by omega)
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at hsame
        rw [hsame] at h1'
        injection h1' with hnd_eq
        have hto : nd1.toNat = nd.toNat := by rw [← hnd_eq]
        rw [hto, hn2l] at hn1
        injection hn1 with hbv
        have hcec : cecNone32.toNat = (BitVec.ofNat 32 k1).toNat := by rw [hbv]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcec
        omega
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hsame
        exact hinj k1 k2 (by omega) (by omega) hne hsame
  · intro nd' hnd' hall
    have hnd_ne : nd' ≠ nd.toNat := by
      intro heq
      have hmem := hall nv (by omega)
      rw [List.getElem?_set_self (by omega)] at hmem
      apply hmem
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem?_set_ne (Ne.symm hnd_ne)]
    refine hnone nd' hnd' fun k hk => ?_
    have hm := hall k (by omega)
    rwa [List.getElem?_set_ne (by omega)] at hm

public theorem coneCutMap_init_zero {newLen newCap : Nat} {n2l l2n : List (BitVec 32)}
    (h1 : 1 ≤ newLen) (hle : newLen ≤ newCap) (hcap_lt : newCap < 2 ^ 32)
    (hclr : LocalClearInv newCap n2l) (hl2n : l2n.length = newCap) :
    1 = 1 + 0 ∧
    ConePartialMap newLen newCap 1 (n2l.set 0 0#32) (l2n.set 0 0#32) ∧
    (l2n.set 0 0#32)[0]? = some 0#32 ∧
    (n2l.set 0 0#32)[0]? = some 0#32 ∧
    ∀ k, 1 ≤ k → k < 1 →
      ∃ nd, (l2n.set 0 0#32)[k]? = some nd ∧ 0 < nd.toNat ∧ nd.toNat < newLen := by
  have hpm0 : ConePartialMap newLen newCap 0 n2l l2n :=
    ⟨hclr.1, hl2n, Nat.zero_le _, hle, fun _ h => by omega, fun _ _ h => by omega,
      fun nd hnd _ => hclr.2 nd hnd⟩
  have h0to : (0#32 : BitVec 32).toNat = 0 := rfl
  have hn2l_len : n2l.length = newCap := hclr.1
  have hpm1 := conePartialMap_insert hpm0 (by omega) hcap_lt (nd := 0#32)
    (by rw [h0to]; omega) (hclr.2 0 (by omega))
  rw [h0to] at hpm1
  refine ⟨rfl, hpm1, List.getElem?_set_self (by rw [hl2n]; omega),
    List.getElem?_set_self (by rw [hn2l_len]; omega), fun _ hk1 hk2 => by omega⟩

public theorem coneCutMap_insert {newLen newCap k nv : Nat} {n2l l2n : List (BitVec 32)}
    (hcm : nv = 1 + k ∧ ConePartialMap newLen newCap nv n2l l2n ∧
      l2n[0]? = some 0#32 ∧ n2l[0]? = some 0#32 ∧
      ∀ j, 1 ≤ j → j < nv → ∃ nd, l2n[j]? = some nd ∧ 0 < nd.toNat ∧ nd.toNat < newLen)
    (hnv_lt : nv < newLen) (hcap_lt : newCap < 2 ^ 32)
    {nd : BitVec 32} (hnd_pos : 0 < nd.toNat) (hnd_lt : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    nv + 1 = 1 + (k + 1) ∧
    ConePartialMap newLen newCap (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) ∧
    (l2n.set nv nd)[0]? = some 0#32 ∧
    (n2l.set nd.toNat (BitVec.ofNat 32 nv))[0]? = some 0#32 ∧
    ∀ j, 1 ≤ j → j < nv + 1 →
      ∃ nd', (l2n.set nv nd)[j]? = some nd' ∧ 0 < nd'.toNat ∧ nd'.toNat < newLen := by
  rcases hcm with ⟨hnv_eq, hpm, hl0, hn0, hpos⟩
  have hpm' := conePartialMap_insert hpm hnv_lt hcap_lt hnd_lt hn2l
  have hl2n_len : l2n.length = newCap := hpm.2.1
  have hcap_le : newLen ≤ newCap := hpm.2.2.2.1
  refine ⟨by omega, hpm', ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hl0
  · rw [List.getElem?_set_ne (by omega)]; exact hn0
  · intro j hj1 hj2
    by_cases hjn : j = nv
    · subst hjn
      exact ⟨nd, List.getElem?_set_self (by omega), hnd_pos, hnd_lt⟩
    · obtain ⟨nd', hlk', hp', hlt'⟩ := hpos j hj1 (by omega)
      exact ⟨nd', by rw [List.getElem?_set_ne (by omega)]; exact hlk', hp', hlt'⟩

/-! ## 3. Duplicate-Target-Safe `SubstInv` & `SubstOk` Updates -/

public theorem substInv_set_target_same {s : CecCtxState} {sub : List (BitVec 32)}
    {t rwLit : BitVec 32} (hinv : SubstInv s sub)
    (hpi : s.n_pi.toNat < t.toNat) (hcur : t.toNat < s.cur.toNat)
    (hrw : rwLit.toNat / 2 < s.new_len.toNat) :
    SubstInv s (sub.set t.toNat rwLit) := by
  rcases hinv with ⟨hlen, hge, hle, h0, hpis, hbd⟩
  have ht_len : t.toNat < sub.length := by omega
  refine ⟨by rw [List.length_set, hlen], hge, hle, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h0
  · intro i hi1 hi2
    rw [List.getElem?_set_ne (by omega)]; exact hpis i hi1 hi2
  · intro i hi
    by_cases heq : t.toNat = i
    · subst heq
      rw [List.getElem?_set_self ht_len]
      exact ⟨rwLit, rfl, hrw⟩
    · rw [List.getElem?_set_ne heq]; exact hbd i hi

public theorem substOk_set_target_eval {orig ng : Aig} {s : CecCtxState}
    {sub : List (BitVec 32)} {t rwLit : BitVec 32}
    (hnewLen : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hsubLen : sub.length = s.orig_len.toNat)
    (hcurLe : s.cur.toNat ≤ s.orig_len.toNat)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (htLt : t.toNat < s.cur.toNat)
    (hrwBd : rwLit.toNat / 2 < s.new_len.toNat)
    (heval : ∀ ρ : Nat → Bool,
      ng.evalLit ρ (UInt32.ofBitVec rwLit) = orig.evalLit ρ (UInt32.ofNat (2 * t.toNat))) :
    SubstOk orig ng ((sub.set t.toNat rwLit).map UInt32.ofBitVec).toArray s.cur.toNat := by
  have ht_sub : t.toNat < sub.length := by omega
  have hmap_sz : ((sub.set t.toNat rwLit).map UInt32.ofBitVec).toArray.size =
      orig.A + 1 + orig.nodes.size := by
    simp only [List.size_toArray, List.length_map, List.length_set]
    simpa [List.size_toArray, List.length_map] using hsok.subst_sz
  have hget_set : ∀ n,
      ((sub.set t.toNat rwLit).map UInt32.ofBitVec).toArray.getD n 0 =
        if t.toNat = n then UInt32.ofBitVec rwLit
        else (sub.map UInt32.ofBitVec).toArray.getD n 0 := by
    intro n
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_set,
      List.getElem?_map]
    by_cases h : t.toNat = n
    · subst h
      rw [List.getElem?_set_self (by simp; exact ht_sub)]; simp
    · rw [List.getElem?_set_ne h]; simp [h]
  refine ⟨hsok.orig_wf, hsok.new_wf, hsok.atoms_eq, hsok.cur_ge, hsok.cur_le,
    hmap_sz, ?_, ?_⟩
  · intro n hn
    rw [hget_set n]
    split
    · rw [u32_ofBitVec_lsr1_toNat]; omega
    · exact hsok.subst_bd n hn
  · intro n hn ρ
    rw [hget_set n]
    split
    · next htn =>
      subst htn; exact heval ρ
    · exact hsok.subst_ok n hn ρ

end LeanQbe.T.Examples.Cec.Proofs.Common
