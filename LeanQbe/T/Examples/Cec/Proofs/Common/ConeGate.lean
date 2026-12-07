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

public theorem encodeGate64_lo_u32 (l r : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l r &&& 4294967295) = l.toBitVec := by
  unfold encodeGate64
  have hff : ∀ i < 32, (4294967295#64).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · have hi64 : i < 64 := by omega
    simp [hi, hi64, hff i hi]
  · simp [hi]

public theorem encodeGate64_hi_u32 (l r : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l r >>> 32) = r.toBitVec := by
  unfold encodeGate64
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · have hlt : 32 + i < 64 := by omega
    simp [hi, hlt, BitVec.getLsbD_ushiftRight, show ¬ (32 + i < 32) by omega]
  · simp [hi]

public theorem encodeGate64_lo_toNat (l0 l1 : UInt32) :
    (encodeGate64 l0 l1 &&& 4294967295).toNat % 2 ^ 32 = l0.toNat := by
  have h := congrArg BitVec.toNat (encodeGate64_lo_u32 l0 l1)
  rwa [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (4294967295 : BitVec 64).toNat = 4294967295 from rfl] at h

public theorem encodeGate64_hi_toNat (l0 l1 : UInt32) :
    (encodeGate64 l0 l1).toNat / 2 ^ OfNat.ofNat 32 % 2 ^ 32 = l1.toNat := by
  have h := congrArg BitVec.toNat (encodeGate64_hi_u32 l0 l1)
  rwa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h

public theorem bv32_ushr1_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv32_shl1_eq_ofNat {v : BitVec 32} (hv : v.toNat < 0x80000000) :
    v <<< 1 = BitVec.ofNat 32 (v.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  change (v <<< (1 : Nat)).toNat = (BitVec.ofNat 32 (v.toNat * 2)).toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

public theorem bv32_xor1_eq_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    BitVec.ofNat 32 loc ^^^ (1 : BitVec 32) = BitVec.ofNat 32 (loc ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : loc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hloc (by decide)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc, Nat.mod_eq_of_lt hx]
  rfl

public theorem bv32_shl1_or_and1_raw {n2l : List (BitVec 32)} {l : UInt32}
    (hl : l.toNat / 2 < n2l.length) :
    (n2l[l.toNat / 2]'hl <<< (1 : BitVec 32)) ||| (l.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (mapLocalLit n2l l).toNat := by
  have hget : n2l[l.toNat / 2]?.getD cecNone32 = n2l[l.toNat / 2]'hl := by
    simp [List.getElem?_eq_getElem hl]
  unfold mapLocalLit
  simp only [hget]
  apply BitVec.eq_of_toNat_eq
  change ((n2l[l.toNat / 2]'hl <<< (1 : BitVec 32)) |||
      (l.toBitVec &&& (1 : BitVec 32))).toNat =
    ((UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat) % 2 ^ 32
  have hlt : (UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  rw [Nat.mod_eq_of_lt hlt]
  rfl

public theorem bv32_xor_rhs_and1 {tl : Nat} (htl : tl < 2 ^ 32) (rhs : UInt32) :
    BitVec.ofNat 32 tl ^^^ (rhs.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (tl ^^^ (rhs.toNat % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (rhs.toBitVec &&& (1 : BitVec 32)).toNat = rhs.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  have hx : tl ^^^ (rhs.toNat % 2) < 2 ^ 32 :=
    Nat.xor_lt_two_pow htl (by omega : rhs.toNat % 2 < 2 ^ 32)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hand,
    Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt hx]

public theorem bv32_xor_and1_ushr1 (w o : BitVec 32) :
    ((w ^^^ (o &&& 1#32)) >>> 1) = (w >>> 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_ushiftRight]

public theorem bv32_xor_and1_ushr1_lt {w o : BitVec 32} {n : Nat}
    (hw : w.toNat / 2 < n) : ((w ^^^ (o &&& 1#32)) >>> 1).toNat < n := by
  rw [bv32_xor_and1_ushr1, bv32_ushr1_div2]
  exact hw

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
