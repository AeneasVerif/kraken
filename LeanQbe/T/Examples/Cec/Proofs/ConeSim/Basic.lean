/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.CutSim
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
public import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure & Frame Helpers for `Cec.Proofs.ConeSim` (`ConeSim.Basic`)

Provides:
1. Pure `ConePartialMap`, `SimCutMapInv`, and `SimCutOk` step preservation lemmas.
2. `dimBs_split_sim` / `dimBs_join_sim` for `array64 s.dimacs_buf vals` in `dimacs_buf`.
3. `SubstInv` / `SubstOk` target-update preservation and 64-bit mask/XOR helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## 1. `ConePartialMap`, `SimCutMapInv`, & `SimCutOk` Helpers -/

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

public theorem simCutMapInv_init_zero {newLen newCap : Nat} {n2l l2n : List (BitVec 32)}
    (h1 : 1 ≤ newLen) (hle : newLen ≤ newCap) (hcap_lt : newCap < 2 ^ 32)
    (hclr : LocalClearInv newCap n2l) (hl2n : l2n.length = newCap) :
    SimCutMapInv newLen newCap 0 1 (n2l.set 0 0#32) (l2n.set 0 0#32) := by
  have hpm0 : ConePartialMap newLen newCap 0 n2l l2n :=
    ⟨hclr.1, hl2n, Nat.zero_le _, hle, fun _ h => by omega, fun _ _ h => by omega,
      fun nd hnd _ => hclr.2 nd hnd⟩
  have hn2l_len : n2l.length = newCap := hclr.1
  have h0_to : (0#32 : BitVec 32).toNat = 0 := rfl
  have hpm1 := conePartialMap_insert hpm0 (by omega) hcap_lt (nd := 0#32)
    (by rw [h0_to]; omega) (hclr.2 0 (by omega))
  rw [h0_to] at hpm1
  have hl2n_0 : (l2n.set 0 0#32)[0]? = some 0#32 :=
    List.getElem?_set_self (i := 0) (by rw [hl2n]; omega)
  have hn2l_0 : (n2l.set 0 0#32)[0]? = some 0#32 :=
    List.getElem?_set_self (i := 0) (by rw [hn2l_len]; omega)
  refine ⟨rfl, hpm1, hl2n_0, hn2l_0, ?_⟩
  intro k hk1 hk2; omega

public theorem simCutMapInv_insert {newLen newCap k nv : Nat} {n2l l2n : List (BitVec 32)}
    (hcm : SimCutMapInv newLen newCap k nv n2l l2n)
    (hnv_lt : nv < newLen) (hcap_lt : newCap < 2 ^ 32)
    {nd : BitVec 32} (hnd_pos : 0 < nd.toNat) (hnd_lt : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    SimCutMapInv newLen newCap (k + 1) (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) := by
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

public theorem simCutOk_base {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {ng : Aig} {nCut nv : Nat}
    (haig : NewAigInv s newW ng)
    (hcm : SimCutMapInv s.new_len.toNat s.new_cap.toNat nCut nv n2l l2n) :
    SimCutOk ng n2l l2n cone nCut 0 := by
  rcases hcm with ⟨hnv_eq, hpm, hl0, hn0, _⟩
  have hng_sz : ng.A + 1 + ng.nodes.size = s.new_len.toNat := haig.2.2.1.symm
  refine ⟨haig.1, hl0, hn0, ?_, ?_, fun i hi => by omega⟩
  · intro v hv
    obtain ⟨nd, hlk, hnd_lt, hn2l⟩ := hpm.2.2.2.2.1 v (by omega)
    exact ⟨nd, hlk, by omega, hn2l⟩
  · intro nd v hn2l hv
    have hnd_lt : nd < s.new_cap.toNat := by
      have := (List.getElem?_eq_some_iff.mp hn2l).1
      rw [hpm.1] at this; exact this
    have hcap_bd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := haig.2.2.2.2.1
    have hcn : cecMaxNodesNat = 0x04000000 := rfl
    have hco : cecMaxOutNat = 1048576 := rfl
    have hcec_v : cecNone32.toNat = 4294967295 := rfl
    have hnv_le := hpm.2.2.1; have hcap_le := hpm.2.2.2.1
    have hv_ne : v ≠ cecNone32 := by
      intro heq; subst heq; omega
    obtain ⟨k, hk, hlk, hv_eq⟩ := conePartialMap_lookup_lt hpm s.new_cap.isLt hnd_lt hn2l hv_ne
    have hv_to : v.toNat = k := by
      rw [hv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hv_to]
    exact ⟨by omega, hlk⟩

public theorem simCutOk_step {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {ng : Aig} {nCut i nv : Nat}
    {nd v0 v1 : BitVec 32} {gate : UInt32 × UInt32}
    (haig : NewAigInv s newW ng)
    (hnv_eq : nv = 1 + nCut + i)
    (hnv_lt : nv < s.new_len.toNat)
    (hpm : ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n)
    (hsim : SimCutOk ng n2l l2n cone nCut i)
    (hcone_i : cone[i]? = some nd)
    (hnd_pi : s.n_pi.toNat < nd.toNat) (hnd_lt : nd.toNat < s.new_len.toNat)
    (hnd_none : n2l[nd.toNat]? = some cecNone32)
    (hgate : ng.nodes[nd.toNat - (ng.A + 1)]? = some gate)
    (hv0 : n2l[(gate.1 >>> 1).toNat]? = some v0) (hv0_ne : v0 ≠ cecNone32)
    (hv1 : n2l[(gate.2 >>> 1).toNat]? = some v1) (hv1_ne : v1 ≠ cecNone32) :
    let n2l' := n2l.set nd.toNat (BitVec.ofNat 32 nv)
    let l2n' := l2n.set nv nd
    ConePartialMap s.new_len.toNat s.new_cap.toNat (nv + 1) n2l' l2n' ∧
    SimCutOk ng n2l' l2n' cone nCut (i + 1) := by
  intro n2l' l2n'
  have hcap_lt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hcap_bd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := haig.2.2.2.2.1
  have hcn : cecMaxNodesNat = 0x04000000 := rfl
  have hco : cecMaxOutNat = 1048576 := rfl
  have hcec_v : cecNone32.toNat = 4294967295 := rfl
  have hpm' := conePartialMap_insert hpm hnv_lt hcap_lt hnd_lt hnd_none
  have hngA : ng.A = s.n_pi.toNat := haig.2.1.symm
  have hngSz : ng.A + 1 + ng.nodes.size = s.new_len.toNat := haig.2.2.1.symm
  have hl0_eq : l2n'[0]? = some 0#32 := by
    rw [List.getElem?_set_ne (by omega)]; exact hsim.zero_l2n
  have hn0_eq : n2l'[0]? = some 0#32 := by
    rw [List.getElem?_set_ne (by omega)]; exact hsim.zero_n2l
  have hn2l_keep : ∀ (x : Nat) (v : BitVec 32), n2l[x]? = some v → v ≠ cecNone32 →
      n2l'[x]? = some v := by
    intro x v hx hvne
    have hx_ne : nd.toNat ≠ x := by
      intro heq; subst heq; rw [hnd_none] at hx; exact hvne (Option.some.inj hx.symm)
    rw [List.getElem?_set_ne hx_ne]; exact hx
  refine ⟨hpm', ⟨haig.1, hl0_eq, hn0_eq, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨nd', hlk, hnd'_lt, hn2l'⟩ := hpm'.2.2.2.2.1 v (by omega)
    exact ⟨nd', hlk, by omega, hn2l'⟩
  · intro nd' v hn2l' hv
    have hnd'_lt : nd' < s.new_cap.toNat := by
      have := (List.getElem?_eq_some_iff.mp hn2l').1
      rw [hpm'.1] at this; exact this
    have hnv_le' := hpm'.2.2.1; have hcap_le' := hpm'.2.2.2.1
    have hv_ne : v ≠ cecNone32 := by
      intro heq; subst heq; omega
    obtain ⟨k, hk, hlk, hv_eq⟩ := conePartialMap_lookup_lt hpm' hcap_lt hnd'_lt hn2l' hv_ne
    have hv_to : v.toNat = k := by
      rw [hv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hv_to]
    exact ⟨by omega, hlk⟩
  · intro j hj
    by_cases hji : j < i
    · obtain ⟨nd0, gate0, u0, u1, hcone0, hA0, hlen0, hlk0, hgate0, hu0, hu0_lt, hu1, hu1_lt⟩ :=
        hsim.gates_ok j hji
      have hu0_ne : u0 ≠ cecNone32 := by
        intro heq; subst heq; omega
      have hu1_ne : u1 ≠ cecNone32 := by
        intro heq; subst heq; omega
      refine ⟨nd0, gate0, u0, u1, hcone0, hA0, hlen0, ?_, hgate0, ?_, hu0_lt, ?_, hu1_lt⟩
      · rw [List.getElem?_set_ne (by omega)]; exact hlk0
      · exact hn2l_keep _ _ hu0 hu0_ne
      · exact hn2l_keep _ _ hu1 hu1_ne
    · have hjeq : j = i := by omega
      subst hjeq
      have hg1_lt : (gate.1 >>> 1).toNat < s.new_cap.toNat := by
        have := (List.getElem?_eq_some_iff.mp hv0).1; rw [hpm.1] at this; exact this
      have hg2_lt : (gate.2 >>> 1).toNat < s.new_cap.toNat := by
        have := (List.getElem?_eq_some_iff.mp hv1).1; rw [hpm.1] at this; exact this
      have hv0_lt : v0.toNat < nv := conePartialMap_lookup_v_lt hpm hcap_lt hg1_lt hv0 hv0_ne
      have hv1_lt : v1.toNat < nv := conePartialMap_lookup_v_lt hpm hcap_lt hg2_lt hv1 hv1_ne
      have hlk_nv : l2n'[1 + nCut + j]? = some nd := by
        rw [← hnv_eq]; exact List.getElem?_set_self (by rw [hpm.2.1]; have := hpm.2.2.2.1; omega)
      refine ⟨nd, gate, v0, v1, hcone_i, by omega, by omega, hlk_nv, hgate,
        hn2l_keep _ _ hv0 hv0_ne, by omega, hn2l_keep _ _ hv1 hv1_ne, by omega⟩

/-! ## 2. `dimBs_split_sim` / `dimBs_join_sim` & BitVec Helpers -/

public theorem dimBs_split_sim {p : BitVec 64} {dimBs : List UInt8}
    {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : 8 * k ≤ dimBs.length) (hfit : dimBs.length ≤ 2 ^ 64)
    (hm : (bytesMem p dimBs ⋆ R) m) :
    ∃ (vals : List (BitVec 64)) (tail : List UInt8),
      vals.length = k ∧
      tail.length = dimBs.length - 8 * k ∧
      (array64 p vals ⋆ bytesMem (p + BitVec.ofNat 64 (8 * k)) tail ⋆ R) m := by
  have hsp := bytesMem_split p dimBs hk
  rw [hsp] at hm
  have htake : (dimBs.take (8 * k)).length = 8 * k := by simp [List.length_take]; omega
  have hdrop : (dimBs.drop (8 * k)).length = dimBs.length - 8 * k := by simp
  have hm1 : (bytesMem p (dimBs.take (8 * k)) ⋆
      (bytesMem (p + BitVec.ofNat 64 (8 * k)) (dimBs.drop (8 * k)) ⋆ R)) m := by
    framecalc using hm
  obtain ⟨vals, hlen, hm2⟩ := bytesMem_to_array64_frame k htake (by omega) hm1
  exact ⟨vals, dimBs.drop (8 * k), hlen, hdrop, by framecalc using hm2⟩

public theorem dimBs_join_sim {p : BitVec 64} {vals : List (BitVec 64)}
    {tail : List UInt8} {k dimCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : vals.length = k) (ht : tail.length = dimCap - 8 * k) (hk : 8 * k ≤ dimCap)
    (hm : (array64 p vals ⋆ bytesMem (p + BitVec.ofNat 64 (8 * k)) tail ⋆ R) m) :
    ∃ dimBs' : List UInt8, dimBs'.length = dimCap ∧ (bytesMem p dimBs' ⋆ R) m := by
  have hm1 : (array64 p vals ⋆
      (bytesMem (p + BitVec.ofNat 64 (8 * k)) tail ⋆ R)) m := by
    framecalc using hm
  obtain ⟨bs, hbs_len, hm2⟩ := array64_to_bytesMem_frame hm1
  have hm3 : ((bytesMem p bs ⋆ bytesMem (p + BitVec.ofNat 64 bs.length) tail) ⋆ R) m := by
    rw [hbs_len, hv]
    framecalc using hm2
  rw [bytesMem_join rfl] at hm3
  exact ⟨bs ++ tail, by simp [hbs_len, hv, ht]; omega, hm3⟩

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

public theorem bv64_word_xor_mask_getLsbD (w : BitVec 64) (l : UInt32) {b : Nat} (hb : b < 64) :
    let m : BitVec 64 := if (l.toBitVec &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64
    (w ^^^ m).getLsbD b = xor (w.getLsbD b) ((l &&& 1) != 0) := by
  dsimp only
  have hpol : ((l.toBitVec &&& 1#32) ≠ 0#32) ↔ ((l &&& 1) != 0) = true := by
    change ((l &&& 1).toBitVec ≠ 0#32) ↔ ((l &&& 1) != 0) = true
    rw [bne_iff_ne]
    constructor
    · intro h heq; apply h; rw [heq]; rfl
    · intro h heq; apply h; exact UInt32.eq_of_toBitVec_eq heq
  by_cases hp : (l.toBitVec &&& 1#32) ≠ 0#32
  · have hpt : ((l &&& 1) != 0) = true := hpol.mp hp
    have hff : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD b = true := by
      have : ∀ j : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD j.1 = true := by decide
      exact this ⟨b, hb⟩
    simp [hp, hpt, BitVec.getLsbD_xor, hff]
  · have hpf : ((l &&& 1) != 0) = false := Bool.eq_false_iff.mpr (mt hpol.mpr hp)
    simp [hp, hpf]

/-! ## 3. `SubstInv` & `SubstOk` Target Update Helpers -/

public theorem substInv_set_target_sim {s s' : CecCtxState} {sub : List (BitVec 32)}
    {target rwLit : BitVec 32}
    (hs : s' = { s with hints_pos := s'.hints_pos })
    (hinv : SubstInv s sub)
    (hnpi : s.n_pi.toNat < target.toNat) (hcur : target.toNat < s.cur.toNat)
    (hrw : (rwLit >>> 1).toNat < s.new_len.toNat) :
    SubstInv s' (sub.set target.toNat rwLit) := by
  rcases hinv with ⟨hlen, hge, hle, h0, hpis, hbd⟩
  have hnpi_eq : s'.n_pi = s.n_pi := by rw [hs]
  have hcur_eq : s'.cur = s.cur := by rw [hs]
  have horig_eq : s'.orig_len = s.orig_len := by rw [hs]
  have hnew_eq : s'.new_len = s.new_len := by rw [hs]
  have ht_len : target.toNat < sub.length := by omega
  refine ⟨by rw [List.length_set, hlen, horig_eq],
    by rw [hnpi_eq, hcur_eq]; exact hge,
    by rw [hcur_eq, horig_eq]; exact hle,
    ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega : target.toNat ≠ 0)]; exact h0
  · intro i hi1 hi2
    rw [hnpi_eq] at hi2
    rw [List.getElem?_set_ne (by omega : target.toNat ≠ i)]
    exact hpis i hi1 hi2
  · intro i hi
    rw [hcur_eq] at hi
    by_cases heq : target.toNat = i
    · subst heq
      rw [List.getElem?_set_self ht_len]
      exact ⟨rwLit, rfl, by rw [hnew_eq]; exact hrw⟩
    · rw [List.getElem?_set_ne heq]
      obtain ⟨v, hv, hvb⟩ := hbd i hi
      exact ⟨v, hv, by rw [hnew_eq]; exact hvb⟩

public theorem substOk_set_target_sim {orig ng : Aig} {s : CecCtxState}
    {sub : List (BitVec 32)} {newW : List (BitVec 64)} {target tw rwLit : BitVec 32}
    (haig : NewAigInv s newW ng)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hcur_le : s.cur.toNat ≤ s.orig_len.toNat) (hlen : sub.length = s.orig_len.toNat)
    (ht_lt : target.toNat < s.cur.toNat)
    (htw : sub[target.toNat]? = some tw)
    (hrw_bd : (rwLit >>> 1).toNat < s.new_len.toNat)
    (heq : ∀ ρ : Nat → Bool,
      ng.evalLit ρ (UInt32.ofBitVec tw) = ng.evalLit ρ (UInt32.ofBitVec rwLit)) :
    SubstOk orig ng ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray s.cur.toNat := by
  have hnew_len : s.new_len.toNat = ng.A + 1 + ng.nodes.size := haig.2.2.1
  have ht_sub : target.toNat < sub.length := by omega
  have hmap_sz : ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.size =
      orig.A + 1 + orig.nodes.size := by
    simp only [List.size_toArray, List.length_map, List.length_set]
    simpa [List.size_toArray, List.length_map] using hsok.subst_sz
  have hget_set : ∀ n,
      ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.getD n 0 =
        if target.toNat = n then UInt32.ofBitVec rwLit
        else (sub.map UInt32.ofBitVec).toArray.getD n 0 := by
    intro n
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_set,
      List.getElem?_map]
    by_cases h : target.toNat = n
    · subst h
      rw [List.getElem?_set_self (by simp; exact ht_sub)]
      simp
    · rw [List.getElem?_set_ne h]
      simp [h]
  refine ⟨hsok.orig_wf, hsok.new_wf, hsok.atoms_eq, hsok.cur_ge, hsok.cur_le,
    hmap_sz, ?_, ?_⟩
  · intro n hn
    rw [hget_set n]
    split
    · show (rwLit >>> 1).toNat < ng.A + 1 + ng.nodes.size
      omega
    · exact hsok.subst_bd n hn
  · intro n hn ρ
    rw [hget_set n]
    split
    · next htn =>
      subst htn
      have hsub_t : (sub.map UInt32.ofBitVec).toArray.getD target.toNat 0 =
          UInt32.ofBitVec tw := by
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, htw]
        rfl
      rw [← heq ρ, ← hsub_t]
      exact hsok.subst_ok target.toNat ht_lt ρ
    · exact hsok.subst_ok n hn ρ

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
