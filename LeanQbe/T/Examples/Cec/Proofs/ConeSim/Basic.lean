/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.CutSim
public import LeanQbe.T.Examples.Cec.Spec.ConeSim
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
public import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
public import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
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

public theorem simCutMapInv_init_zero {newLen newCap : Nat} {n2l l2n : List (BitVec 32)}
    (h1 : 1 ≤ newLen) (hle : newLen ≤ newCap) (hcap_lt : newCap < 2 ^ 32)
    (hclr : LocalClearInv newCap n2l) (hl2n : l2n.length = newCap) :
    SimCutMapInv newLen newCap 0 1 (n2l.set 0 0#32) (l2n.set 0 0#32) :=
  coneCutMap_init_zero h1 hle hcap_lt hclr hl2n

public theorem simCutMapInv_insert {newLen newCap k nv : Nat} {n2l l2n : List (BitVec 32)}
    (hcm : SimCutMapInv newLen newCap k nv n2l l2n)
    (hnv_lt : nv < newLen) (hcap_lt : newCap < 2 ^ 32)
    {nd : BitVec 32} (hnd_pos : 0 < nd.toNat) (hnd_lt : nd.toNat < newLen)
    (hn2l : n2l[nd.toNat]? = some cecNone32) :
    SimCutMapInv newLen newCap (k + 1) (nv + 1)
      (n2l.set nd.toNat (BitVec.ofNat 32 nv)) (l2n.set nv nd) :=
  coneCutMap_insert hcm hnv_lt hcap_lt hnd_pos hnd_lt hn2l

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
      (bytesMem (p + BitVec.ofNat 64 (8 * k)) (dimBs.drop (8 * k)) ⋆ R)) m :=
    FC.pred_cast (Std.ExtHashMap.sep_assoc _ _ _) hm
  obtain ⟨vals, hlen, hm2⟩ := bytesMem_to_array64_frame k htake (by omega) hm1
  exact ⟨vals, dimBs.drop (8 * k), hlen, hdrop,
    FC.pred_cast (Std.ExtHashMap.sep_assoc _ _ _).symm hm2⟩

public theorem dimBs_join_sim {p : BitVec 64} {vals : List (BitVec 64)}
    {tail : List UInt8} {k dimCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hv : vals.length = k) (ht : tail.length = dimCap - 8 * k) (hk : 8 * k ≤ dimCap)
    (hm : (array64 p vals ⋆ bytesMem (p + BitVec.ofNat 64 (8 * k)) tail ⋆ R) m) :
    ∃ dimBs' : List UInt8, dimBs'.length = dimCap ∧ (bytesMem p dimBs' ⋆ R) m := by
  have hm1 : (array64 p vals ⋆
      (bytesMem (p + BitVec.ofNat 64 (8 * k)) tail ⋆ R)) m :=
    FC.pred_cast (Std.ExtHashMap.sep_assoc _ _ _) hm
  obtain ⟨bs, hbs_len, hm2⟩ := array64_to_bytesMem_frame hm1
  have hm3 : ((bytesMem p bs ⋆ bytesMem (p + BitVec.ofNat 64 bs.length) tail) ⋆ R) m := by
    rw [hbs_len, hv]
    exact FC.pred_cast (Std.ExtHashMap.sep_assoc _ _ _).symm hm2
  rw [bytesMem_join rfl] at hm3
  exact ⟨bs ++ tail, by simp [hbs_len, hv, ht]; omega, hm3⟩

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
  have hsub := substInv_set_target_same hinv hnpi hcur
    (by simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hrw)
  rw [hs]
  exact hsub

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
  refine substOk_set_target_eval haig.2.2.1 hlen hcur_le hsok ht_lt
    (by simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hrw_bd) fun ρ => ?_
  have hsub_t : (sub.map UInt32.ofBitVec).toArray.getD target.toNat 0 = UInt32.ofBitVec tw := by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, htw]
    rfl
  rw [← heq ρ, ← hsub_t]
  exact hsok.subst_ok target.toNat ht_lt ρ

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
