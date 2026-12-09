/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_assign_cone_vars
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_map_local
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# WP Soundness Proof for `cec_assign_cone_vars` (`Cec.Proofs.ConeSat.cec_assign_cone_vars`)

Proves `cec_assign_cone_vars_wp` (`Γ`-parametric `Func.wp` soundness for `cec_assign_cone_vars`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure Helpers for `ConePartialMap`, `ConeGatesValid` & Gate Word Decoding -/

private theorem acv_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem acv_ctx_at (p : BitVec 64) (s : CecCtxState) :
    cecCtxMem p s = Eq ((toCecCtx s).toBytes.At p) := cecCtxMem_eq_At p s

private theorem localClearInv_to_conePartialMap {newLen newCap : Nat}
    {n2l l2n : List (BitVec 32)} (hclr : LocalClearInv newCap n2l)
    (hl2n : l2n.length = newCap) (hle : newLen ≤ newCap) :
    ConePartialMap newLen newCap 0 n2l l2n := by
  refine ⟨hclr.1, hl2n, Nat.zero_le _, hle, ?_, ?_, ?_⟩
  · intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  · intro _ _ hk1; exact absurd hk1 (Nat.not_lt_zero _)
  · intro nd hnd _; exact hclr.2 nd hnd

private theorem conePartialMap_lookup_lt' {newLen newCap nv : Nat}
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

private theorem conePartialMap_step_preserves_mapped {newLen newCap nv nv' : Nat}
    {n2l n2l' l2n' : List (BitVec 32)}
    (hpm' : ConePartialMap newLen newCap nv' n2l' l2n')
    (hcap_lt : newCap < 0xFFFFFFFF) {litNd : Nat}
    (hmapped : ∃ v, n2l'[litNd]? = some v ∧ v.toNat < nv')
    (hother : ∀ nd, nd < newCap → nd ≠ litNd → n2l'[nd]? = n2l[nd]?)
    {x : Nat} (hx : x < newCap) (hex : ∃ v, n2l[x]? = some v ∧ v.toNat < nv)
    (hnv_le : nv ≤ newCap) :
    ∃ v', n2l'[x]? = some v' ∧ v'.toNat < nv' := by
  by_cases hxeq : x = litNd
  · subst hxeq; exact hmapped
  · obtain ⟨v, hvx, hv_lt⟩ := hex
    have hvx' : n2l'[x]? = some v := (hother x hx hxeq).trans hvx
    have hv_ne : v ≠ cecNone32 := by
      intro heq
      have : v.toNat = cecNone32.toNat := by rw [heq]
      change v.toNat = 4294967295 at this
      omega
    obtain ⟨k', hk', _, hv_eq⟩ := conePartialMap_lookup_lt' hpm' (by omega) hx hvx' hv_ne
    refine ⟨v, hvx', ?_⟩
    have hnv'_le : nv' ≤ newCap := Nat.le_trans hpm'.2.2.1 hpm'.2.2.2.1
    rw [hv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk'

private theorem encodeGate64_lo_ushr1 (l0 l1 : UInt32) :
    (encodeGate64 l0 l1 &&& 4294967295).toNat % 2 ^ 32 / 2 ^ 1 = l0.toNat / 2 := by
  rw [encodeGate64_lo_toNat]

private theorem encodeGate64_hi_ushr1 (l0 l1 : UInt32) :
    (encodeGate64 l0 l1).toNat / 2 ^ OfNat.ofNat 32 % 2 ^ 32 / 2 ^ 1 = l1.toNat / 2 := by
  rw [encodeGate64_hi_toNat]

private theorem bv32_two_toNat : BitVec.toNat (2 : BitVec 32) = 2 := rfl

private theorem ushr1_u32 (l : UInt32) :
    (l.toBitVec >>> 1).toNat = l.toNat / 2 := by
  rw [bv32_ushr1_div2]; rfl

private theorem shl1_ushr1_eq {nd : BitVec 32} (hnd : nd.toNat < 0x80000000) :
    ((nd <<< 1) >>> 1).toNat = nd.toNat := by
  have h1 : (nd <<< (1 : Nat)).toNat = 2 * nd.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((nd <<< 1) >>> (1 : Nat)).toNat = (nd <<< 1).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  change ((nd <<< (1 : Nat)) >>> (1 : Nat)).toNat = nd.toNat
  rw [h2, h1]; omega

private theorem bv32_add1_lt_acv {x n : BitVec 32} (h : x.toNat < n.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem acv_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
private theorem acv_lt_prev {j i : Nat} (h1 : j < i + 1) (h2 : j ≠ i) : j < i := by omega
private theorem acv_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem acv_cap_lt_u32max {c : Nat} (h : c ≤ cecMaxNodesNat + 4 * cecMaxOutNat) :
    c < 0xFFFFFFFF := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 0xFFFFFFFF := by decide
  omega
private theorem acv_cap_lt_half {nd len cap : Nat} (h1 : nd < len) (h2 : len ≤ cap)
    (h3 : cap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : nd < 0x80000000 := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
  omega
private theorem acv_pos_of_lt {v nv : Nat} (h : v < nv) : 0 < nv := by omega
private theorem acv_lt_of_lt_le_eq {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : d = c) :
    a < d := by omega
private theorem acv_lt_of_lt_le_le {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c ≤ d) :
    a < d := by omega
private theorem acv_ge_add1 {a b : Nat} (h : a < b) : a + 1 ≤ b := by omega
private theorem acv_hi_lt2_false {l0 l1 : UInt32} (hge : 2 ≤ l1.toNat)
    (hc : (encodeGate64 l0 l1 >>> (32 : Nat)).toNat % 2 ^ 32 < BitVec.toNat (2 : BitVec 32)) :
    False := by
  simp only [encodeGate64_hi_toNat, bv32_two_toNat,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hc
  bv_omega
private theorem acv_not_ge2 {x : BitVec 32} (h : ¬ BitVec.toNat (2 : BitVec 32) ≤ x.toNat) :
    ¬ x.toNat ≥ 2 := by rw [bv32_two_toNat] at h; exact h
private theorem acv_ge2_of_le {x : BitVec 32} (h : BitVec.toNat (2 : BitVec 32) ≤ x.toNat) :
    x.toNat ≥ 2 := by rw [bv32_two_toNat] at h; exact h

private theorem acv_loop1_gates_step {newW : List (BitVec 64)} {cone : List (BitVec 32)}
    {i : Nat} {nd : BitVec 32} {gate : UInt32 × UInt32}
    (hgates1 : ConeGatesValid newW cone i)
    (hci : cone[i]? = some nd) (hwg : newW[nd.toNat]? = some (encodeGate64 gate.1 gate.2))
    (hl0_ge : 2 ≤ gate.1.toNat) (hl1_ge : 2 ≤ gate.2.toNat)
    (hl0_lt : gate.1.toNat / 2 < nd.toNat) (hl1_lt : gate.2.toNat / 2 < nd.toNat) :
    ConeGatesValid newW cone (i + 1) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; exact ⟨nd, gate.1, gate.2, hci, hwg, hl0_ge, hl1_ge, hl0_lt, hl1_lt⟩
  · exact hgates1 j (acv_lt_prev hj hji)

private theorem acv_loop1_map_step {nPi newLen newCap nv nv' i nCone : Nat}
    {cone n2l1 n2l' l2n' : List (BitVec 32)} {nd : BitVec 32}
    (hnew_len_le : newLen ≤ newCap) (hcap_lt : newCap < 0xFFFFFFFF)
    (hnv1_le : nv ≤ newCap) (hi_lt : i < nCone)
    (hpm' : ConePartialMap newLen newCap nv' n2l' l2n')
    (hbuf : ∀ j < nCone, ∃ nd, cone[j]? = some nd ∧ nPi < nd.toNat ∧ nd.toNat < newLen)
    (hci : cone[i]? = some nd)
    (hmapped : ∃ v, n2l'[nd.toNat]? = some v ∧ v.toNat < nv')
    (hn2l' : ∀ x, x < newCap → x ≠ nd.toNat → n2l'[x]? = n2l1[x]?)
    (hmap1 : ∀ j < i, ∃ nd, cone[j]? = some nd ∧
      ∃ v, n2l1[nd.toNat]? = some v ∧ v.toNat < nv) :
    ∀ j < i + 1, ∃ nd, cone[j]? = some nd ∧
      ∃ v, n2l'[nd.toNat]? = some v ∧ v.toNat < nv' := by
  intro j hj
  by_cases hji : j = i
  · subst hji; exact ⟨nd, hci, hmapped⟩
  · have hj_lt : j < i := acv_lt_prev hj hji
    obtain ⟨ndj, hcj, hexj⟩ := hmap1 j hj_lt
    obtain ⟨ndj', hcj_pi, _, hndj_len⟩ := hbuf j (Nat.lt_trans hj_lt hi_lt)
    have hndj_eq : ndj.toNat < newCap := by
      rw [hcj] at hcj_pi; injection hcj_pi with heq
      rw [heq]; exact Nat.lt_of_lt_of_le hndj_len hnew_len_le
    exact ⟨ndj, hcj, conePartialMap_step_preserves_mapped hpm' hcap_lt hmapped hn2l'
      hndj_eq hexj hnv1_le⟩

private theorem acv_loop2_map_step {nPi newLen newCap nv2 nv4 nCone : Nat}
    {cone n2l2 n2l4 : List (BitVec 32)}
    (hnew_len_le : newLen ≤ newCap)
    (hbuf : ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧ nPi < nd.toNat ∧ nd.toNat < newLen)
    (hmap2 : ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧
      ∃ v, n2l2[nd.toNat]? = some v ∧ v.toNat < nv2)
    (stepFn : ∀ {x : Nat}, x < newCap →
      (∃ v, n2l2[x]? = some v ∧ v.toNat < nv2) →
      ∃ v', n2l4[x]? = some v' ∧ v'.toNat < nv4) :
    ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧
      ∃ v, n2l4[nd.toNat]? = some v ∧ v.toNat < nv4 := by
  intro k hk
  obtain ⟨ndk, hck, hexk⟩ := hmap2 k hk
  obtain ⟨ndk', hck', _, hndk_len⟩ := hbuf k hk
  have hndk_eq : ndk = ndk' := Option.some.inj (by rw [← hck, hck'])
  exact ⟨ndk, hck, stepFn (hndk_eq ▸ Nat.lt_of_lt_of_le hndk_len hnew_len_le) hexk⟩

private theorem acv_loop2_in_step {nPi newLen newCap nv2 nv3 nv4 j nCone : Nat}
    {newW : List (BitVec 64)} {cone n2l2 n2l3 n2l4 l2n4 : List (BitVec 32)}
    {nd : BitVec 32} {l0 l1 : UInt32}
    (hnew_len_le : newLen ≤ newCap) (hcap_lt : newCap < 0xFFFFFFFF)
    (hnv3_le : nv3 ≤ newCap) (hj_lt : j < nCone)
    (hpm4 : ConePartialMap newLen newCap nv4 n2l4 l2n4)
    (hbuf : ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧ nPi < nd.toNat ∧ nd.toNat < newLen)
    (hgates1 : ConeGatesValid newW cone nCone)
    (hcj : cone[j]? = some nd) (hwg : newW[nd.toNat]? = some (encodeGate64 l0 l1))
    (hnd_len : nd.toNat < newLen) (hl0_lt : l0.toNat / 2 < nd.toNat)
    (hm3' : ∃ v0, n2l3[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv3)
    (hm4' : ∃ v1, n2l4[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv4)
    (hn2l4 : ∀ x, x < newCap → x ≠ l1.toNat / 2 → n2l4[x]? = n2l3[x]?)
    (hin2 : ∀ k < j, ∃ nd l0 l1,
      cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      (∃ v0, n2l2[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv2) ∧
      (∃ v1, n2l2[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv2))
    (step34 : ∀ {x : Nat}, x < newCap →
      (∃ v, n2l2[x]? = some v ∧ v.toNat < nv2) →
      ∃ v', n2l4[x]? = some v' ∧ v'.toNat < nv4) :
    ∀ k < j + 1, ∃ nd l0 l1,
      cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      (∃ v0, n2l4[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv4) ∧
      (∃ v1, n2l4[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv4) := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    refine ⟨nd, l0, l1, hcj, hwg, ?_, hm4'⟩
    exact conePartialMap_step_preserves_mapped hpm4 hcap_lt hm4' hn2l4
      (acv_lt_of_lt_le_le hl0_lt hnd_len hnew_len_le) hm3' hnv3_le
  · have hk_lt : k < j := acv_lt_prev hk hkj
    have hk_nc : k < nCone := Nat.lt_trans hk_lt hj_lt
    obtain ⟨ndk, l0k, l1k, hck, hwgk, hex0, hex1⟩ := hin2 k hk_lt
    obtain ⟨ndk_b, hck_b, _, hndk_len⟩ := hbuf k hk_nc
    obtain ⟨ndk_g, g0, g1, hck', hwgk', _, _, hg0, hg1⟩ := hgates1 k hk_nc
    rw [hck] at hck'; injection hck' with hnd_eq
    rw [← hnd_eq, hwgk] at hwgk'; injection hwgk' with hw_eq
    have hg01 : g0 = l0k ∧ g1 = l1k := by
      have hd := congrArg decodeGate64 hw_eq
      rw [decodeGate64_encodeGate64, decodeGate64_encodeGate64] at hd
      exact ⟨(Prod.ext_iff.mp hd).1.symm, (Prod.ext_iff.mp hd).2.symm⟩
    have hndk_eq : ndk = ndk_b := Option.some.inj (by rw [← hck, hck_b])
    rw [← hndk_eq] at hndk_len
    rw [← hnd_eq] at hg0 hg1
    rw [hg01.1] at hg0; rw [hg01.2] at hg1
    exact ⟨ndk, l0k, l1k, hck, hwgk,
      step34 (acv_lt_of_lt_le_le hg0 hndk_len hnew_len_le) hex0,
      step34 (acv_lt_of_lt_le_le hg1 hndk_len hnew_len_le) hex1⟩

private theorem acv_final_gates_preserve {nPi newLen newCap nv2 nvF nCone : Nat}
    {newW : List (BitVec 64)} {cone n2l2 n2lF : List (BitVec 32)}
    (hnew_len_le : newLen ≤ newCap)
    (hbuf : ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧ nPi < nd.toNat ∧ nd.toNat < newLen)
    (hgates1 : ConeGatesValid newW cone nCone)
    (hmap2 : ∀ k < nCone, ∃ nd, cone[k]? = some nd ∧
      ∃ v, n2l2[nd.toNat]? = some v ∧ v.toNat < nv2)
    (hin2 : ∀ k < nCone, ∃ nd l0 l1,
      cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      (∃ v0, n2l2[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv2) ∧
      (∃ v1, n2l2[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv2))
    (stepFn : ∀ {x : Nat}, x < newCap →
      (∃ v, n2l2[x]? = some v ∧ v.toNat < nv2) →
      ∃ v', n2lF[x]? = some v' ∧ v'.toNat < nvF) :
    ∀ k < nCone, ∃ nd l0 l1,
      cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
      (∃ v, n2lF[nd.toNat]? = some v ∧ v.toNat < nvF) ∧
      (∃ v0, n2lF[l0.toNat / 2]? = some v0 ∧ v0.toNat < nvF) ∧
      (∃ v1, n2lF[l1.toNat / 2]? = some v1 ∧ v1.toNat < nvF) := by
  intro k hk
  obtain ⟨ndk, l0k, l1k, hck, hwgk, hex0, hex1⟩ := hin2 k hk
  obtain ⟨ndk', hck', hexn⟩ := hmap2 k hk
  rw [hck] at hck'; injection hck' with hnd_eq
  obtain ⟨ndk_b, hck'', _, hndk_len⟩ := hbuf k hk
  have hnd_eq2 : ndk = ndk_b := Option.some.inj (by rw [← hck, hck''])
  obtain ⟨ndk_g, g0, g1, hck_g, hwgk_g, _, _, hg0, hg1⟩ := hgates1 k hk
  rw [hck] at hck_g; injection hck_g with hnd_g
  rw [← hnd_g, hwgk] at hwgk_g; injection hwgk_g with hw_g
  have hg01 : g0 = l0k ∧ g1 = l1k := by
    have hd := congrArg decodeGate64 hw_g
    rw [decodeGate64_encodeGate64, decodeGate64_encodeGate64] at hd
    exact ⟨(Prod.ext_iff.mp hd).1.symm, (Prod.ext_iff.mp hd).2.symm⟩
  rw [← hnd_eq2] at hndk_len
  rw [← hnd_g] at hg0 hg1
  rw [hg01.1] at hg0; rw [hg01.2] at hg1
  exact ⟨ndk, l0k, l1k, hck, hwgk,
    stepFn (Nat.lt_of_lt_of_le hndk_len hnew_len_le) (hnd_eq ▸ hexn),
    stepFn (acv_lt_of_lt_le_le hg0 hndk_len hnew_len_le) hex0,
    stepFn (acv_lt_of_lt_le_le hg1 hndk_len hnew_len_le) hex1⟩

/-! ## `cec_assign_cone_vars_wp` -/

/-- WP soundness proof for `cec_assign_cone_vars` against `cecAssignConeVarsSpec`. -/
public theorem cec_assign_cone_vars_wp (Γ : Env)
    (hMap : Γ.Has "cec_map_local" cecMapLocalSpec)
    (_hClear : Γ.Has "cec_clear_local" cecClearLocalSpec) :
    ∀ xs m Q X, cecAssignConeVarsSpec xs m Q X →
      Func.wp Γ cec_assign_cone_vars_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, ng, R,
      hnew_aig, hclr, hl2n_len, hbuf, hlhs_ge, hlhs_lt, hrhs_lt, hm, hpost⟩
  have hnew_cap_bd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := hnew_aig.2.2.2.2.1
  have hnew_len_le : s.new_len.toNat ≤ s.new_cap.toNat := hnew_aig.2.2.2.1
  have hnewW_len : newW.length = s.new_cap.toNat := hnew_aig.2.2.2.2.2.1
  have hcap_lt : s.new_cap.toNat < 0xFFFFFFFF := acv_cap_lt_u32max hnew_cap_bd
  have hncone_le : nCone.toNat ≤ s.new_len.toNat := hbuf.1
  have hcone_len : nCone.toNat ≤ cone.length := hbuf.2.1
  have hpm0 : ConePartialMap s.new_len.toNat s.new_cap.toNat 0 n2l l2n :=
    localClearInv_to_conePartialMap hclr hl2n_len hnew_len_le
  rw [coneMapMem, acv_ctx_at] at hm
  unfold Func.wp cec_assign_cone_vars_body
  sym =>
    fsteps_nogrp
    tactic =>
      fwhile (proj := fun st : Tup Val [i32, i32, i32] => st)
        (μ := fun st => nCone.toNat - st.2.2.1.toNat)
        (inv := fun st => st.2.2.1.toNat ≤ nCone.toNat)
        (mem := fun st ml => ∃ n2l' l2n' : List (BitVec 32),
          ConePartialMap s.new_len.toNat s.new_cap.toNat st.1.toNat n2l' l2n' ∧
          ConeGatesValid newW cone st.2.2.1.toNat ∧
          (∀ j < st.2.2.1.toNat, ∃ nd, cone[j]? = some nd ∧
            ∃ v, n2l'[nd.toNat]? = some v ∧ v.toNat < st.1.toNat) ∧
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
            array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
            array (t := i32) s.cone_buf cone ⋆ R) ml)
        (R := emp)
      · sym =>
          fsteps_nogrp
          · tactic => exact Nat.zero_le _
          · tactic =>
              rw [Std.ExtHashMap.sep_emp]
              refine ⟨n2l, l2n, hpm0,
                fun _ hj => absurd hj (Nat.not_lt_zero _),
                fun _ hj => absurd hj (Nat.not_lt_zero _),
                acv_sep_of_eq hm (by ac_rfl)⟩
      · rename_i J1 st ml hi_le hml _ih1
        rcases st with ⟨nv, loc, i, ⟨⟩⟩
        rw [Std.ExtHashMap.sep_emp] at hml
        rcases hml with ⟨n2l1, l2n1, hpm1, hgates1, hmap1, hml⟩
        dsimp only at hi_le hpm1 hgates1 hmap1
        sym =>
          fstep; fstep
          · tactic =>
              have hi_lt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
              obtain ⟨nd, hci, hpi_nd, hnd_len⟩ := hbuf.2.2.1 i.toNat hi_lt
              have hi_cone : i.toNat < cone.length := Nat.lt_of_lt_of_le hi_lt hcone_len
              have hci_get : cone[i.toNat]'hi_cone = nd :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hci])
              have hnd_w' : nd.toNat < newW.length :=
                acv_lt_of_lt_le_eq hnd_len hnew_len_le hnewW_len
              have hnd_w : (cone[i.toNat]'hi_cone).toNat < newW.length := by
                rw [hci_get]; exact hnd_w'
              obtain ⟨gate, _, hwg, hl0_ge, hl1_ge, _, hl0_lt, hl1_lt⟩ :=
                hnew_aig.2.2.2.2.2.2 nd.toNat
                  (by rw [← hnew_aig.2.1]; exact acv_ge_add1 hpi_nd) hnd_len
              have hwg_nd : newW[nd.toNat]'hnd_w' = encodeGate64 gate.1 gate.2 :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_w', hwg])
              have hwg_get : newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w =
                  encodeGate64 gate.1 gate.2 := by
                simpa only [hci_get] using hwg_nd
              have hl0_eq : BitVec.setWidth 32
                  (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w &&& 4294967295) =
                  gate.1.toBitVec := by
                rw [hwg_get]; exact encodeGate64_lo_u32 gate.1 gate.2
              have hl1_eq : BitVec.setWidth 32
                  (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w >>> 32) =
                  gate.2.toBitVec := by
                rw [hwg_get]; exact encodeGate64_hi_u32 gate.1 gate.2
              sym =>
                fsteps
                · tactic =>
                    exfalso
                    simp only [hwg_get, encodeGate64_lo_toNat, bv32_two_toNat] at hc
                    exact Nat.not_lt.mpr hl0_ge hc
                · tactic =>
                    exfalso
                    rw [hwg_get] at hc
                    exact acv_hi_lt2_false hl1_ge hc
                · tactic =>
                    exfalso
                    rw [hl0_eq, hci_get] at hc
                    have h1 : (gate.1.toBitVec >>> (1 : Nat)).toNat = gate.1.toNat / 2 := by
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; rfl
                    rw [h1] at hc; exact Nat.not_le.mpr hl0_lt hc
                · tactic =>
                    exfalso
                    rw [hl1_eq, hci_get] at hc
                    have h1 : (gate.2.toBitVec >>> (1 : Nat)).toNat = gate.2.toNat / 2 := by
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; rfl
                    rw [h1] at hc; exact Nat.not_le.mpr hl1_lt hc
                · tactic =>
                    refine LeanQbe.T.wp_call_of_spec _ _ (hMap _ _ _ _ ?_)
                    dsimp only [vals, Arg.val]
                    have hnd_lt_half : nd.toNat < 0x80000000 :=
                      acv_cap_lt_half hnd_len hnew_len_le hnew_cap_bd
                    refine ⟨s, n2l1, l2n1,
                      (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                      ?_, hpm1, ?_, fun loc' nv' n2l' l2n' m' hpm' hmapped hl2n' hn2l' hm' => ?_⟩
                    · rw [hci_get, shl1_ushr1_eq hnd_lt_half]; exact hnd_len
                    · rw [acv_ctx_at]; exact acv_sep_of_eq hml (by ac_rfl)
                    · rw [acv_ctx_at] at hm'
                      have hi1 : (i + 1).toNat = i.toNat + 1 := bv32_add1_lt_acv hi_lt
                      sym =>
                        fsteps
                        · tactic => rw [hi1]; exact acv_sub_succ_lt hi_lt
                        · tactic => rw [hi1]; exact Nat.succ_le_of_lt hi_lt
                        · tactic =>
                            have hnd_shr : ((cone[i.toNat]'hi_cone <<< 1) >>> 1).toNat =
                                nd.toNat := by
                              rw [hci_get, shl1_ushr1_eq hnd_lt_half]
                            rw [hnd_shr] at hmapped hn2l'
                            have hnv1_le : nv.toNat ≤ s.new_cap.toNat :=
                              Nat.le_trans hpm1.2.2.1 hpm1.2.2.2.1
                            rw [Std.ExtHashMap.sep_emp]
                            exact ⟨n2l', l2n', hpm',
                              hi1 ▸ acv_loop1_gates_step hgates1 hci hwg hl0_ge hl1_ge
                                hl0_lt hl1_lt,
                              hi1 ▸ acv_loop1_map_step hnew_len_le hcap_lt hnv1_le hi_lt hpm'
                                hbuf.2.2.1 hci (let ⟨v, hv, hlt, _⟩ := hmapped; ⟨v, hv, hlt⟩)
                                hn2l' hmap1,
                              acv_sep_of_eq hm' (by ac_rfl)⟩
          · tactic =>
              have hi_eq : i.toNat = nCone.toNat :=
                acv_eq_of_le_not_lt hi_le ‹¬ i.toNat < nCone.toNat›
              rw [hi_eq] at hgates1 hmap1
              sym =>
                fsteps_nogrp
                tactic =>
                  fwhile (proj := fun st : Tup Val [i32, i32, i32] => st)
                    (μ := fun st => nCone.toNat - st.2.2.1.toNat)
                    (inv := fun st => st.2.2.1.toNat ≤ nCone.toNat)
                    (mem := fun st ml2 => ∃ n2l2 l2n2 : List (BitVec 32),
                      ConePartialMap s.new_len.toNat s.new_cap.toNat st.1.toNat n2l2 l2n2 ∧
                      (∀ k < nCone.toNat, ∃ nd, cone[k]? = some nd ∧
                        ∃ v, n2l2[nd.toNat]? = some v ∧ v.toNat < st.1.toNat) ∧
                      (∀ k < st.2.2.1.toNat, ∃ nd l0 l1,
                        cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
                        (∃ v0, n2l2[l0.toNat / 2]? = some v0 ∧ v0.toNat < st.1.toNat) ∧
                        (∃ v1, n2l2[l1.toNat / 2]? = some v1 ∧ v1.toNat < st.1.toNat)) ∧
                      (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
                        array (t := i32) s.node_to_local n2l2 ⋆
                        array (t := i32) s.local_to_node l2n2 ⋆
                        array (t := i32) s.cone_buf cone ⋆ R) ml2)
                    (R := emp)
                  · sym =>
                      fsteps_nogrp
                      · tactic => exact Nat.zero_le _
                      · tactic =>
                          rw [Std.ExtHashMap.sep_emp]
                          exact ⟨n2l1, l2n1, hpm1, hmap1,
                            fun _ hk => absurd hk (Nat.not_lt_zero _), hml⟩
                  · rename_i J2 st2 ml2 hj_le hml2 _ih2
                    rcases st2 with ⟨nv2, loc2, j, ⟨⟩⟩
                    rw [Std.ExtHashMap.sep_emp] at hml2
                    rcases hml2 with ⟨n2l2, l2n2, hpm2, hmap2, hin2, hml2⟩
                    dsimp only at hj_le hpm2 hmap2 hin2
                    sym =>
                      fsteps
                      · tactic =>
                          have hj_lt : j.toNat < nCone.toNat := ‹j.toNat < nCone.toNat›
                          obtain ⟨nd, l0, l1, hcj, hwg, hl0_ge, hl1_ge, hl0_lt, hl1_lt⟩ :=
                            hgates1 j.toNat hj_lt
                          obtain ⟨nd', hcj', _, hnd_len⟩ := hbuf.2.2.1 j.toNat hj_lt
                          have hnd_eq : nd = nd' := Option.some.inj (by rw [← hcj, hcj'])
                          subst hnd_eq
                          have hj_cone : j.toNat < cone.length := Nat.lt_of_lt_of_le hj_lt hcone_len
                          have hcj_get : cone[j.toNat]'hj_cone = nd :=
                            Option.some.inj (by rw [← List.getElem?_eq_getElem hj_cone, hcj])
                          have hnd_w' : nd.toNat < newW.length :=
                            acv_lt_of_lt_le_eq hnd_len hnew_len_le hnewW_len
                          have hnd_w : (cone[j.toNat]'hj_cone).toNat < newW.length := by
                            rw [hcj_get]; exact hnd_w'
                          have hwg_nd : newW[nd.toNat]'hnd_w' = encodeGate64 l0 l1 :=
                            Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_w', hwg])
                          have hwg_get : newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w =
                              encodeGate64 l0 l1 := by
                            simpa only [hcj_get] using hwg_nd
                          have hl0_eq : BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w &&& 4294967295) =
                              l0.toBitVec := by
                            rw [hwg_get]; exact encodeGate64_lo_u32 l0 l1
                          have hl1_eq : BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w >>> 32) =
                              l1.toBitVec := by
                            rw [hwg_get]; exact encodeGate64_hi_u32 l0 l1
                          have hl0_len : (BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w &&& 4294967295) >>>
                              1).toNat < s.new_len.toNat := by
                            rw [hl0_eq, ushr1_u32]; exact Nat.lt_trans hl0_lt hnd_len
                          have hl1_len : (BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w >>> 32) >>>
                              1).toNat < s.new_len.toNat := by
                            rw [hl1_eq, ushr1_u32]; exact Nat.lt_trans hl1_lt hnd_len
                          sym =>
                            fsteps
                            tactic =>
                              refine LeanQbe.T.wp_call_of_spec _ _ (hMap _ _ _ _ ?_)
                              dsimp only [vals, Arg.val]
                              refine ⟨s, n2l2, l2n2,
                                (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                hl0_len, hpm2,
                                (by rw [acv_ctx_at]; exact acv_sep_of_eq hml2 (by ac_rfl)),
                                fun loc3 nv3 n2l3 l2n3 m3 hpm3 hmapped3 hl2n3 hn2l3 hm3 => ?_⟩
                              rw [acv_ctx_at] at hm3
                              sym =>
                                fsteps
                                tactic =>
                                  refine LeanQbe.T.wp_call_of_spec _ _ (hMap _ _ _ _ ?_)
                                  dsimp only [vals, Arg.val]
                                  refine ⟨s, n2l3, l2n3,
                                    (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                    hl1_len, hpm3,
                                    (by rw [acv_ctx_at]; exact acv_sep_of_eq hm3 (by ac_rfl)),
                                    fun loc4 nv4 n2l4 l2n4 m4 hpm4 hmapped4 hl2n4 hn2l4 hm4 => ?_⟩
                                  rw [acv_ctx_at] at hm4
                                  have hj1 : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt_acv hj_lt
                                  sym =>
                                    fsteps
                                    · tactic => rw [hj1]; exact acv_sub_succ_lt hj_lt
                                    · tactic => rw [hj1]; exact Nat.succ_le_of_lt hj_lt
                                    · tactic =>
                                        have hnv2_le : nv2.toNat ≤ s.new_cap.toNat :=
                                          Nat.le_trans hpm2.2.2.1 hpm2.2.2.2.1
                                        have hnv3_le : nv3.toNat ≤ s.new_cap.toNat :=
                                          Nat.le_trans hpm3.2.2.1 hpm3.2.2.2.1
                                        have hl0_idx : (BitVec.setWidth 32
                                            (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w &&&
                                              4294967295) >>> 1).toNat = l0.toNat / 2 := by
                                          rw [hl0_eq, ushr1_u32]
                                        have hl1_idx : (BitVec.setWidth 32
                                            (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w >>> 32) >>>
                                            1).toNat = l1.toNat / 2 := by
                                          rw [hl1_eq, ushr1_u32]
                                        rw [hl0_idx] at hmapped3 hn2l3
                                        rw [hl1_idx] at hmapped4 hn2l4
                                        have hm3' : ∃ v0, n2l3[l0.toNat / 2]? = some v0 ∧
                                            v0.toNat < nv3.toNat :=
                                          let ⟨v, hv, hlt, _⟩ := hmapped3; ⟨v, hv, hlt⟩
                                        have hm4' : ∃ v1, n2l4[l1.toNat / 2]? = some v1 ∧
                                            v1.toNat < nv4.toNat :=
                                          let ⟨v, hv, hlt, _⟩ := hmapped4; ⟨v, hv, hlt⟩
                                        have step34 : ∀ {x : Nat}, x < s.new_cap.toNat →
                                            (∃ v, n2l2[x]? = some v ∧ v.toNat < nv2.toNat) →
                                            ∃ v', n2l4[x]? = some v' ∧ v'.toNat < nv4.toNat := by
                                          intro x hx hex
                                          have h3 := conePartialMap_step_preserves_mapped hpm3
                                            hcap_lt hm3' hn2l3 hx hex hnv2_le
                                          exact conePartialMap_step_preserves_mapped hpm4
                                            hcap_lt hm4' hn2l4 hx h3 hnv3_le
                                        rw [Std.ExtHashMap.sep_emp]
                                        exact ⟨n2l4, l2n4, hpm4,
                                          acv_loop2_map_step hnew_len_le hbuf.2.2.1 hmap2 step34,
                                          hj1 ▸ acv_loop2_in_step hnew_len_le hcap_lt hnv3_le hj_lt
                                            hpm4 hbuf.2.2.1 hgates1 hcj hwg hnd_len hl0_lt hm3'
                                            hm4' hn2l4 hin2 step34,
                                          acv_sep_of_eq hm4 (by ac_rfl)⟩
                      · tactic =>
                          have hj_eq : j.toNat = nCone.toNat :=
                            acv_eq_of_le_not_lt hj_le ‹¬ j.toNat < nCone.toNat›
                          rw [hj_eq] at hin2
                          refine LeanQbe.T.wp_call_of_spec _ _ (hMap _ _ _ _ ?_)
                          dsimp only [vals, Arg.val]
                          refine ⟨s, n2l2, l2n2,
                            (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                            hlhs_lt, hpm2,
                            (by rw [acv_ctx_at]; exact acv_sep_of_eq hml2 (by ac_rfl)),
                            fun locL nvL n2lL l2nL mL hpmL hmappedL hl2nL hn2lL hmL => ?_⟩
                          have hnv2_le : nv2.toNat ≤ s.new_cap.toNat :=
                            Nat.le_trans hpm2.2.2.1 hpm2.2.2.2.1
                          have hlhs_idx : (lhs >>> 1).toNat = lhs.toNat / 2 := bv32_ushr1_div2 lhs
                          rw [hlhs_idx] at hmappedL hn2lL
                          have hmL' : ∃ v, n2lL[lhs.toNat / 2]? = some v ∧ v.toNat < nvL.toNat :=
                            let ⟨v, hv, hlt, _⟩ := hmappedL; ⟨v, hv, hlt⟩
                          sym =>
                            fsteps
                            · tactic =>
                                have hrhs_ge2 : rhs.toNat ≥ 2 := acv_ge2_of_le ‹_›
                                have hrhs_bd : (rhs >>> 1).toNat < s.new_len.toNat :=
                                  hrhs_lt hrhs_ge2
                                refine LeanQbe.T.wp_call_of_spec _ _ (hMap _ _ _ _ ?_)
                                dsimp only [vals, Arg.val]
                                refine ⟨s, n2lL, l2nL,
                                  (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                  hrhs_bd, hpmL, acv_sep_of_eq hmL (by ac_rfl),
                                  fun locR nvR n2lR l2nR mR hpmR hmappedR hl2nR hn2lR hmR => ?_⟩
                                sym =>
                                  fsteps
                                  tactic =>
                                    have hnvL_le : nvL.toNat ≤ s.new_cap.toNat :=
                                      Nat.le_trans hpmL.2.2.1 hpmL.2.2.2.1
                                    have hrhs_idx : (rhs >>> 1).toNat = rhs.toNat / 2 :=
                                      bv32_ushr1_div2 rhs
                                    rw [hrhs_idx] at hmappedR hn2lR
                                    have hmR' : ∃ v, n2lR[rhs.toNat / 2]? = some v ∧
                                        v.toNat < nvR.toNat :=
                                      let ⟨v, hv, hlt, _⟩ := hmappedR; ⟨v, hv, hlt⟩
                                    have stepLR : ∀ {x : Nat}, x < s.new_cap.toNat →
                                        (∃ v, n2l2[x]? = some v ∧ v.toNat < nv2.toNat) →
                                        ∃ v', n2lR[x]? = some v' ∧ v'.toNat < nvR.toNat := by
                                      intro x hx hex
                                      have hL := conePartialMap_step_preserves_mapped hpmL
                                        hcap_lt hmL' hn2lL hx hex hnv2_le
                                      exact conePartialMap_step_preserves_mapped hpmR
                                        hcap_lt hmR' hn2lR hx hL hnvL_le
                                    have hpos : 0 < nvR.toNat :=
                                      let ⟨_, _, hvlt⟩ := hmR'; acv_pos_of_lt hvlt
                                    refine hpost true nvR n2lR l2nR mR (by
                                      rw [coneMapMem]; exact acv_sep_of_eq hmR (by ac_rfl))
                                      (fun _ => ⟨hnew_cap_bd, hncone_le, hlhs_ge, hpmR, hgates1,
                                        acv_final_gates_preserve hnew_len_le hbuf.2.2.1 hgates1
                                          hmap2 hin2 stepLR,
                                        ?_, fun _ => hmR', hpos⟩) (fun h => absurd h (by decide))
                                    intro _
                                    have hlhs_div : lhs.toNat / 2 < s.new_len.toNat := by
                                      rw [← hlhs_idx]; exact hlhs_lt
                                    exact conePartialMap_step_preserves_mapped hpmR hcap_lt hmR'
                                      hn2lR (Nat.lt_of_lt_of_le hlhs_div hnew_len_le) hmL' hnvL_le
                            · tactic =>
                                have hrhs_lt2 : ¬ rhs.toNat ≥ 2 := acv_not_ge2 ‹_›
                                have hpos : 0 < nvL.toNat :=
                                  let ⟨_, _, hvlt⟩ := hmL'; acv_pos_of_lt hvlt
                                exact hpost true nvL n2lL l2nL mL
                                  (by rw [coneMapMem]; exact acv_sep_of_eq hmL (by ac_rfl))
                                  (fun _ => ⟨hnew_cap_bd, hncone_le, hlhs_ge, hpmL, hgates1,
                                    acv_final_gates_preserve hnew_len_le hbuf.2.2.1 hgates1 hmap2
                                      hin2 (fun hx hex => conePartialMap_step_preserves_mapped hpmL
                                        hcap_lt hmL' hn2lL hx hex hnv2_le),
                                    fun _ => hmL', fun h => absurd h hrhs_lt2, hpos⟩)
                                  (fun h => absurd h (by decide))

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
