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
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_assign_cone_vars` (`Cec.Proofs.ConeSat.cec_assign_cone_vars`)

Proves `cec_assign_cone_vars_wp` (`Γ`-parametric `Func.wp` soundness for `cec_assign_cone_vars`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure Helpers for `ConePartialMap`, `ConeGatesValid` & Gate Word Decoding -/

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

private theorem encodeGate64_lo (l0 l1 : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l0 l1 &&& 4294967295) = l0.toBitVec := by
  unfold encodeGate64
  have hff : ∀ i < 32, (4294967295#32).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, hff i hi]

private theorem encodeGate64_hi (l0 l1 : UInt32) :
    BitVec.setWidth 32 (encodeGate64 l0 l1 >>> 32) = l1.toBitVec := by
  unfold encodeGate64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : 32 + i < 64 := by omega
  simp [hi, hlt, show i < 64 by omega, show ¬(32 + i < 32) by omega]

private theorem encodeGate64_lo_toNat (l0 l1 : UInt32) :
    (encodeGate64 l0 l1 &&& 4294967295).toNat % 2 ^ 32 = l0.toNat := by
  have h := congrArg BitVec.toNat (encodeGate64_lo l0 l1)
  rwa [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (4294967295 : BitVec 64).toNat = 4294967295 from rfl] at h

private theorem encodeGate64_hi_toNat (l0 l1 : UInt32) :
    (encodeGate64 l0 l1).toNat / 2 ^ OfNat.ofNat 32 % 2 ^ 32 = l1.toNat := by
  have h := congrArg BitVec.toNat (encodeGate64_hi l0 l1)
  rwa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h

private theorem encodeGate64_lo_ushr1 (l0 l1 : UInt32) :
    (encodeGate64 l0 l1 &&& 4294967295).toNat % 2 ^ 32 / 2 ^ 1 = l0.toNat / 2 := by
  rw [encodeGate64_lo_toNat]

private theorem encodeGate64_hi_ushr1 (l0 l1 : UInt32) :
    (encodeGate64 l0 l1).toNat / 2 ^ OfNat.ofNat 32 % 2 ^ 32 / 2 ^ 1 = l1.toNat / 2 := by
  rw [encodeGate64_hi_toNat]

private theorem bv32_two_toNat : BitVec.toNat (2 : BitVec 32) = 2 := rfl

private theorem ushr1_u32 (l : UInt32) :
    (l.toBitVec >>> 1).toNat = l.toNat / 2 := by
  change (l.toBitVec >>> (1 : Nat)).toNat = l.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rfl

private theorem shl1_ushr1_eq {nd : BitVec 32} (hnd : nd.toNat < 0x80000000) :
    ((nd <<< 1) >>> 1).toNat = nd.toNat := by
  have h1 : (nd <<< (1 : Nat)).toNat = 2 * nd.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((nd <<< 1) >>> (1 : Nat)).toNat = (nd <<< 1).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  change ((nd <<< (1 : Nat)) >>> (1 : Nat)).toNat = nd.toNat
  rw [h2, h1]; omega

private theorem ushr1_eq_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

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
  have hcap_lt : s.new_cap.toNat < 0xFFFFFFFF := by
    have : cecMaxNodesNat + 4 * cecMaxOutNat < 0xFFFFFFFF := by decide
    omega
  have hncone_le : nCone.toNat ≤ s.new_len.toNat := hbuf.1
  have hcone_len : nCone.toNat ≤ cone.length := hbuf.2.1
  have hpm0 : ConePartialMap s.new_len.toNat s.new_cap.toNat 0 n2l l2n :=
    localClearInv_to_conePartialMap hclr hl2n_len hnew_len_le
  rw [coneMapMem, cecCtxMem_eq_At] at hm
  unfold Func.wp cec_assign_cone_vars_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32, i32, i32])
        (fun (nv, loc, i, ()) ml => ∃ n2l' l2n' : List (BitVec 32),
          i.toNat ≤ nCone.toNat ∧
          ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l' l2n' ∧
          ConeGatesValid newW cone i.toNat ∧
          (∀ j < i.toNat, ∃ nd, cone[j]? = some nd ∧
            ∃ v, n2l'[nd.toNat]? = some v ∧ v.toNat < nv.toNat) ∧
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
            array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
            array (t := i32) s.cone_buf cone ⋆ R) ml)
        (fun (_, _, i, ()) _ => nCone.toNat - i.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps
            tactic =>
              refine ⟨n2l, l2n, Nat.zero_le _, hpm0,
                fun _ hj => absurd hj (Nat.not_lt_zero _),
                fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
              framecalc)
        (fun J1 (nv, loc, i, ()) ml
            ⟨n2l1, l2n1, hi_le, hpm1, hgates1, hmap1, hml⟩ ih1 => by
          sym =>
            fsteps
            · tactic =>
                have hi_lt : i.toNat < nCone.toNat := by simpa using hc
                obtain ⟨nd, hci, hpi_nd, hnd_len⟩ := hbuf.2.2.1 i.toNat hi_lt
                have hi_cone : i.toNat < cone.length := by omega
                have hci_get : cone[i.toNat]'hi_cone = nd :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hci])
                have hnd_w' : nd.toNat < newW.length := by omega
                have hnd_w : (cone[i.toNat]'hi_cone).toNat < newW.length := by
                  rw [hci_get]; exact hnd_w'
                obtain ⟨gate, _, hwg, hl0_ge, hl1_ge, _, hl0_lt, hl1_lt⟩ :=
                  hnew_aig.2.2.2.2.2.2 nd.toNat (by rw [← hnew_aig.2.1]; omega) hnd_len
                have hwg_nd : newW[nd.toNat]'hnd_w' = encodeGate64 gate.1 gate.2 :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_w', hwg])
                have hwg_get : newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w =
                    encodeGate64 gate.1 gate.2 := by
                  simpa only [hci_get] using hwg_nd
                have hl0_eq : BitVec.setWidth 32
                    (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w &&& 4294967295) =
                    gate.1.toBitVec := by
                  rw [hwg_get]; exact encodeGate64_lo gate.1 gate.2
                have hl1_eq : BitVec.setWidth 32
                    (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w >>> 32) =
                    gate.2.toBitVec := by
                  rw [hwg_get]; exact encodeGate64_hi gate.1 gate.2
                sym =>
                  fsteps
                  · tactic =>
                      exfalso
                      simp only [hwg_get, encodeGate64_lo_toNat, bv32_two_toNat] at *
                      omega
                  · tactic =>
                      exfalso
                      simp only [hwg_get, encodeGate64_hi_toNat, bv32_two_toNat] at *
                      omega
                  · tactic =>
                      exfalso
                      simp only [hci_get, hwg_nd, encodeGate64_lo_ushr1] at *
                      omega
                  · tactic =>
                      exfalso
                      simp only [hci_get, hwg_nd, encodeGate64_hi_ushr1] at *
                      omega
                  · tactic =>
                      c0_call hMap
                      have hnd_lt_half : nd.toNat < 0x80000000 := by
                        have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
                        omega
                      refine ⟨s, n2l1, l2n1,
                        (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                        ?_, hpm1, ?_, fun loc' nv' n2l' l2n' m' hpm' hmapped hl2n' hn2l' hm' => ?_⟩
                      · dsimp only [Arg.val]
                        rw [hci_get, shl1_ushr1_eq hnd_lt_half]; exact hnd_len
                      · dsimp only [Arg.val]
                        rw [cecCtxMem_eq_At]; framecalc
                      · dsimp only [Arg.val] at hmapped hn2l' hm'
                        rw [cecCtxMem_eq_At] at hm'
                        sym =>
                          fsteps
                          · tactic => bv_omega
                          · tactic =>
                              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                              have hnd_shr : ((cone[i.toNat]'hi_cone <<< 1) >>> 1).toNat =
                                  nd.toNat := by
                                rw [hci_get, shl1_ushr1_eq hnd_lt_half]
                              rw [hnd_shr] at hmapped hn2l'
                              have hnv1_le : nv.toNat ≤ s.new_cap.toNat :=
                                Nat.le_trans hpm1.2.2.1 hpm1.2.2.2.1
                              refine ⟨n2l', l2n', by rw [hi1]; omega, hpm', ?_, ?_, ?_⟩
                              · intro j hj
                                rw [hi1] at hj
                                by_cases hji : j = i.toNat
                                · subst hji
                                  exact ⟨nd, gate.1, gate.2, hci, hwg, hl0_ge, hl1_ge,
                                    hl0_lt, hl1_lt⟩
                                · exact hgates1 j (by omega)
                              · intro j hj
                                rw [hi1] at hj
                                by_cases hji : j = i.toNat
                                · subst hji
                                  obtain ⟨v, hv, hvlt, _⟩ := hmapped
                                  exact ⟨nd, hci, v, hv, hvlt⟩
                                · obtain ⟨ndj, hcj, hexj⟩ := hmap1 j (by omega)
                                  obtain ⟨ndj', hcj_pi, _, hndj_len⟩ := hbuf.2.2.1 j (by omega)
                                  have hndj_eq : ndj.toNat < s.new_cap.toNat := by
                                    rw [hcj] at hcj_pi; injection hcj_pi with heq
                                    rw [heq]; omega
                                  exact ⟨ndj, hcj, conePartialMap_step_preserves_mapped hpm'
                                    hcap_lt (let ⟨v, hv, hlt, _⟩ := hmapped; ⟨v, hv, hlt⟩)
                                    hn2l' hndj_eq hexj hnv1_le⟩
                              · framecalc
            · tactic =>
                have hi_eq : i.toNat = nCone.toNat := by
                  have : ¬ i.toNat < nCone.toNat := hc
                  omega
                rw [hi_eq] at hgates1 hmap1
                refine wp_loop_inv (ts := [i32, i32, i32])
                  (fun (nv2, loc2, j, ()) ml2 => ∃ n2l2 l2n2 : List (BitVec 32),
                    j.toNat ≤ nCone.toNat ∧
                    ConePartialMap s.new_len.toNat s.new_cap.toNat nv2.toNat n2l2 l2n2 ∧
                    (∀ k < nCone.toNat, ∃ nd, cone[k]? = some nd ∧
                      ∃ v, n2l2[nd.toNat]? = some v ∧ v.toNat < nv2.toNat) ∧
                    (∀ k < j.toNat, ∃ nd l0 l1,
                      cone[k]? = some nd ∧ newW[nd.toNat]? = some (encodeGate64 l0 l1) ∧
                      (∃ v0, n2l2[l0.toNat / 2]? = some v0 ∧ v0.toNat < nv2.toNat) ∧
                      (∃ v1, n2l2[l1.toNat / 2]? = some v1 ∧ v1.toNat < nv2.toNat)) ∧
                    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
                      array (t := i32) s.node_to_local n2l2 ⋆
                      array (t := i32) s.local_to_node l2n2 ⋆
                      array (t := i32) s.cone_buf cone ⋆ R) ml2)
                  (fun (_, _, j, ()) _ => nCone.toNat - j.toNat)
                  (fun J2 hJ2 => by
                    sym =>
                      fsteps
                      tactic =>
                        exact ⟨n2l1, l2n1, Nat.zero_le _, hpm1, hmap1,
                          fun _ hk => absurd hk (Nat.not_lt_zero _), hml⟩)
                  (fun J2 (nv2, loc2, j, ()) ml2
                      ⟨n2l2, l2n2, hj_le, hpm2, hmap2, hin2, hml2⟩ ih2 => by
                    sym =>
                      fsteps
                      · tactic =>
                          have hj_lt : j.toNat < nCone.toNat := by omega
                          obtain ⟨nd, l0, l1, hcj, hwg, hl0_ge, hl1_ge, hl0_lt, hl1_lt⟩ :=
                            hgates1 j.toNat hj_lt
                          obtain ⟨nd', hcj', _, hnd_len⟩ := hbuf.2.2.1 j.toNat hj_lt
                          have hnd_eq : nd = nd' := Option.some.inj (by rw [← hcj, hcj'])
                          subst hnd_eq
                          have hj_cone : j.toNat < cone.length := by omega
                          have hcj_get : cone[j.toNat]'hj_cone = nd :=
                            Option.some.inj (by rw [← List.getElem?_eq_getElem hj_cone, hcj])
                          have hnd_w' : nd.toNat < newW.length := by omega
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
                            rw [hwg_get]; exact encodeGate64_lo l0 l1
                          have hl1_eq : BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w >>> 32) =
                              l1.toBitVec := by
                            rw [hwg_get]; exact encodeGate64_hi l0 l1
                          have hl0_len : (BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w &&& 4294967295) >>>
                              1).toNat < s.new_len.toNat := by
                            rw [hl0_eq, ushr1_u32]; omega
                          have hl1_len : (BitVec.setWidth 32
                              (newW[(cone[j.toNat]'hj_cone).toNat]'hnd_w >>> 32) >>>
                              1).toNat < s.new_len.toNat := by
                            rw [hl1_eq, ushr1_u32]; omega
                          sym =>
                            fsteps
                            tactic =>
                              c0_call hMap
                              refine ⟨s, n2l2, l2n2,
                                (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                (by dsimp only [Arg.val]; exact hl0_len), hpm2,
                                (by dsimp only [Arg.val]; rw [cecCtxMem_eq_At]; framecalc),
                                fun loc3 nv3 n2l3 l2n3 m3 hpm3 hmapped3 hl2n3 hn2l3 hm3 => ?_⟩
                              dsimp only [Arg.val] at hmapped3 hn2l3 hm3
                              rw [cecCtxMem_eq_At] at hm3
                              sym =>
                                fsteps
                                tactic =>
                                  c0_call hMap
                                  refine ⟨s, n2l3, l2n3,
                                    (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                    (by dsimp only [Arg.val]; exact hl1_len), hpm3,
                                    (by dsimp only [Arg.val]; rw [cecCtxMem_eq_At]; framecalc),
                                    fun loc4 nv4 n2l4 l2n4 m4 hpm4 hmapped4 hl2n4 hn2l4 hm4 => ?_⟩
                                  dsimp only [Arg.val] at hmapped4 hn2l4 hm4
                                  rw [cecCtxMem_eq_At] at hm4
                                  sym =>
                                    fsteps
                                    · tactic => bv_omega
                                    · tactic =>
                                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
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
                                        refine ⟨n2l4, l2n4, by rw [hj1]; omega, hpm4, ?_, ?_, ?_⟩
                                        · intro k hk
                                          obtain ⟨ndk, hck, hexk⟩ := hmap2 k hk
                                          obtain ⟨ndk', hck', _, hndk_len⟩ := hbuf.2.2.1 k hk
                                          have hndk_eq : ndk = ndk' :=
                                            Option.some.inj (by rw [← hck, hck'])
                                          exact ⟨ndk, hck, step34 (by rw [hndk_eq]; omega) hexk⟩
                                        · intro k hk
                                          rw [hj1] at hk
                                          by_cases hkj : k = j.toNat
                                          · subst hkj
                                            refine ⟨nd, l0, l1, hcj, hwg, ?_, hm4'⟩
                                            exact conePartialMap_step_preserves_mapped hpm4
                                              hcap_lt hm4' hn2l4 (by omega) hm3' hnv3_le
                                          · obtain ⟨ndk, l0k, l1k, hck, hwgk, hex0, hex1⟩ :=
                                              hin2 k (by omega)
                                            obtain ⟨ndk_b, hck_b, _, hndk_len⟩ :=
                                              hbuf.2.2.1 k (by omega)
                                            obtain ⟨ndk_g, g0, g1, hck', hwgk', _, _, hg0, hg1⟩ :=
                                              hgates1 k (by omega)
                                            rw [hck] at hck'; injection hck' with hnd_eq
                                            rw [← hnd_eq, hwgk] at hwgk'; injection hwgk' with hw_eq
                                            have hg01 : g0 = l0k ∧ g1 = l1k := by
                                              have hd := congrArg decodeGate64 hw_eq
                                              rw [decodeGate64_encodeGate64,
                                                decodeGate64_encodeGate64] at hd
                                              exact ⟨(Prod.ext_iff.mp hd).1.symm,
                                                (Prod.ext_iff.mp hd).2.symm⟩
                                            have hndk_eq : ndk = ndk_b :=
                                              Option.some.inj (by rw [← hck, hck_b])
                                            rw [← hndk_eq] at hndk_len
                                            rw [← hnd_eq] at hg0 hg1
                                            rw [hg01.1] at hg0
                                            rw [hg01.2] at hg1
                                            refine ⟨ndk, l0k, l1k, hck, hwgk,
                                              step34 (by omega) hex0, step34 (by omega) hex1⟩
                                        · framecalc
                      · tactic =>
                          have hj_eq : j.toNat = nCone.toNat := by omega
                          rw [hj_eq] at hin2
                          c0_call hMap
                          refine ⟨s, n2l2, l2n2,
                            (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                            (by dsimp only [Arg.val]; exact hlhs_lt), hpm2,
                            (by dsimp only [Arg.val]; rw [cecCtxMem_eq_At]; framecalc),
                            fun locL nvL n2lL l2nL mL hpmL hmappedL hl2nL hn2lL hmL => ?_⟩
                          dsimp only [Arg.val] at hmappedL hn2lL hmL
                          have hnv2_le : nv2.toNat ≤ s.new_cap.toNat :=
                            Nat.le_trans hpm2.2.2.1 hpm2.2.2.2.1
                          have hlhs_idx : (lhs >>> 1).toNat = lhs.toNat / 2 := ushr1_eq_div2 lhs
                          rw [hlhs_idx] at hmappedL hn2lL
                          have hmL' : ∃ v, n2lL[lhs.toNat / 2]? = some v ∧ v.toNat < nvL.toNat :=
                            let ⟨v, hv, hlt, _⟩ := hmappedL; ⟨v, hv, hlt⟩
                          sym =>
                            fsteps
                            · tactic =>
                                have hrhs_ge2 : rhs.toNat ≥ 2 := by
                                  simp only [bv32_two_toNat] at *; omega
                                have hrhs_bd : (rhs >>> 1).toNat < s.new_len.toNat :=
                                  hrhs_lt hrhs_ge2
                                c0_call hMap
                                refine ⟨s, n2lL, l2nL,
                                  (array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf cone ⋆ R),
                                  (by dsimp only [Arg.val]; exact hrhs_bd), hpmL,
                                  (by dsimp only [Arg.val]; framecalc),
                                  fun locR nvR n2lR l2nR mR hpmR hmappedR hl2nR hn2lR hmR => ?_⟩
                                dsimp only [Arg.val] at hmappedR hn2lR hmR
                                sym =>
                                  fsteps
                                  tactic =>
                                    have hnvL_le : nvL.toNat ≤ s.new_cap.toNat :=
                                      Nat.le_trans hpmL.2.2.1 hpmL.2.2.2.1
                                    have hrhs_idx : (rhs >>> 1).toNat = rhs.toNat / 2 :=
                                      ushr1_eq_div2 rhs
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
                                    have hpos : 0 < nvR.toNat := by
                                      obtain ⟨v, _, hvlt⟩ := hmR'; omega
                                    refine hpost true nvR n2lR l2nR mR (by
                                      rw [coneMapMem]; framecalc)
                                      (fun _ => ⟨hnew_cap_bd, hncone_le, hlhs_ge, hpmR, hgates1, ?_,
                                        ?_, ?_, hpos⟩) (fun h => absurd h (by decide))
                                    · intro k hk
                                      obtain ⟨ndk, l0k, l1k, hck, hwgk, hex0, hex1⟩ := hin2 k hk
                                      obtain ⟨ndk', hck', hexn⟩ := hmap2 k hk
                                      rw [hck] at hck'; injection hck' with hnd_eq
                                      obtain ⟨ndk_b, hck'', _, hndk_len⟩ := hbuf.2.2.1 k hk
                                      have hnd_eq2 : ndk = ndk_b :=
                                        Option.some.inj (by rw [← hck, hck''])
                                      obtain ⟨ndk_g, g0, g1, hck_g, hwgk_g, _, _, hg0, hg1⟩ :=
                                        hgates1 k hk
                                      rw [hck] at hck_g; injection hck_g with hnd_g
                                      rw [← hnd_g, hwgk] at hwgk_g; injection hwgk_g with hw_g
                                      have hg01 : g0 = l0k ∧ g1 = l1k := by
                                        have hd := congrArg decodeGate64 hw_g
                                        rw [decodeGate64_encodeGate64,
                                          decodeGate64_encodeGate64] at hd
                                        exact ⟨(Prod.ext_iff.mp hd).1.symm,
                                          (Prod.ext_iff.mp hd).2.symm⟩
                                      rw [← hnd_eq2] at hndk_len
                                      rw [← hnd_g] at hg0 hg1
                                      rw [hg01.1] at hg0
                                      rw [hg01.2] at hg1
                                      exact ⟨ndk, l0k, l1k, hck, hwgk,
                                        stepLR (by omega) (hnd_eq ▸ hexn),
                                        stepLR (by omega) hex0,
                                        stepLR (by omega) hex1⟩
                                    · intro _
                                      have hlhs_div : lhs.toNat / 2 < s.new_len.toNat := by
                                        rw [← hlhs_idx]; exact hlhs_lt
                                      exact conePartialMap_step_preserves_mapped hpmR
                                        hcap_lt hmR' hn2lR
                                        (Nat.lt_of_lt_of_le hlhs_div hnew_len_le) hmL' hnvL_le
                                    · intro _; exact hmR'
                            · tactic =>
                                have hrhs_lt2 : ¬ rhs.toNat ≥ 2 := by
                                  simp only [bv32_two_toNat] at *; omega
                                have hpos : 0 < nvL.toNat := by
                                  obtain ⟨v, _, hvlt⟩ := hmL'; omega
                                refine hpost true nvL n2lL l2nL mL (by
                                  rw [coneMapMem]; framecalc)
                                  (fun _ => ⟨hnew_cap_bd, hncone_le, hlhs_ge, hpmL, hgates1, ?_,
                                    fun _ => hmL', fun h => absurd h hrhs_lt2, hpos⟩)
                                  (fun h => absurd h (by decide))
                                intro k hk
                                obtain ⟨ndk, l0k, l1k, hck, hwgk, hex0, hex1⟩ := hin2 k hk
                                obtain ⟨ndk', hck', hexn⟩ := hmap2 k hk
                                rw [hck] at hck'; injection hck' with hnd_eq
                                obtain ⟨ndk_b, hck'', _, hndk_len⟩ := hbuf.2.2.1 k hk
                                have hnd_eq2 : ndk = ndk_b :=
                                  Option.some.inj (by rw [← hck, hck''])
                                obtain ⟨ndk_g, g0, g1, hck_g, hwgk_g, _, _, hg0, hg1⟩ :=
                                  hgates1 k hk
                                rw [hck] at hck_g; injection hck_g with hnd_g
                                rw [← hnd_g, hwgk] at hwgk_g; injection hwgk_g with hw_g
                                have hg01 : g0 = l0k ∧ g1 = l1k := by
                                  have hd := congrArg decodeGate64 hw_g
                                  rw [decodeGate64_encodeGate64,
                                    decodeGate64_encodeGate64] at hd
                                  exact ⟨(Prod.ext_iff.mp hd).1.symm,
                                    (Prod.ext_iff.mp hd).2.symm⟩
                                rw [← hnd_eq2] at hndk_len
                                rw [← hnd_g] at hg0 hg1
                                rw [hg01.1] at hg0
                                rw [hg01.2] at hg1
                                exact ⟨ndk, l0k, l1k, hck, hwgk,
                                  conePartialMap_step_preserves_mapped hpmL
                                    hcap_lt hmL' hn2lL (by omega) (hnd_eq ▸ hexn) hnv2_le,
                                  conePartialMap_step_preserves_mapped hpmL
                                    hcap_lt hmL' hn2lL (by omega) hex0 hnv2_le,
                                  conePartialMap_step_preserves_mapped hpmL
                                    hcap_lt hmL' hn2lL (by omega) hex1 hnv2_le⟩))

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
