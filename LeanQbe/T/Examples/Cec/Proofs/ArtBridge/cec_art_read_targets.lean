/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_targets
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_read_targets` (`Proofs.ArtBridge.cec_art_read_targets`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem rt_fit4_lt {n : Nat} (h : n < 2 ^ 32) : 4 * n ≤ 2 ^ 64 := by omega
private theorem rt_fit4_pairs {p w : Nat} (hp : p = 2 * w) (hw : w ≤ 128) : 4 * p ≤ 2 ^ 64 := by
  omega
private theorem rt_fit4_tgts {t w : Nat} (ht : t = w) (hw : w ≤ 128) : 4 * t ≤ 2 ^ 64 := by omega
private theorem rt_lt_of_not_le {a b : BitVec 32} (h : ¬ b.toNat ≤ a.toNat) :
    a.toNat < b.toNat := Nat.lt_of_not_le h
private theorem rt_lt_sub {t cur origLen subLen : Nat} (h1 : t < cur) (h2 : cur ≤ origLen)
    (h3 : subLen = origLen) : t < subLen := by omega
private theorem rt_lt_pairs {j w pLen : Nat} (h1 : j < w) (h2 : pLen = 2 * w) : j < pLen := by
  omega
private theorem rt_bv32_add1_lt {j w : BitVec 32} (h : j.toNat < w.toNat) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) w.isLt)
private theorem rt_sub_succ_lt {j w : Nat} (h : j < w) : w - (j + 1) < w - j := by omega
private theorem rt_lt_prev {k j : Nat} (h1 : k < j + 1) (h2 : k ≠ j) : k < j := by omega
private theorem rt_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega

private theorem rt_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-- WP soundness proof for `cec_art_read_targets` against `cecArtReadTargetsSpec`. -/
public theorem cec_art_read_targets_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecArtReadTargetsSpec xs m Q X → Func.wp Γ cec_art_read_targets_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, tgtsPtr, w, ⟨⟩⟩ m Q X
    ⟨s, sub, pairs, tgts, hintsBs, R, hwLe, hsubInv, hstr, hpLen, htLen, hm, hQ⟩
  have hsubFit : 4 * sub.length ≤ 2 ^ 64 := hsubInv.1.symm ▸ rt_fit4_lt s.orig_len.isLt
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 := rt_fit4_pairs hpLen hwLe
  have htFit : 4 * tgts.length ≤ 2 ^ 64 := rt_fit4_tgts htLen hwLe
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_read_targets_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32, .bool, i32])
        (fun (j, _ok, _t, ()) ml => ∃ (sL : CecCtxState) (tgtsL : List (BitVec 32)),
          j.toNat ≤ w.toNat ∧
          sL = { s with hints_pos := sL.hints_pos } ∧
          StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
          tgtsL.length = w.toNat ∧
          (∀ k, k < j.toNat → ∃ t l,
            tgtsL[k]? = some t ∧ pairs[k]? = some l ∧
            s.n_pi.toNat < t.toNat ∧ t.toNat < s.cur.toNat ∧ sub[t.toNat]? = some l) ∧
          (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
            array (t := i32) s.subst sub ⋆
            array (t := i32) pairsPtr pairs ⋆
            array (t := i32) tgtsPtr tgtsL ⋆
            bytesMem s.hints_ptr hintsBs ⋆ R) ml)
        (fun (j, _ok, _t, ()) _ => w.toNat - j.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨s, tgts, Nat.zero_le _, rfl, hstr, htLen,
                fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
              exact rt_sep_of_eq hm (by ac_rfl))
        (fun J (j, _ok, _t, ()) ml ⟨sL, tgtsL, hjLe, hsEq, hstrL, htLenL, hdone, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < w.toNat := ‹j.toNat < w.toNat›
                apply wp_call_of_spec; apply hHint
                dsimp only [vals, Arg.val]
                have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                refine ⟨sL, hintsBs,
                  array (t := i32) s.subst sub ⋆ array (t := i32) pairsPtr pairs ⋆
                    array (t := i32) tgtsPtr tgtsL ⋆ R,
                  hstrL.1, hstrL.2.2, ?_, ?_⟩
                · rw [cecCtxMem_eq_At, hptrEq]
                  exact rt_sep_of_eq hml (by ac_rfl)
                · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                      4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                  · simp only [hrem]
                    intro m1 hm1
                    generalize htDef :
                      (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = t
                    let s1 : CecCtxState := { sL with hints_pos := sL.hints_pos + 4#64 }
                    have hs1Eq : s1 = { s with hints_pos := s1.hints_pos } := by
                      dsimp only [s1]; rw [hsEq]
                    have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs :=
                      streamReadable_advance hstrL hrem.2
                    rw [cecCtxMem_eq_At] at hm1
                    change (Eq ((toCecCtx s1).toBytes.At cxPtr) ⋆
                      bytesMem sL.hints_ptr hintsBs ⋆ _) m1 at hm1
                    rw [hptrEq] at hm1
                    sym =>
                      fsteps
                      · tactic =>
                          refine hQ false s1 tgtsL m1 hs1Eq hstr1 htLenL (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          exact rt_sep_of_eq hm1 (by ac_rfl)
                      · tactic =>
                          refine hQ false s1 tgtsL m1 hs1Eq hstr1 htLenL (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          exact rt_sep_of_eq hm1 (by ac_rfl)
                      · tactic =>
                          have htPi : s.n_pi.toNat < t.toNat := by
                            have h1 : sL.n_pi = s.n_pi := by rw [hsEq]
                            rw [← h1]
                            exact rt_lt_of_not_le ‹¬ t.toNat ≤ sL.n_pi.toNat›
                          have htCur : t.toNat < s.cur.toNat := by
                            have h1 : sL.cur = s.cur := by rw [hsEq]
                            rw [← h1]
                            exact rt_lt_of_not_le ‹¬ sL.cur.toNat ≤ t.toNat›
                          have htSub : t.toNat < sub.length :=
                            rt_lt_sub htCur hsubInv.2.2.1 hsubInv.1
                          have hjP : j.toNat < pairs.length := rt_lt_pairs hjLt hpLen
                          have hjT : j.toNat < tgtsL.length := htLenL.symm ▸ hjLt
                          sym =>
                            fsteps
                            · tactic =>
                                refine hQ false s1 tgtsL m1 hs1Eq hstr1 htLenL
                                  (fun h => by cases h) ?_
                                rw [cecCtxMem_eq_At]
                                exact rt_sep_of_eq hm1 (by ac_rfl)
                            · tactic =>
                                rw [rt_bv32_add1_lt hjLt]
                                exact rt_sub_succ_lt hjLt
                            · tactic =>
                                have hj1 : (j + 1).toNat = j.toNat + 1 := rt_bv32_add1_lt hjLt
                                have hsubEq : sub[t.toNat]'htSub = pairs[j.toNat]'hjP :=
                                  ‹sub[t.toNat]'htSub = pairs[j.toNat]'hjP›
                                refine ⟨s1, tgtsL.set j.toNat t,
                                  hj1 ▸ Nat.succ_le_of_lt hjLt,
                                  hs1Eq, hstr1, by simp [htLenL], ?_, ?_⟩
                                · intro k hk
                                  rw [hj1] at hk
                                  by_cases hkj : k = j.toNat
                                  · subst hkj
                                    refine ⟨t, pairs[j.toNat]'hjP, List.getElem?_set_self hjT,
                                      List.getElem?_eq_getElem hjP, htPi, htCur, ?_⟩
                                    rw [List.getElem?_eq_getElem htSub, hsubEq]
                                  · obtain ⟨t', l', htk, hpk, h1, h2, h3⟩ :=
                                      hdone k (rt_lt_prev hk hkj)
                                    exact ⟨t', l',
                                      by rw [List.getElem?_set_ne (Ne.symm hkj)]; exact htk,
                                      hpk, h1, h2, h3⟩
                                · framecalc
                  · simp only [hrem, ↓reduceIte]
                    sym =>
                      fsteps
                      tactic =>
                        refine hQ false sL tgtsL ml hsEq hstrL htLenL (fun h => by cases h) ?_
                        rw [cecCtxMem_eq_At]
                        exact rt_sep_of_eq hml (by ac_rfl)
            · tactic =>
                have hjEq : j.toNat = w.toNat :=
                  rt_eq_of_le_not_lt hjLe ‹¬ j.toNat < w.toNat›
                refine hQ true sL tgtsL ml hsEq hstrL htLenL
                  (fun _ => ⟨htLenL, Nat.le_of_eq hpLen.symm,
                    fun k hk => hdone k (hjEq.symm ▸ hk)⟩) ?_
                rw [cecCtxMem_eq_At]
                exact rt_sep_of_eq hml (by ac_rfl))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
