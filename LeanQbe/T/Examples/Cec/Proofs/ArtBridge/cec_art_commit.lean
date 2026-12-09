/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_commit` (`Proofs.ArtBridge.cec_art_commit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem ac_fit4_lt {n : Nat} (h : n < 2 ^ 32) : 4 * n ≤ 2 ^ 64 := by omega
private theorem ac_fit4_2w {p w : Nat} (h1 : p = 2 * w) (h2 : w ≤ 128) : 4 * p ≤ 2 ^ 64 := by omega
private theorem ac_fit4_w {t w : Nat} (h1 : t = w) (h2 : w ≤ 128) : 4 * t ≤ 2 ^ 64 := by omega
private theorem ac_wj_toNat {w j : BitVec 32} (hw : w.toNat ≤ 128) (hj : j.toNat < w.toNat) :
    (w + j).toNat = w.toNat + j.toNat ∧ (j + 1).toNat = j.toNat + 1 ∧
      w.toNat - (j.toNat + 1) < w.toNat - j.toNat := by
  have h1 : (w + j).toNat = w.toNat + j.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : (j + 1).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, by omega⟩
private theorem ac_lt_pairs {w j pLen : Nat} (hj : j < w) (hp : pLen = 2 * w) : w + j < pLen := by
  omega
private theorem ac_lt_sub {t cur ol len : Nat} (h1 : t < cur) (h2 : cur ≤ ol) (h3 : len = ol) :
    t < len := by omega

/-- WP soundness proof for `cec_art_commit` against `cecArtCommitSpec`. -/
public theorem cec_art_commit_wp (Γ : Env) :
    ∀ xs m Q X, cecArtCommitSpec xs m Q X → Func.wp Γ cec_art_commit_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, tgtsPtr, w, ⟨⟩⟩ m Q X
    ⟨s, sub, pairs, tgts, orig, ng, R, hwLe, hnewLen, hsubInv, hsok0, htgts, hpLen, hequiv,
      hm, hQ⟩
  have hwMax : w.toNat ≤ 128 := hwLe
  have htLen : tgts.length = w.toNat := htgts.1
  have hsubFit : 4 * sub.length ≤ 2 ^ 64 := hsubInv.1.symm ▸ ac_fit4_lt s.orig_len.isLt
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 := ac_fit4_2w hpLen hwMax
  have htFit : 4 * tgts.length ≤ 2 ^ 64 := ac_fit4_w htLen hwMax
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_commit_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (j, ()) ml => ∃ sub' : List (BitVec 32),
          j.toNat ≤ w.toNat ∧
          SubstInv s sub' ∧
          SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s.cur.toNat ∧
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
            array (t := i32) s.subst sub' ⋆
            array (t := i32) pairsPtr pairs ⋆
            array (t := i32) tgtsPtr tgts ⋆ R) ml)
        (fun (j, ()) _ => w.toNat - j.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨sub, Nat.zero_le _, hsubInv, hsok0, ?_⟩
              framecalc)
        (fun J (j, ()) ml ⟨sub', hjLe, hsubInv', hsok', hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < w.toNat := ‹j.toNat < w.toNat›
                have ⟨hwjNat, hj1, hdec⟩ := ac_wj_toNat hwMax hjLt
                have hjT : j.toNat < tgts.length := htLen.symm ▸ hjLt
                have hjP : (w + j).toNat < pairs.length := hwjNat.symm ▸ ac_lt_pairs hjLt hpLen
                obtain ⟨t, l, htj, hpl, htPi, htCur, hsub0T⟩ := htgts.2.2 j.toNat hjLt
                obtain ⟨l', r, hpl', hpr, hrBd, hlrEq⟩ := hequiv j.toNat hjLt
                have hlEq : l' = l := Option.some.inj (hpl'.symm.trans hpl)
                rw [hlEq] at hlrEq
                have htGet : tgts[j.toNat]'hjT = t :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hjT, htj])
                have hrGet : pairs[(w + j).toNat]'hjP = r :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hjP, hwjNat, hpr])
                have htSub : (tgts[j.toNat]'hjT).toNat < sub'.length :=
                  htGet.symm ▸ ac_lt_sub htCur hsubInv'.2.2.1 hsubInv'.1
                sym =>
                  fsteps
                  · tactic => exact hj1.symm ▸ hdec
                  · tactic =>
                      have hrEval : ∀ ρ : Nat → Bool,
                          ng.evalLit ρ (UInt32.ofBitVec r) =
                            orig.evalLit ρ (UInt32.ofNat (2 * t.toNat)) := by
                        intro ρ
                        rw [← hlrEq ρ]
                        have hsub0Get :
                            (sub.map UInt32.ofBitVec).toArray.getD t.toNat 0 =
                              UInt32.ofBitVec l := by
                          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
                            List.getElem?_map, hsub0T]
                          rfl
                        rw [← hsub0Get]
                        exact hsok0.subst_ok t.toNat htCur ρ
                      have hsubInv'' : SubstInv s (sub'.set t.toNat r) :=
                        substInv_set_target_same hsubInv' htPi htCur hrBd
                      have hsok'' :
                          SubstOk orig ng
                            ((sub'.set t.toNat r).map UInt32.ofBitVec).toArray s.cur.toNat :=
                        substOk_set_target_eval hnewLen hsubInv'.1 hsubInv'.2.2.1 hsok'
                          htCur hrBd hrEval
                      have hsetEq :
                          sub'.set (tgts[j.toNat]'hjT).toNat (pairs[(w + j).toNat]'hjP) =
                            sub'.set t.toNat r := by
                        rw [htGet, hrGet]
                      refine ⟨sub'.set t.toNat r, hj1 ▸ Nat.succ_le_of_lt hjLt,
                        hsubInv'', hsok'', ?_⟩
                      rw [← hsetEq]
                      clear htGet hrGet hlEq
                      subst_vars
                      framecalc
            · tactic =>
                refine hQ sub' ml hsubInv' hsok' ?_
                rw [cecCtxMem_eq_At]
                framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
