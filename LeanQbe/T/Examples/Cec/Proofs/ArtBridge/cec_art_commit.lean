/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_commit` (`Proofs.ArtBridge.cec_art_commit`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common

/-- WP soundness proof for `cec_art_commit` against `cecArtCommitSpec`. -/
public theorem cec_art_commit_wp (Γ : Env) :
    ∀ xs m Q X, cecArtCommitSpec xs m Q X → Func.wp Γ cec_art_commit_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, tgtsPtr, w, ⟨⟩⟩ m Q X
    ⟨s, sub, pairs, tgts, orig, ng, R, hwLe, hnewLen, hsubInv, hsok0, htgts, hpLen, hequiv,
      hm, hQ⟩
  have hwMax : w.toNat ≤ 128 := hwLe
  have htLen : tgts.length = w.toNat := htgts.1
  have hsubFit : 4 * sub.length ≤ 2 ^ 64 := by
    have := hsubInv.1; have := s.orig_len.isLt; omega
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 := by omega
  have htFit : 4 * tgts.length ≤ 2 ^ 64 := by omega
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
                have hjLt : j.toNat < w.toNat := by bv_omega
                have hjT : j.toNat < tgts.length := by omega
                have hjP : (w + j).toNat < pairs.length := by bv_omega
                obtain ⟨t, l, htj, hpl, htPi, htCur, hsub0T⟩ := htgts.2.2 j.toNat hjLt
                obtain ⟨l', r, hpl', hpr, hrBd, hlrEq⟩ := hequiv j.toNat hjLt
                have hlEq : l' = l := Option.some.inj (hpl'.symm.trans hpl)
                rw [hlEq] at hlrEq
                have htGet : tgts[j.toNat]'hjT = t :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hjT, htj])
                have hwjNat : (w + j).toNat = w.toNat + j.toNat := by bv_omega
                have hrGet : pairs[(w + j).toNat]'hjP = r :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hjP, hwjNat, hpr])
                have htSub : (tgts[j.toNat]'hjT).toNat < sub'.length := by
                  rw [htGet, hsubInv'.1]; have := hsubInv'.2.2.1; omega
                sym =>
                  fsteps
                  · tactic => bv_omega
                  · tactic =>
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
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
                      refine ⟨sub'.set t.toNat r, by rw [hj1]; omega, hsubInv'', hsok'', ?_⟩
                      rw [← hsetEq]
                      clear htGet hrGet hlEq
                      subst_vars
                      framecalc
            · tactic =>
                refine hQ sub' ml hsubInv' hsok' ?_
                rw [cecCtxMem_eq_At]
                framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
