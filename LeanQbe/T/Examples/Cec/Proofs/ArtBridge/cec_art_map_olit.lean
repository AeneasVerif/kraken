/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_olit
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_map_olit` (`Proofs.ArtBridge.cec_art_map_olit`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

/-- WP soundness proof for `cec_art_map_olit` against `cecArtMapOlitSpec`. -/
public theorem cec_art_map_olit_wp (Γ : Env) :
    ∀ xs m Q X, cecArtMapOlitSpec xs m Q X → Func.wp Γ cec_art_map_olit_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, olitPtr, w, ⟨⟩⟩ m Q X
    ⟨s, n2l, pairs, olit, R, hwLe, hpLen, hoLen, hn2lLen, hnewLe, hcapBd, hpairsBd, hn2lBd,
      hm, hQ⟩
  have hwMax : w.toNat ≤ 128 := hwLe
  have hn2w : (2#32 * w).toNat = 2 * w.toNat := by bv_omega
  have hn2lFit : 4 * n2l.length ≤ 2 ^ 64 := by
    have := s.new_cap.isLt; omega
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 := by omega
  have hoFit : 4 * olit.length ≤ 2 ^ 64 := by omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_map_olit_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (j, ()) ml => ∃ olit' : List (BitVec 32),
          j.toNat ≤ 2 * w.toNat ∧
          olit'.length = 2 * w.toNat ∧
          (∀ k, k < j.toNat → ∃ l ol,
            pairs[k]? = some l ∧ olit'[k]? = some ol ∧
            CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
            array (t := i32) s.node_to_local n2l ⋆
            array (t := i32) pairsPtr pairs ⋆
            array (t := i32) olitPtr olit' ⋆ R) ml)
        (fun (j, ()) _ => 2 * w.toNat - j.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨olit, Nat.zero_le _, hoLen, fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
              framecalc)
        (fun J (j, ()) ml ⟨olit', hjLe, hoLen', hdone, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < 2 * w.toNat := by bv_omega
                have hjP : j.toNat < pairs.length := by omega
                obtain ⟨lit, hplit, hlitBd⟩ := hpairsBd j.toNat hjLt
                have hlitGet : pairs[j.toNat]'hjP = lit :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hjP, hplit])
                have hndLt : (pairs[j.toNat]'hjP >>> 1#32).toNat < n2l.length := by
                  rw [hlitGet, bv32_lsr1_toNat]; omega
                have hjO : j.toNat < olit'.length := by omega
                sym =>
                  fsteps
                  · tactic =>
                      refine hQ false olit' ml hoLen' (fun h => by cases h) ?_
                      rw [cecCtxMem_eq_At]
                      framecalc
                  · tactic =>
                      bv_omega
                  · tactic =>
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                      let nd := (lit >>> 1#32).toNat
                      have hndEq : (pairs[j.toNat]'hjP >>> 1#32).toNat = nd := by rw [hlitGet]
                      let v := n2l[nd]'(by rw [← hndEq]; exact hndLt)
                      have hvGet : n2l[(pairs[j.toNat]'hjP >>> 1#32).toNat]'hndLt = v := by
                        simp only [v, hndEq]
                      have hvNe : v ≠ cecNone32 := by
                        have hne : n2l[(pairs[j.toNat]'hjP >>> 1#32).toNat]'hndLt ≠ 4294967295#32 :=
                          by assumption
                        simpa only [hvGet, cecNone32] using hne
                      have hvSome : n2l[nd]? = some v := List.getElem?_eq_getElem (by omega)
                      have hvLtNew : v.toNat < s.new_len.toNat :=
                        hn2lBd nd v (by omega) hvSome hvNe
                      have hv31 : v.toNat < 2 ^ 31 := by
                        unfold cecMaxNodesNat cecMaxOutNat at hcapBd; omega
                      let newOl := (v <<< 1#32) ||| (lit &&& 1#32)
                      have hphi : n2lFun n2l (UInt32.ofBitVec lit >>> 1).toNat = some v.toNat := by
                        rw [u32_ofBitVec_lsr1_toNat]
                        have hndDiv : nd = lit.toNat / 2 := bv32_lsr1_toNat lit
                        rw [← hndDiv]
                        exact n2lFun_of_some hvSome hvNe
                      have hmapNew :
                          CutLitMapped (n2lFun n2l) (UInt32.ofBitVec lit)
                            (UInt32.ofBitVec newOl) := by
                        rw [bv32_pack_lit_eq_mapCutLit]
                        exact mapCutLit_mapped hphi hv31
                      have hsetEq :
                          olit'.set j.toNat
                              ((n2l[(pairs[j.toNat]'hjP >>> 1#32).toNat]'hndLt <<< 1#32) |||
                                (pairs[j.toNat]'hjP &&& 1#32)) =
                            olit'.set j.toNat newOl := by
                        rw [hvGet, hlitGet]
                      refine ⟨olit'.set j.toNat newOl, by rw [hj1]; omega,
                        by simp [hoLen'], ?_, ?_⟩
                      · intro k hk
                        rw [hj1] at hk
                        by_cases hkj : k = j.toNat
                        · subst hkj
                          exact ⟨lit, newOl, hplit, List.getElem?_set_self hjO, hmapNew⟩
                        · obtain ⟨l', ol', hpl', hol', hm'⟩ := hdone k (by omega)
                          exact ⟨l', ol', hpl',
                            by rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hol', hm'⟩
                      · rw [← hsetEq]
                        framecalc
            · tactic =>
                have hjEq : j.toNat = 2 * w.toNat := by bv_omega
                refine hQ true olit' ml hoLen' (fun _ => ⟨hpLen, hoLen', fun k hk =>
                  hdone k (by omega)⟩) ?_
                rw [cecCtxMem_eq_At]
                framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
