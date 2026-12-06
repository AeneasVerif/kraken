/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux_olits
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# FrameCalc WP Proof of `cec_art_read_aux_olits` (`Proofs.ArtBridge.cec_art_read_aux_olits`)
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
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

/-- WP soundness proof for `cec_art_read_aux_olits` against `cecArtReadAuxOlitsSpec`. -/
public theorem cec_art_read_aux_olits_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecArtReadAuxOlitsSpec xs m Q X →
      Func.wp Γ cec_art_read_aux_olits_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, olitPtr, wLo, wHi, nv, ⟨⟩⟩ m Q X
    ⟨s, n2l, pairs, olit, hintsBs, R, hwTot, hwHi1, hpLen, hoLen, hn2lLen, hnewLe, hcapBd,
      hpairsBd, hn2lBd, hstr, hm, hQ⟩
  have hwMax : wLo.toNat + wHi.toNat ≤ 128 := hwTot
  have hn2lFit : 4 * n2l.length ≤ 2 ^ 64 := by
    have := s.new_cap.isLt; omega
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 := by omega
  have hoFit : 4 * olit.length ≤ 2 ^ 64 := by omega
  have hn2wLo : (2#32 * wLo).toNat = 2 * wLo.toNat := by bv_omega
  have hn2wHi : (2#32 * wHi).toNat = 2 * wHi.toNat := by bv_omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_read_aux_olits_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32, .bool, i32])
        (fun (j, _ok, _r, ()) ml =>
          ∃ (sL : CecCtxState) (olitL : List (BitVec 32)),
            j.toNat ≤ 2 * wLo.toNat ∧
            sL = { s with hints_pos := sL.hints_pos } ∧
            StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
            olitL.length = 2 * (wLo.toNat + wHi.toNat) ∧
            (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
              array (t := i32) s.node_to_local n2l ⋆
              array (t := i32) pairsPtr pairs ⋆
              array (t := i32) olitPtr olitL ⋆
              bytesMem s.hints_ptr hintsBs ⋆ R) ml)
        (fun (j, _ok, _r, ()) _ => 2 * wLo.toNat - j.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨s, olit, Nat.zero_le _, rfl, hstr, hoLen, ?_⟩
              framecalc)
        (fun J (j, _ok, _r, ()) ml ⟨sL, olitL, hjLe, hsEq, hstrL, hoLenL, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < 2 * wLo.toNat := by bv_omega
                c0_call hHint
                dsimp only [vals, Arg.val]
                have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                refine ⟨sL, hintsBs,
                  array (t := i32) s.node_to_local n2l ⋆
                    array (t := i32) pairsPtr pairs ⋆
                    array (t := i32) olitPtr olitL ⋆ R,
                  hstrL.1, hstrL.2.2, ?_, ?_⟩
                · rw [cecCtxMem_eq_At, hptrEq]
                  framecalc using hml
                · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                      4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                  · simp only [hrem]
                    intro m1 hm1
                    generalize hrDef :
                      (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = r
                    let s1 : CecCtxState := { sL with hints_pos := sL.hints_pos + 4#64 }
                    have hs1Eq : s1 = { s with hints_pos := s1.hints_pos } := by
                      dsimp only [s1]; rw [hsEq]
                    have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs :=
                      streamReadable_advance hstrL hrem.2
                    rw [cecCtxMem_eq_At, hptrEq] at hm1
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          refine hQ false s1 olitL m1 hs1Eq hstr1 hoLenL
                            (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          framecalc
                      · tactic =>
                          have hrBd : r.toNat / 2 < nv.toNat := by
                            simp only [Nat.pow_one] at *; bv_omega
                          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
                          refine wp_join_state_pure (ts := [i32])
                            (proj := fun dst : BitVec 32 => (dst, ()))
                            (Inv := fun dst => dst.toNat < olitL.length) ?_ ?_
                          · intro J2 dst hdst
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps
                              · tactic =>
                                  rw [show (j + 1).toNat = j.toNat + 1 from hj1]; omega
                              · tactic =>
                                  refine ⟨s1, olitL.set dst.toNat r,
                                    by simpa [hj1] using
                                      (show j.toNat + 1 ≤ 2 * wLo.toNat by omega),
                                    hs1Eq, hstr1, by simp [hoLenL], ?_⟩
                                  clear hrDef
                                  subst_vars
                                  framecalc
                          · intro J2 hJ2
                            sym =>
                              fsteps
                              · tactic => rw [hoLenL]; bv_omega
                              · tactic => rw [hoLenL]; bv_omega
                  · simp only [hrem, ↓reduceIte]
                    sym =>
                      fsteps
                      tactic =>
                        refine hQ false sL olitL ml hsEq hstrL hoLenL
                          (fun h => by cases h) ?_
                        rw [cecCtxMem_eq_At]
                        framecalc using hml
            · tactic =>
                sym =>
                  fsteps
                  tactic =>
                    refine wp_loop_inv (ts := [i32])
                      (fun (k, ()) ml2 => ∃ olit2 : List (BitVec 32),
                        k.toNat ≤ 2 * wHi.toNat ∧
                        olit2.length = 2 * (wLo.toNat + wHi.toNat) ∧
                        (∀ t, t < k.toNat → t < wHi.toNat →
                          ∃ l ol, pairs[t]? = some l ∧ olit2[wLo.toNat + t]? = some ol ∧
                            CutLitMapped (n2lFun n2l)
                              (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
                        (∀ t, t < k.toNat → wHi.toNat ≤ t →
                          ∃ r ol, pairs[t]? = some r ∧ olit2[2 * wLo.toNat + t]? = some ol ∧
                            CutLitMapped (n2lFun n2l)
                              (UInt32.ofBitVec r) (UInt32.ofBitVec ol)) ∧
                        (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
                          array (t := i32) s.node_to_local n2l ⋆
                          array (t := i32) pairsPtr pairs ⋆
                          array (t := i32) olitPtr olit2 ⋆
                          bytesMem s.hints_ptr hintsBs ⋆ R) ml2)
                      (fun (k, ()) _ => 2 * wHi.toNat - k.toNat)
                      (fun J2 hJ2 => by
                        sym =>
                          fsteps
                          tactic =>
                            refine ⟨olitL, Nat.zero_le _, hoLenL,
                              fun _ hk => absurd hk (Nat.not_lt_zero _),
                              fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
                            framecalc)
                      (fun J2 (k, ()) ml2 ⟨olit2, hkLe, hoLen2, hdoneL, hdoneR, hml2⟩ ih2 => by
                        sym =>
                          fsteps
                          · tactic =>
                              have hkLt : k.toNat < 2 * wHi.toNat := by bv_omega
                              have hkP : k.toNat < pairs.length := by omega
                              obtain ⟨lit, hplit, hlitBd⟩ := hpairsBd k.toNat hkLt
                              have hlitGet : pairs[k.toNat]'hkP = lit :=
                                Option.some.inj (by rw [← List.getElem?_eq_getElem hkP, hplit])
                              have hndLt : (pairs[k.toNat]'hkP >>> 1#32).toNat < n2l.length := by
                                rw [hlitGet, bv32_lsr1_toNat]; omega
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    refine hQ false sL olit2 ml2 hsEq hstrL hoLen2
                                      (fun h => by cases h) ?_
                                    rw [cecCtxMem_eq_At]
                                    framecalc
                                · tactic =>
                                    let nd := (lit >>> 1#32).toNat
                                    have hndEq : (pairs[k.toNat]'hkP >>> 1#32).toNat = nd := by
                                      rw [hlitGet]
                                    let v := n2l[nd]'(by rw [← hndEq]; exact hndLt)
                                    have hvGet :
                                        n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt = v := by
                                      simp only [v, hndEq]
                                    have hvNe : v ≠ cecNone32 := by
                                      have hne :
                                          n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt ≠
                                            4294967295#32 := by assumption
                                      simpa only [hvGet, cecNone32] using hne
                                    have hvSome : n2l[nd]? = some v :=
                                      List.getElem?_eq_getElem (by omega)
                                    have hvLtNew : v.toNat < s.new_len.toNat :=
                                      hn2lBd nd v (by omega) hvSome hvNe
                                    have hv31 : v.toNat < 2 ^ 31 := by
                                      unfold cecMaxNodesNat cecMaxOutNat at hcapBd; omega
                                    let newOl := (v <<< 1#32) ||| (lit &&& 1#32)
                                    have hphi : n2lFun n2l (UInt32.ofBitVec lit >>> 1).toNat =
                                        some v.toNat := by
                                      rw [u32_ofBitVec_lsr1_toNat]
                                      have hndDiv : nd = lit.toNat / 2 := bv32_lsr1_toNat lit
                                      rw [← hndDiv]
                                      exact n2lFun_of_some hvSome hvNe
                                    have hmapNew :
                                        CutLitMapped (n2lFun n2l) (UInt32.ofBitVec lit)
                                          (UInt32.ofBitVec newOl) := by
                                      rw [bv32_pack_lit_eq_mapCutLit]
                                      exact mapCutLit_mapped hphi hv31
                                    have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
                                    refine wp_join_state_pure (ts := [i32])
                                      (proj := fun dst : BitVec 32 => (dst, ()))
                                      (Inv := fun dst =>
                                        (k.toNat < wHi.toNat →
                                          dst.toNat = wLo.toNat + k.toNat) ∧
                                        (wHi.toNat ≤ k.toNat →
                                          dst.toNat = 2 * wLo.toNat + k.toNat)) ?_ ?_
                                    · intro J3 dst ⟨hdstL, hdstR⟩
                                      rw [Blocks.get_here]; dsimp only
                                      have hdstLt : dst.toNat < olit2.length := by
                                        by_cases hkw : k.toNat < wHi.toNat
                                        · have := hdstL hkw; omega
                                        · have := hdstR (by omega); omega
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            rw [show (k + 1).toNat = k.toNat + 1 from hk1]; omega
                                        · tactic =>
                                            have hsetEq :
                                                olit2.set dst.toNat
                                                    ((n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt
                                                        <<< 1#32) |||
                                                      (pairs[k.toNat]'hkP &&& 1#32)) =
                                                  olit2.set dst.toNat newOl := by
                                              rw [hvGet, hlitGet]
                                            refine ⟨olit2.set dst.toNat newOl,
                                              by simpa [hk1] using
                                                (show k.toNat + 1 ≤ 2 * wHi.toNat by omega),
                                              by simp [hoLen2], ?_, ?_, ?_⟩
                                            · intro t ht htw
                                              rw [show (k + 1).toNat = k.toNat + 1 from hk1] at ht
                                              by_cases htk : t = k.toNat
                                              · subst htk
                                                rw [hdstL htw]
                                                exact ⟨lit, newOl, hplit,
                                                  List.getElem?_set_self (by omega), hmapNew⟩
                                              · obtain ⟨l', ol', hpl', hol', hm'⟩ :=
                                                  hdoneL t (by omega) htw
                                                exact ⟨l', ol', hpl',
                                                  by
                                                    rw [List.getElem?_set_ne (by
                                                      by_cases hkw : k.toNat < wHi.toNat
                                                      · have := hdstL hkw; omega
                                                      · have := hdstR (by omega); omega)]
                                                    exact hol',
                                                  hm'⟩
                                            · intro t ht htw
                                              rw [show (k + 1).toNat = k.toNat + 1 from hk1] at ht
                                              by_cases htk : t = k.toNat
                                              · subst htk
                                                rw [hdstR htw]
                                                exact ⟨lit, newOl, hplit,
                                                  List.getElem?_set_self (by omega), hmapNew⟩
                                              · obtain ⟨r', ol', hpr', hol', hm'⟩ :=
                                                  hdoneR t (by omega) htw
                                                exact ⟨r', ol', hpr',
                                                  by
                                                    rw [List.getElem?_set_ne (by
                                                      by_cases hkw : k.toNat < wHi.toNat
                                                      · have := hdstL hkw; omega
                                                      · have := hdstR (by omega); omega)]
                                                    exact hol',
                                                  hm'⟩
                                            · rw [← hsetEq]
                                              framecalc
                                    · intro J3 hJ3
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact ⟨fun h => by exfalso; bv_omega,
                                              fun _ => by bv_omega⟩
                                        · tactic =>
                                            exact ⟨fun _ => by bv_omega,
                                              fun h => by exfalso; bv_omega⟩
                          · tactic =>
                              have hkEq : k.toNat = 2 * wHi.toNat := by bv_omega
                              refine hQ true sL olit2 ml2 hsEq hstrL hoLen2 ?_ ?_
                              · intro _
                                refine ⟨fun t ht => hdoneL t (by omega) ht, fun t ht => ?_⟩
                                have h1 := hdoneR (wHi.toNat + t) (by omega) (by omega)
                                rwa [show 2 * wLo.toNat + (wHi.toNat + t) =
                                  2 * wLo.toNat + wHi.toNat + t by omega] at h1
                              · rw [cecCtxMem_eq_At]
                                framecalc))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
