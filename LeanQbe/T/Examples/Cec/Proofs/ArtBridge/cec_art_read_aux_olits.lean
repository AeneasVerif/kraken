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
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `cec_art_read_aux_olits` (`Proofs.ArtBridge.cec_art_read_aux_olits`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

private theorem bv32_two_mul_le128 {x : BitVec 32} (h : x.toNat ≤ 128) :
    (2#32 * x).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_add1_lt_le256 {j n : Nat} {jb : BitVec 32}
    (hj : jb.toNat = j) (hjn : j < n) (hn : n ≤ 256) :
    (jb + 1#32).toNat = j + 1 := by
  rw [BitVec.toNat_add, hj, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem olits_fit_u64 {n cap : Nat} (h1 : n = cap) (h2 : cap < 2 ^ 32) :
    4 * n ≤ 2 ^ 64 := by omega

private theorem olits_fit_256 {n m : Nat} (h1 : n = 2 * m) (h2 : m ≤ 128) :
    4 * n ≤ 2 ^ 64 := by omega

private theorem olits_dst1_hi {j wLo wHi : BitVec 32} (hw : wLo.toNat + wHi.toNat ≤ 128)
    (hj : j.toNat < 2 * wLo.toNat) :
    (j + wHi).toNat < 2 * (wLo.toNat + wHi.toNat) := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem olits_dst1_lo {j wLo wHi : Nat} (hj : j < 2 * wLo) :
    j < 2 * (wLo + wHi) := by omega

private theorem olits_dst2_hi {k wLo wHi : BitVec 32} (hw : wLo.toNat + wHi.toNat ≤ 128)
    (hk : k.toNat < 2 * wHi.toNat) (hge : wHi.toNat ≤ k.toNat) :
    (k.toNat < wHi.toNat → (2#32 * wLo + k).toNat = wLo.toNat + k.toNat) ∧
    (wHi.toNat ≤ k.toNat → (2#32 * wLo + k).toNat = 2 * wLo.toNat + k.toNat) := by
  refine ⟨fun h => absurd h (Nat.not_lt.mpr hge), fun _ => ?_⟩
  rw [BitVec.toNat_add, bv32_two_mul_le128 (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem olits_dst2_lo {k wLo wHi : BitVec 32} (hw : wLo.toNat + wHi.toNat ≤ 128)
    (_hk : k.toNat < 2 * wHi.toNat) (hlt : ¬ wHi.toNat ≤ k.toNat) :
    (k.toNat < wHi.toNat → (wLo + k).toNat = wLo.toNat + k.toNat) ∧
    (wHi.toNat ≤ k.toNat → (wLo + k).toNat = 2 * wLo.toNat + k.toNat) := by
  refine ⟨fun _ => ?_, fun h => absurd h hlt⟩
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem olits_dst2_lt {dst k wLo wHi : Nat} (hk : k < 2 * wHi)
    (hdL : k < wHi → dst = wLo + k) (hdR : wHi ≤ k → dst = 2 * wLo + k) :
    dst < 2 * (wLo + wHi) := by
  by_cases hkw : k < wHi
  · rw [hdL hkw]; omega
  · rw [hdR (Nat.le_of_not_lt hkw)]; omega

private theorem olits_doneL_step {pairs olit2 : List (BitVec 32)} {n2l : List (BitVec 32)}
    {wLo wHi k dst : Nat} {lit newOl : BitVec 32}
    (hoLen : olit2.length = 2 * (wLo + wHi)) (hkLt : k < 2 * wHi)
    (hplit : pairs[k]? = some lit)
    (hmapNew : CutLitMapped (n2lFun n2l) (UInt32.ofBitVec lit) (UInt32.ofBitVec newOl))
    (hdL : k < wHi → dst = wLo + k) (hdR : wHi ≤ k → dst = 2 * wLo + k)
    (hdoneL : ∀ t < k, t < wHi → ∃ l ol, pairs[t]? = some l ∧ olit2[wLo + t]? = some ol ∧
      CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) :
    ∀ t < k + 1, t < wHi →
      ∃ l ol, pairs[t]? = some l ∧ (olit2.set dst newOl)[wLo + t]? = some ol ∧
        CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol) := by
  intro t ht htw
  by_cases htk : t = k
  · subst htk
    rw [hdL htw]
    exact ⟨lit, newOl, hplit, List.getElem?_set_self (by omega), hmapNew⟩
  · obtain ⟨l', ol', hpl', hol', hm'⟩ := hdoneL t (by omega) htw
    refine ⟨l', ol', hpl', ?_, hm'⟩
    rw [List.getElem?_set_ne]
    · exact hol'
    · by_cases hkw : k < wHi
      · rw [hdL hkw]; omega
      · rw [hdR (Nat.le_of_not_lt hkw)]; omega

private theorem olits_doneR_step {pairs olit2 : List (BitVec 32)} {n2l : List (BitVec 32)}
    {wLo wHi k dst : Nat} {lit newOl : BitVec 32}
    (hoLen : olit2.length = 2 * (wLo + wHi)) (hkLt : k < 2 * wHi)
    (hplit : pairs[k]? = some lit)
    (hmapNew : CutLitMapped (n2lFun n2l) (UInt32.ofBitVec lit) (UInt32.ofBitVec newOl))
    (hdL : k < wHi → dst = wLo + k) (hdR : wHi ≤ k → dst = 2 * wLo + k)
    (hdoneR : ∀ t < k, wHi ≤ t → ∃ r ol, pairs[t]? = some r ∧ olit2[2 * wLo + t]? = some ol ∧
      CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol)) :
    ∀ t < k + 1, wHi ≤ t →
      ∃ r ol, pairs[t]? = some r ∧ (olit2.set dst newOl)[2 * wLo + t]? = some ol ∧
        CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol) := by
  intro t ht htw
  by_cases htk : t = k
  · subst htk
    rw [hdR htw]
    exact ⟨lit, newOl, hplit, List.getElem?_set_self (by omega), hmapNew⟩
  · obtain ⟨r', ol', hpr', hol', hm'⟩ := hdoneR t (by omega) htw
    refine ⟨r', ol', hpr', ?_, hm'⟩
    rw [List.getElem?_set_ne]
    · exact hol'
    · by_cases hkw : k < wHi
      · rw [hdL hkw]; omega
      · rw [hdR (Nat.le_of_not_lt hkw)]; omega

private theorem olits_v_lt_2p31 {v newLen newCap : Nat}
    (h1 : v < newLen) (h2 : newLen ≤ newCap)
    (h3 : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : v < 2 ^ 31 := by
  unfold cecMaxNodesNat cecMaxOutNat at h3; omega

private theorem olits_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private def olitsLoop2Rest (cxPtr : BitVec 64) (sL s : CecCtxState)
    (hintsBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆ bytesMem s.hints_ptr hintsBs ⋆ R

/-- WP soundness proof for `cec_art_read_aux_olits` against `cecArtReadAuxOlitsSpec`. -/
public theorem cec_art_read_aux_olits_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecArtReadAuxOlitsSpec xs m Q X →
      Func.wp Γ cec_art_read_aux_olits_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, olitPtr, wLo, wHi, nv, ⟨⟩⟩ m Q X
    ⟨s, n2l, pairs, olit, hintsBs, R, hwTot, hwHi1, hpLen, hoLen, hn2lLen, hnewLe, hcapBd,
      hpairsBd, hn2lBd, hstr, hm, hQ⟩
  have hwMax : wLo.toNat + wHi.toNat ≤ 128 := hwTot
  have hn2lFit : 4 * n2l.length ≤ 2 ^ 64 := olits_fit_u64 hn2lLen s.new_cap.isLt
  have hpFit : 4 * pairs.length ≤ 2 ^ 64 :=
    olits_fit_256 hpLen (Nat.le_trans (Nat.le_add_left _ _) hwMax)
  have hoFit : 4 * olit.length ≤ 2 ^ 64 := olits_fit_256 hoLen hwMax
  have hn2wLo : (2#32 * wLo).toNat = 2 * wLo.toNat :=
    bv32_two_mul_le128 (Nat.le_trans (Nat.le_add_right _ _) hwMax)
  have hn2wHi : (2#32 * wHi).toNat = 2 * wHi.toNat :=
    bv32_two_mul_le128 (Nat.le_trans (Nat.le_add_left _ _) hwMax)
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
              exact olits_sep_of_eq hm (by ac_rfl))
        (fun J (j, _ok, _r, ()) ml ⟨sL, olitL, hjLe, hsEq, hstrL, hoLenL, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < 2 * wLo.toNat := hn2wLo ▸ ‹j.toNat < (2#32 * wLo).toNat›
                apply wp_call_of_spec; apply hHint
                dsimp only [vals, Arg.val]
                have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                refine ⟨sL, hintsBs,
                  array (t := i32) s.node_to_local n2l ⋆
                    array (t := i32) pairsPtr pairs ⋆
                    array (t := i32) olitPtr olitL ⋆ R,
                  hstrL.1, hstrL.2.2, ?_, ?_⟩
                · rw [cecCtxMem_eq_At, hptrEq]
                  exact olits_sep_of_eq hml (by ac_rfl)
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
                    rw [cecCtxMem_eq_At] at hm1
                    change (Eq ((toCecCtx s1).toBytes.At cxPtr) ⋆
                      bytesMem sL.hints_ptr hintsBs ⋆ _) m1 at hm1
                    rw [hptrEq] at hm1
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          refine hQ false s1 olitL m1 hs1Eq hstr1 hoLenL
                            (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          exact olits_sep_of_eq hm1 (by ac_rfl)
                      · tactic =>
                          have hrBd : r.toNat / 2 < nv.toNat :=
                            bv32_lsr1_toNat r ▸ Nat.lt_of_not_le ‹¬ nv.toNat ≤ (r >>> 1#32).toNat›
                          have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
                            bv32_add1_lt_le256 rfl hjLt
                              (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right _ _) hwMax))
                          refine wp_join_state_pure (ts := [i32])
                            (proj := fun dst : BitVec 32 => (dst, ()))
                            (Inv := fun dst => dst.toNat < olitL.length) ?_ ?_
                          · intro J2 dst hdst
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps
                              · tactic =>
                                  rw [show (j + 1).toNat = j.toNat + 1 from hj1]
                                  exact Nat.sub_succ_lt_self (2 * wLo.toNat) j.toNat hjLt
                              · tactic =>
                                  refine ⟨s1, olitL.set dst.toNat r,
                                    by rw [show (j + 1).toNat = j.toNat + 1 from hj1]
                                       exact Nat.succ_le_of_lt hjLt,
                                    hs1Eq, hstr1, by simp [hoLenL], ?_⟩
                                  clear hrDef
                                  subst_vars
                                  exact olits_sep_of_eq ‹_› (by ac_rfl)
                          · intro J2 hJ2
                            sym =>
                              fsteps
                              · tactic => rw [hoLenL]; exact olits_dst1_hi hwMax hjLt
                              · tactic => rw [hoLenL]; exact olits_dst1_lo hjLt
                  · simp only [hrem, ↓reduceIte]
                    sym =>
                      fsteps
                      tactic =>
                        refine hQ false sL olitL ml hsEq hstrL hoLenL
                          (fun h => by cases h) ?_
                        rw [cecCtxMem_eq_At]
                        exact olits_sep_of_eq hml (by ac_rfl)
            · tactic =>
                have hml2_0 : (array (t := i32) s.node_to_local n2l ⋆
                    array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olitL ⋆
                    olitsLoop2Rest cxPtr sL s hintsBs R) ml := by
                  unfold olitsLoop2Rest; exact olits_sep_of_eq hml (by ac_rfl)
                clear hml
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
                        (array (t := i32) s.node_to_local n2l ⋆
                          array (t := i32) pairsPtr pairs ⋆
                          array (t := i32) olitPtr olit2 ⋆
                          olitsLoop2Rest cxPtr sL s hintsBs R) ml2)
                      (fun (k, ()) _ => 2 * wHi.toNat - k.toNat)
                      (fun J2 hJ2 => by
                        sym =>
                          fsteps
                          tactic =>
                            refine ⟨olitL, Nat.zero_le _, hoLenL,
                              fun _ hk => absurd hk (Nat.not_lt_zero _),
                              fun _ hk => absurd hk (Nat.not_lt_zero _), hml2_0⟩)
                      (fun J2 (k, ()) ml2 ⟨olit2, hkLe, hoLen2, hdoneL, hdoneR, hml2⟩ ih2 => by
                        sym =>
                          fsteps
                          · tactic =>
                              have hkLt : k.toNat < 2 * wHi.toNat :=
                                hn2wHi ▸ ‹k.toNat < (2#32 * wHi).toNat›
                              have hkP : k.toNat < pairs.length := hpLen.symm ▸ hkLt
                              obtain ⟨lit, hplit, hlitBd⟩ := hpairsBd k.toNat hkLt
                              have hlitGet : pairs[k.toNat]'hkP = lit :=
                                Option.some.inj (by rw [← List.getElem?_eq_getElem hkP, hplit])
                              have hndLt : (pairs[k.toNat]'hkP >>> 1#32).toNat < n2l.length := by
                                rw [hlitGet, bv32_lsr1_toNat, hn2lLen]
                                exact Nat.lt_of_lt_of_le hlitBd hnewLe
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    refine hQ false sL olit2 ml2 hsEq hstrL hoLen2
                                      (fun h => by cases h) ?_
                                    rw [cecCtxMem_eq_At]
                                    unfold olitsLoop2Rest at hml2
                                    exact olits_sep_of_eq hml2 (by ac_rfl)
                                · tactic =>
                                    let nd := (lit >>> 1#32).toNat
                                    have hndEq : (pairs[k.toNat]'hkP >>> 1#32).toNat = nd := by
                                      rw [hlitGet]
                                    have hndN2l : nd < n2l.length := hndEq ▸ hndLt
                                    let v := n2l[nd]'hndN2l
                                    have hvGet :
                                        n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt = v := by
                                      simp only [v, hndEq]
                                    have hvNe : v ≠ cecNone32 := by
                                      have hne :
                                          n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt ≠
                                            4294967295#32 := by assumption
                                      simpa only [hvGet, cecNone32] using hne
                                    have hvSome : n2l[nd]? = some v :=
                                      List.getElem?_eq_getElem hndN2l
                                    have hndDiv : nd = lit.toNat / 2 := bv32_lsr1_toNat lit
                                    have hvLtNew : v.toNat < s.new_len.toNat :=
                                      hn2lBd nd v (Nat.lt_of_lt_of_le (hndDiv.symm ▸ hlitBd)
                                        hnewLe) hvSome hvNe
                                    have hv31 : v.toNat < 2 ^ 31 :=
                                      olits_v_lt_2p31 hvLtNew hnewLe hcapBd
                                    let newOl := (v <<< 1#32) ||| (lit &&& 1#32)
                                    have hphi : n2lFun n2l (UInt32.ofBitVec lit >>> 1).toNat =
                                        some v.toNat := by
                                      rw [u32_ofBitVec_lsr1_toNat, ← hndDiv]
                                      exact n2lFun_of_some hvSome hvNe
                                    have hmapNew :
                                        CutLitMapped (n2lFun n2l) (UInt32.ofBitVec lit)
                                          (UInt32.ofBitVec newOl) := by
                                      rw [bv32_pack_lit_eq_mapCutLit]
                                      exact mapCutLit_mapped hphi hv31
                                    have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
                                      bv32_add1_lt_le256 rfl hkLt
                                        (Nat.mul_le_mul_left 2
                                          (Nat.le_trans (Nat.le_add_left _ _) hwMax))
                                    refine wp_join_state_pure (ts := [i32])
                                      (proj := fun dst : BitVec 32 => (dst, ()))
                                      (Inv := fun dst =>
                                        (k.toNat < wHi.toNat →
                                          dst.toNat = wLo.toNat + k.toNat) ∧
                                        (wHi.toNat ≤ k.toNat →
                                          dst.toNat = 2 * wLo.toNat + k.toNat)) ?_ ?_
                                    · intro J3 dst ⟨hdstL, hdstR⟩
                                      rw [Blocks.get_here]; dsimp only
                                      have hdstLt : dst.toNat < olit2.length :=
                                        hoLen2.symm ▸ olits_dst2_lt hkLt hdstL hdstR
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                                            exact Nat.sub_succ_lt_self (2 * wHi.toNat) k.toNat hkLt
                                        · tactic =>
                                            have hsetEq :
                                                olit2.set dst.toNat
                                                    ((n2l[(pairs[k.toNat]'hkP >>> 1#32).toNat]'hndLt
                                                        <<< 1#32) |||
                                                      (pairs[k.toNat]'hkP &&& 1#32)) =
                                                  olit2.set dst.toNat newOl := by
                                              rw [hvGet, hlitGet]
                                            refine ⟨olit2.set dst.toNat newOl,
                                              by rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                                                 exact Nat.succ_le_of_lt hkLt,
                                              by simp [hoLen2],
                                              fun t ht => olits_doneL_step hoLen2 hkLt hplit
                                                hmapNew hdstL hdstR hdoneL t
                                                (by rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                                                      at ht; exact ht),
                                              fun t ht => olits_doneR_step hoLen2 hkLt hplit
                                                hmapNew hdstL hdstR hdoneR t
                                                (by rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                                                      at ht; exact ht),
                                              by rw [← hsetEq]; framecalc⟩
                                    · intro J3 hJ3
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact olits_dst2_hi hwMax hkLt ‹wHi.toNat ≤ k.toNat›
                                        · tactic =>
                                            exact olits_dst2_lo hwMax hkLt ‹¬ wHi.toNat ≤ k.toNat›
                          · tactic =>
                              have hkEq : k.toNat = 2 * wHi.toNat :=
                                Nat.le_antisymm hkLe
                                  (Nat.le_of_not_lt (hn2wHi ▸ ‹¬ k.toNat < (2#32 * wHi).toNat›))
                              refine hQ true sL olit2 ml2 hsEq hstrL hoLen2 ?_ ?_
                              · intro _
                                refine ⟨fun t ht => hdoneL t
                                    (hkEq.symm ▸ Nat.lt_of_lt_of_le ht (Nat.le_mul_of_pos_left _
                                      (by decide))) ht, fun t ht => ?_⟩
                                have h1 := hdoneR (wHi.toNat + t)
                                  (hkEq.symm ▸ Nat.two_mul wHi.toNat ▸ Nat.add_lt_add_left ht _)
                                  (Nat.le_add_right _ _)
                                rwa [← Nat.add_assoc] at h1
                              · rw [cecCtxMem_eq_At]
                                unfold olitsLoop2Rest at hml2
                                exact olits_sep_of_eq hml2 (by ac_rfl)))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
