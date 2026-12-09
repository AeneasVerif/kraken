/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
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
# FrameCalc WP Proof of `cec_art_read_pairs` (`Proofs.ArtBridge.cec_art_read_pairs`)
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
open LeanQbe.T.Examples.Cec.Proofs.Driver

private theorem rp_w_bounds {w : BitVec 32} {pLen : Nat}
    (hne0 : ¬ w = 0#32) (hle : ¬ (128#32 : BitVec 32).toNat < w.toNat)
    (hpLen : pLen = 2 * w.toNat) :
    1 ≤ w.toNat ∧ w.toNat ≤ cecMaxArtWidthNat ∧ (2#32 * w).toNat = 2 * w.toNat ∧
      4 * pLen ≤ 2 ^ 64 ∧ 2#32 * w = BitVec.ofNat 32 (2 * w.toNat) := by
  have h1 : 1 ≤ w.toNat := by
    have hnz : w.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
    omega
  have hmax : w.toNat ≤ 128 := Nat.le_of_not_lt hle
  have hn2w : (2#32 * w).toNat = 2 * w.toNat := by
    rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcnt : 2#32 * w = BitVec.ofNat 32 (2 * w.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [hn2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, hmax, hn2w, by omega, hcnt⟩

private theorem rp_bv32_add1_lt {j : BitVec 32} {w : Nat} (hw : w ≤ cecMaxArtWidthNat)
    (hj : j.toNat < 2 * w) : (j + 1).toNat = j.toNat + 1 := by
  have hw128 : w ≤ 128 := hw
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem rp_sub_succ_lt {j n : Nat} (h : j < n) : n - (j + 1) < n - j := by omega
private theorem rp_lt_prev {k j : Nat} (h1 : k < j + 1) (h2 : k ≠ j) : k < j := by omega
private theorem rp_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega

private theorem rp_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-- WP soundness proof for `cec_art_read_pairs` against `cecArtReadPairsSpec`. -/
public theorem cec_art_read_pairs_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecArtReadPairsSpec xs m Q X → Func.wp Γ cec_art_read_pairs_body xs m Q X := by
  rintro ⟨cxPtr, pairsPtr, w, ⟨⟩⟩ m Q X ⟨s, pairs, hintsBs, R, hstr, hpLen, hm, hQ⟩
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_read_pairs_body
  sym =>
    fsteps_nogrp
    · tactic =>
        refine hQ false 0#32 s pairs m rfl hstr rfl (fun h => by cases h) ?_
        rw [cecCtxMem_eq_At]
        exact rp_sep_of_eq hm (by ac_rfl)
    · tactic =>
        refine hQ false 0#32 s pairs m rfl hstr rfl (fun h => by cases h) ?_
        rw [cecCtxMem_eq_At]
        exact rp_sep_of_eq hm (by ac_rfl)
    · tactic =>
        have ⟨hw1, hwMax, hn2w, hpFit, hcnt⟩ :=
          rp_w_bounds ‹¬ w = 0#32› ‹¬ (128#32 : BitVec 32).toNat < w.toNat› hpLen
        refine wp_loop_inv (ts := [i32, .bool, i32])
          (fun (j, _ok, _lit, ()) ml => ∃ (sL : CecCtxState) (pairsL : List (BitVec 32)),
            j.toNat ≤ 2 * w.toNat ∧
            sL = { s with hints_pos := sL.hints_pos } ∧
            StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
            pairsL.length = pairs.length ∧
            (∀ k, k < j.toNat → ∃ l, pairsL[k]? = some l ∧ l.toNat / 2 < s.new_len.toNat) ∧
            (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
              array (t := i32) pairsPtr pairsL ⋆
              bytesMem s.hints_ptr hintsBs ⋆ R) ml)
          (fun (j, _ok, _lit, ()) _ => 2 * w.toNat - j.toNat)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                refine ⟨s, pairs, Nat.zero_le _, rfl, hstr, rfl,
                  fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
                exact rp_sep_of_eq hm (by ac_rfl))
          (fun J (j, _ok, _lit, ()) ml ⟨sL, pairsL, hjLe, hsEq, hstrL, hpLenL, hdone, hml⟩ ih => by
            sym =>
              fsteps
              · tactic =>
                  have hjLt : j.toNat < 2 * w.toNat := hn2w ▸ ‹j.toNat < (2#32 * w).toNat›
                  apply wp_call_of_spec; apply hHint
                  dsimp only [vals, Arg.val]
                  have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                  have hendEq : sL.hints_end = s.hints_end := by rw [hsEq]
                  have hnlEq : sL.new_len = s.new_len := by rw [hsEq]
                  refine ⟨sL, hintsBs, array (t := i32) pairsPtr pairsL ⋆ R,
                    hstrL.1, hstrL.2.2, ?_, ?_⟩
                  · rw [cecCtxMem_eq_At, hptrEq]
                    exact rp_sep_of_eq hml (by ac_rfl)
                  · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                        4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                    · simp only [hrem]
                      intro m1 hm1
                      generalize hlitDef :
                        (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = lit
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
                            refine hQ false 0#32 s1 pairsL m1 hs1Eq hstr1 hpLenL
                              (fun h => by cases h) ?_
                            rw [cecCtxMem_eq_At]
                            exact rp_sep_of_eq hm1 (by ac_rfl)
                        · tactic =>
                            rw [rp_bv32_add1_lt hwMax hjLt]
                            exact rp_sub_succ_lt hjLt
                        · tactic =>
                            have hjP : j.toNat < pairsL.length :=
                              hpLenL.symm ▸ hpLen.symm ▸ hjLt
                            have hlitBd : lit.toNat / 2 < s.new_len.toNat := by
                              have hlt : ¬ sL.new_len.toNat ≤ lit.toNat / 2 ^ (1 : Nat) := by
                                assumption
                              simp only [Nat.pow_one] at hlt
                              rw [hnlEq] at hlt
                              exact Nat.lt_of_not_le hlt
                            have hj1 : (j + 1).toNat = j.toNat + 1 := rp_bv32_add1_lt hwMax hjLt
                            refine ⟨s1, pairsL.set j.toNat lit, hj1 ▸ Nat.succ_le_of_lt hjLt,
                              hs1Eq, hstr1, by simp [hpLenL], ?_, ?_⟩
                            · intro k hk
                              rw [hj1] at hk
                              by_cases hkj : k = j.toNat
                              · subst hkj
                                exact ⟨lit, List.getElem?_set_self hjP, hlitBd⟩
                              · obtain ⟨l', hpl', hbd'⟩ := hdone k (rp_lt_prev hk hkj)
                                exact ⟨l', by rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hpl',
                                  hbd'⟩
                            · clear hlitDef
                              subst_vars
                              framecalc
                    · simp only [hrem, ↓reduceIte]
                      sym =>
                        fsteps
                        tactic =>
                          refine hQ false 0#32 sL pairsL ml hsEq hstrL hpLenL
                            (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          exact rp_sep_of_eq hml (by ac_rfl)
              · tactic =>
                  have hjEq : j.toNat = 2 * w.toNat :=
                    rp_eq_of_le_not_lt hjLe (hn2w ▸ ‹¬ j.toNat < (2#32 * w).toNat›)
                  refine hQ true (2#32 * w) sL pairsL ml hsEq hstrL hpLenL
                    (fun _ => ⟨hw1, hwMax, hcnt, fun k hk => hdone k (hjEq.symm ▸ hk)⟩) ?_
                  rw [cecCtxMem_eq_At]
                  exact rp_sep_of_eq hml (by ac_rfl))

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
