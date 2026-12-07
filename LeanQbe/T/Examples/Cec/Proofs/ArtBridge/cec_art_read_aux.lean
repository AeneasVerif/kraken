/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux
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
# FrameCalc WP Proof of `cec_art_read_aux` (`Proofs.ArtBridge.cec_art_read_aux`)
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

private theorem list_take_set_ge {α : Type _} (xs : List α) {n i : Nat} (v : α)
    (hle : n ≤ i) : (xs.set i v).take n = xs.take n := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
      List.getElem?_set_ne (by omega)]
  · simp [List.getElem?_take, hk]

/-- WP soundness proof for `cec_art_read_aux` against `cecArtReadAuxSpec`. -/
public theorem cec_art_read_aux_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecArtReadAuxSpec xs m Q X → Func.wp Γ cec_art_read_aux_body xs m Q X := by
  rintro ⟨cxPtr, aigPtr, nAux, nv, ⟨⟩⟩ m Q X
    ⟨s, aig, hintsBs, R, hstr, haLen, haigBd, hm, hQ⟩
  have haigFit : 8 * aig.length ≤ 2 ^ 64 := by omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_art_read_aux_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32, i32, .bool, i32, i32])
        (fun (nvL, i, _ok, _r0, _r1, ()) ml =>
          ∃ (sL : CecCtxState) (aigL : List (BitVec 64)),
            i.toNat ≤ nAux.toNat ∧
            nvL.toNat = nv.toNat + i.toNat ∧
            sL = { s with hints_pos := sL.hints_pos } ∧
            StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
            aigL.length = aig.length ∧
            aigL.take nv.toNat = aig.take nv.toNat ∧
            (∀ k, k < i.toNat →
              let g := decodeGate64 (aigL[nv.toNat + k]?.getD 0#64)
              (g.1 >>> 1).toNat < nv.toNat + k ∧
              (g.2 >>> 1).toNat < nv.toNat + k) ∧
            (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
              array64 aigPtr aigL ⋆
              bytesMem s.hints_ptr hintsBs ⋆ R) ml)
        (fun (_nvL, i, _ok, _r0, _r1, ()) _ => nAux.toNat - i.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨s, aig, by simp, by simp, rfl, hstr, rfl, rfl,
                fun _ hk => absurd hk (by simp), ?_⟩
              framecalc)
        (fun J (nvL, i, _ok, _r0, _r1, ()) ml
            ⟨sL, aigL, hiLe, hnvEq, hsEq, hstrL, haLenL, hpre, hdone, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hiLt : i.toNat < nAux.toNat := by bv_omega
                apply wp_call_of_spec; apply hHint
                dsimp only [vals, Arg.val]
                have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                refine ⟨sL, hintsBs, array64 aigPtr aigL ⋆ R,
                  hstrL.1, hstrL.2.2, ?_, ?_⟩
                · rw [cecCtxMem_eq_At, hptrEq]
                  framecalc using hml
                · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                      4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                  · simp only [hrem]
                    intro m1 hm1
                    generalize hr0Def :
                      (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = r0
                    let s1 : CecCtxState := { sL with hints_pos := sL.hints_pos + 4#64 }
                    have hs1Eq : s1 = { s with hints_pos := s1.hints_pos } := by
                      dsimp only [s1]; rw [hsEq]
                    have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs :=
                      streamReadable_advance hstrL hrem.2
                    rw [cecCtxMem_eq_At, hptrEq] at hm1
                    sym =>
                      fsteps
                      · tactic =>
                          refine hQ false 0#32 s1 aigL m1 hs1Eq hstr1 haLenL
                            (fun h => by cases h) ?_
                          rw [cecCtxMem_eq_At]
                          framecalc
                      · tactic =>
                          have hr0Bd : r0.toNat / 2 < nvL.toNat := by
                            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                              Nat.pow_one] at *; bv_omega
                          apply wp_call_of_spec; apply hHint
                          dsimp only [vals, Arg.val]
                          have hptr1Eq : s1.hints_ptr = s.hints_ptr := by rw [hs1Eq]
                          refine ⟨s1, hintsBs, array64 aigPtr aigL ⋆ R,
                            hstr1.1, hstr1.2.2, ?_, ?_⟩
                          · rw [cecCtxMem_eq_At, hptr1Eq]
                            framecalc
                          · by_cases hrem1 : s1.hints_pos.toNat ≤ s1.hints_end.toNat ∧
                                4 ≤ s1.hints_end.toNat - s1.hints_pos.toNat
                            · simp only [hrem1]
                              intro m2 hm2
                              generalize hr1Def :
                                (rd32At hintsBs
                                  (s1.hints_pos.toNat - s1.hints_ptr.toNat)).toBitVec = r1
                              let s2 : CecCtxState := { s1 with hints_pos := s1.hints_pos + 4#64 }
                              have hs2Eq : s2 = { s with hints_pos := s2.hints_pos } := by
                                dsimp only [s2]; rw [hs1Eq]
                              have hstr2 :
                                  StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs :=
                                streamReadable_advance hstr1 hrem1.2
                              rw [cecCtxMem_eq_At, hptr1Eq] at hm2
                              sym =>
                                fsteps
                                · tactic =>
                                    refine hQ false 0#32 s2 aigL m2 hs2Eq hstr2 haLenL
                                      (fun h => by cases h) ?_
                                    rw [cecCtxMem_eq_At]
                                    framecalc
                                · tactic =>
                                    have hnvLt : nvL.toNat < aigL.length := by omega
                                    bv_omega
                                · tactic =>
                                    have hr1Bd : r1.toNat / 2 < nvL.toNat := by
                                      simp only [BitVec.toNat_ushiftRight,
                                        Nat.shiftRight_eq_div_pow, Nat.pow_one] at *; bv_omega
                                    have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
                                    have hnv1 : (nvL + 1#32).toNat = nv.toNat + (i.toNat + 1) := by
                                      bv_omega
                                    have hnvLt : nvL.toNat < aigL.length := by omega
                                    let w := r0.zeroExtend 64 ||| (r1.zeroExtend 64 <<< 32#64)
                                    have hwDec : decodeGate64 w =
                                        (UInt32.ofBitVec r0, UInt32.ofBitVec r1) := by
                                      dsimp only [w]
                                      rw [bv64_pack_gate_eq_encodeGate64, decodeGate64_encodeGate64]
                                    refine ⟨s2, aigL.set nvL.toNat w,
                                      by simpa [hi1] using (show i.toNat + 1 ≤ nAux.toNat by omega),
                                      by simpa [hi1] using hnv1, hs2Eq, hstr2,
                                      by simp [haLenL], ?_, ?_, ?_⟩
                                    · rw [list_take_set_ge aigL w (by omega)]
                                      exact hpre
                                    · intro k hk
                                      rw [show (i + 1).toNat = i.toNat + 1 from hi1] at hk
                                      by_cases hki : k = i.toNat
                                      · subst hki
                                        rw [← hnvEq, List.getElem?_set_self hnvLt,
                                          Option.getD_some, hwDec]
                                        dsimp only
                                        rw [u32_ofBitVec_lsr1_toNat, u32_ofBitVec_lsr1_toNat]
                                        exact ⟨by omega, by omega⟩
                                      · rw [List.getElem?_set_ne (by omega)]
                                        exact hdone k (by omega)
                                    · clear hr0Def hr1Def
                                      subst_vars
                                      framecalc
                            · simp only [hrem1, ↓reduceIte]
                              sym =>
                                fsteps
                                tactic =>
                                  refine hQ false 0#32 s1 aigL m1 hs1Eq hstr1 haLenL
                                    (fun h => by cases h) ?_
                                  rw [cecCtxMem_eq_At]
                                  framecalc
                  · simp only [hrem, ↓reduceIte]
                    sym =>
                      fsteps
                      tactic =>
                        refine hQ false 0#32 sL aigL ml hsEq hstrL haLenL
                          (fun h => by cases h) ?_
                        rw [cecCtxMem_eq_At]
                        framecalc using hml
            · tactic =>
                have hiEq : i.toNat = nAux.toNat := by bv_omega
                refine hQ true nvL sL aigL ml hsEq hstrL haLenL
                  (fun _ => ⟨by omega, hpre, fun k hk => hdone k (by omega)⟩) ?_
                rw [cecCtxMem_eq_At]
                framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
