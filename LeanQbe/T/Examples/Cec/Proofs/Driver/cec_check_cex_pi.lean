/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_cex_pi
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_eval_orig_cex
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_check_cex_pi` (`Proofs.Driver.cec_check_cex_pi`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Bitblast.Ref

/-- WP soundness proof for `cec_check_cex_pi`. -/
public theorem cec_check_cex_pi_wp (Γ : Env)
    (hHint : ∀ xs m Q X, cecHintU32Spec xs m Q X →
      Γ "cec_hint_u32" [i64] [.bool, i32] xs m Q X)
    (hEval : ∀ xs m Q X, cecEvalOrigCexSpec xs m Q X →
      Γ "cec_eval_orig_cex" [i64, i32, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, cecCheckCexPiSpec xs m Q X →
      Func.wp Γ cec_check_cex_pi_body xs m Q X := by
  rintro ⟨cxPtr, opLen, ⟨⟩⟩ m Q X
    ⟨s, origW, outW, l2n, hintsBs, orig, outs, R, hOrigInv, hOutInv, hl2nLen, hstr0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false s l2n m rfl rfl hstr0 hm (fun h => by cases h) (fun _ => rfl)
    · ftactic =>
        exact hQ false s l2n m rfl rfl hstr0 hm (fun h => by cases h) (fun _ => rfl)
    · ftactic =>
        have hopGe4 : 4 ≤ opLen.toNat := by bv_omega
        apply wp_call_of_spec
        apply hHint
        unfold vals Arg.val; dsimp only
        refine ⟨s, hintsBs, array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n ⋆ R,
          hstr0.1, hstr0.2.2, by framecalc using hm, ?_⟩
        by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
            4 ≤ s.hints_end.toNat - s.hints_pos.toNat
        · simp only [hrem]
          intro m1 hm1
          let nWords : BitVec 32 :=
            (rd32At hintsBs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec
          let s1 : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
          have hp4Lt : s.hints_pos.toNat + 4 < 2 ^ 64 := by
            have := s.hints_end.isLt; omega
          have hp4 : s1.hints_pos.toNat = s.hints_pos.toNat + 4 := by
            change (s.hints_pos + 4#64).toNat = _
            rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt hp4Lt]
          have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs := by
            dsimp only [s1]
            have hadd : (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4 := hp4
            exact ⟨by rw [hadd]; have := hstr0.1; omega,
              by have := hrem.2; rw [hadd]; omega, hstr0.2.2⟩
          rw [cecCtxMem_eq_At] at hm1
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hQ false s1 l2n m1 rfl rfl hstr1 ?_ (fun h => by cases h) (fun _ => rfl)
                rw [cecCtxMem_eq_At]; framecalc using hm1
            · ftactic =>
                refine hQ false s1 l2n m1 rfl rfl hstr1 ?_ (fun h => by cases h) (fun _ => rfl)
                rw [cecCtxMem_eq_At]; framecalc using hm1
            · ftactic =>
                have hnwEq : nWords = (opLen - 4#32) >>> 2 := by assumption
                have hnwLt : nWords.toNat < 2 ^ 30 := by
                  simp only [hnwEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  have := (opLen - 4#32).isLt
                  omega
                have hbl : (BitVec.setWidth 64 nWords * 4#64).toNat = 4 * nWords.toNat :=
                  bv32_setWidth64_mul4_toNat nWords
                have hleEnd : s1.hints_pos.toNat ≤ s1.hints_end.toNat := hstr1.2.1
                have hblLe : 4 * nWords.toNat ≤ s1.hints_end.toNat - s1.hints_pos.toNat := by
                  have hnot :
                      ¬ (2 ^ 64 - (s.hints_pos.toNat + 4) % 2 ^ 64 + s.hints_end.toNat) % 2 ^ 64 <
                        (rd32At hintsBs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec.toNat
                          % 2 ^ 64 * (4#64 : BitVec 64).toNat % 2 ^ 64 := by assumption
                  change ¬ _ < nWords.toNat % 2 ^ 64 * 4 % 2 ^ 64 at hnot
                  have hp4m : (s.hints_pos.toNat + 4) % 2 ^ 64 = s1.hints_pos.toNat := by
                    rw [hp4, Nat.mod_eq_of_lt (by omega)]
                  have hnm : nWords.toNat % 2 ^ 64 = nWords.toNat := Nat.mod_eq_of_lt (by omega)
                  have hm4 : nWords.toNat * 4 % 2 ^ 64 = 4 * nWords.toNat := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hp4m, hnm, hm4] at hnot
                  have hsum : 2 ^ 64 - s1.hints_pos.toNat + s1.hints_end.toNat =
                      2 ^ 64 + (s1.hints_end.toNat - s1.hints_pos.toNat) := by omega
                  rw [hsum, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by have := s1.hints_end.isLt; omega)] at hnot
                  omega
                let bitsPtr := s1.hints_pos
                let s2 : CecCtxState :=
                  { s1 with hints_pos := (bitsPtr + BitVec.setWidth 64 nWords * 4#64) }
                have hbp : bitsPtr.toNat + 4 * nWords.toNat ≤ s1.hints_end.toNat := by
                  dsimp only [bitsPtr]; omega
                have hbpLt : bitsPtr.toNat + 4 * nWords.toNat < 2 ^ 64 := by
                  have := s1.hints_end.isLt; omega
                have hs2Pos : s2.hints_pos.toNat = bitsPtr.toNat + 4 * nWords.toNat := by
                  change (bitsPtr + BitVec.setWidth 64 nWords * 4#64).toNat = _
                  rw [BitVec.toNat_add, hbl, Nat.mod_eq_of_lt hbpLt]
                have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs :=
                  ⟨by change s1.hints_ptr.toNat ≤ _; rw [hs2Pos]; dsimp only [bitsPtr]
                      have := hstr1.1; omega,
                   by change _ ≤ s1.hints_end.toNat; rw [hs2Pos]; omega, hstr1.2.2⟩
                let off := bitsPtr.toNat - s1.hints_ptr.toNat
                let len := 4 * nWords.toNat
                have hoffLen : off + len ≤ hintsBs.length := by
                  have := hstr1.1; have := hstr1.2.2; omega
                have hptrOff : bitsPtr = s1.hints_ptr + BitVec.ofNat 64 off :=
                  (ptr_add_sub_cancel_toNat hstr1.1).symm
                let piBs := (hintsBs.drop off).take len
                have hpiLen : 4 * nWords.toNat ≤ piBs.length := by
                  simp [piBs, List.length_take, List.length_drop]; omega
                have hs2Eq : { s with hints_pos := s2.hints_pos } = s2 := rfl
                have hslice := bytesMem_slice s1.hints_ptr hintsBs hoffLen
                rw [← hptrOff] at hslice
                let Rrem := bytesMem s1.hints_ptr (hintsBs.take off) ⋆
                  bytesMem (s1.hints_ptr + BitVec.ofNat 64 (off + len))
                    (hintsBs.drop (off + len)) ⋆ R
                have hgoalEq :
                    (cecCtxMem cxPtr s2 ⋆ array64 s2.orig_aig origW ⋆
                      array64 s2.out_pairs outW ⋆ array (t := i32) s2.local_to_node l2n ⋆
                      bytesMem bitsPtr piBs ⋆ Rrem) =
                    (cecCtxMem cxPtr s2 ⋆ array64 s2.orig_aig origW ⋆
                      array64 s2.out_pairs outW ⋆ array (t := i32) s2.local_to_node l2n ⋆
                      bytesMem s1.hints_ptr hintsBs ⋆ R) := by
                  dsimp only [Rrem]; rw [hslice]; ac_rfl
                apply wp_call_of_spec
                apply hEval
                unfold vals Arg.val; dsimp only
                refine ⟨s2, origW, outW, l2n, piBs, orig, outs, Rrem,
                  hOrigInv, hOutInv, hl2nLen, hpiLen, ?_, ?_⟩
                · dsimp only [Arg.val]
                  rw [hgoalEq, cecCtxMem_eq_At, ← toCecCtx_set_hints_pos]
                  framecalc
                · rintro ok2 l2n' m3 hl2n' hm3 hNonEq
                  dsimp only [Arg.val] at hm3
                  have hm3' : (cecCtxMem cxPtr s2 ⋆ array64 s2.orig_aig origW ⋆
                      array64 s2.out_pairs outW ⋆ array (t := i32) s2.local_to_node l2n' ⋆
                      bytesMem s1.hints_ptr hintsBs ⋆ R) m3 := by
                    dsimp only [Rrem] at hm3
                    rw [hslice]; framecalc using hm3
                  clear hm3
                  rw [cecCtxMem_eq_At] at hm3'
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        let s3 : CecCtxState := { s2 with cex_found := 1#32 }
                        have hstr3 : StreamReadable s3.hints_ptr s3.hints_pos
                            s3.hints_end hintsBs := hstr2
                        refine hQ true s3 l2n' _ hl2n' rfl hstr3 ?_
                          (fun _ => ⟨hopGe4, rfl, hNonEq (by assumption)⟩)
                          (fun h => by cases h)
                        rw [cecCtxMem_eq_At, ← toCecCtx_set_cex_found]
                        framecalc
                    · ftactic =>
                        rw [← cecCtxMem_eq_At] at hm3'
                        exact hQ false s2 l2n' m3 hl2n' hs2Eq hstr2 hm3'
                          (fun h => by cases h) (fun _ => rfl)
        · simp only [hrem, ↓reduceIte]
          sym =>
            fsteps
            ftactic =>
              exact hQ false s l2n m rfl rfl hstr0 hm (fun h => by cases h) (fun _ => rfl)

end LeanQbe.T.Examples.Cec.Proofs.Driver