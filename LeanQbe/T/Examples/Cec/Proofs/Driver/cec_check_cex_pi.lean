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

private theorem ccp_op_ge4 {opLen : BitVec 32} (h : ¬ opLen.toNat < (4#32 : BitVec 32).toNat) :
    4 ≤ opLen.toNat := Nat.le_of_not_lt h

private theorem ccp_step4_stream {s : CecCtxState} {hintsBs : List UInt8}
    (hstr0 : StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs)
    (hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat) :
    (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4 ∧
    StreamReadable s.hints_ptr (s.hints_pos + 4#64) s.hints_end hintsBs := by
  have heLt := s.hints_end.isLt
  have hp4Lt : s.hints_pos.toNat + 4 < 2 ^ 64 := by omega
  have hp4 : (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hp4Lt]
  have h1 := hstr0.1
  exact ⟨hp4, ⟨by omega, by omega, hstr0.2.2⟩⟩

private theorem ccp_nwords_arith {hptr hpos hend nWords hintsLen : Nat}
    (h1 : hptr ≤ hpos + 4) (hleEnd : hpos + 4 ≤ hend) (hlen : hend = hptr + hintsLen)
    (heLt : hend < 2 ^ 64) (hnwLt : nWords < 2 ^ 30)
    (hnot : ¬ (2 ^ 64 - (hpos + 4) % 2 ^ 64 + hend) % 2 ^ 64 <
      nWords % 2 ^ 64 * 4 % 2 ^ 64) :
    hpos + 4 + 4 * nWords < 2 ^ 64 ∧
    hptr ≤ hpos + 4 + 4 * nWords ∧
    hpos + 4 + 4 * nWords ≤ hend ∧
    (hpos + 4 - hptr) + 4 * nWords ≤ hintsLen ∧
    4 * nWords ≤ min (4 * nWords) (hintsLen - (hpos + 4 - hptr)) := by
  have hlt1 : hpos + 4 < 2 ^ 64 := by omega
  have hlt2 : nWords < 2 ^ 64 := by omega
  have hlt3 : nWords * 4 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3] at hnot
  have hsum : 2 ^ 64 - (hpos + 4) + hend = 2 ^ 64 + (hend - (hpos + 4)) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hnot
  omega

private theorem ccp_nwords_facts {s : CecCtxState} {opLen nWords : BitVec 32}
    {hintsBs : List UInt8}
    (hp4 : (s.hints_pos + 4#64).toNat = s.hints_pos.toNat + 4)
    (hstr1 : StreamReadable s.hints_ptr (s.hints_pos + 4#64) s.hints_end hintsBs)
    (hnwEq : nWords = (opLen - 4#32) >>> 2)
    (hnot : ¬ (2 ^ 64 - (s.hints_pos.toNat + 4) % 2 ^ 64 + s.hints_end.toNat) % 2 ^ 64 <
      nWords.toNat % 2 ^ 64 * (4#64 : BitVec 64).toNat % 2 ^ 64) :
    StreamReadable s.hints_ptr ((s.hints_pos + 4#64) + BitVec.setWidth 64 nWords * 4#64)
      s.hints_end hintsBs ∧
    ((s.hints_pos + 4#64).toNat - s.hints_ptr.toNat) + 4 * nWords.toNat ≤ hintsBs.length ∧
    4 * nWords.toNat ≤ ((hintsBs.drop ((s.hints_pos + 4#64).toNat - s.hints_ptr.toNat)).take
      (4 * nWords.toNat)).length := by
  have hnwLt : nWords.toNat < 2 ^ 30 := by
    rw [hnwEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (opLen - 4#32).isLt
  have hbl : (BitVec.setWidth 64 nWords * 4#64).toNat = 4 * nWords.toNat :=
    bv32_setWidth64_mul4_toNat nWords
  have ⟨hlt64, hgePtr, hleEnd, hoffLen, hmin⟩ :=
    ccp_nwords_arith (hp4 ▸ hstr1.1) (hp4 ▸ hstr1.2.1) hstr1.2.2 s.hints_end.isLt hnwLt hnot
  have hs2Pos : ((s.hints_pos + 4#64) + BitVec.setWidth 64 nWords * 4#64).toNat =
      s.hints_pos.toNat + 4 + 4 * nWords.toNat := by
    rw [BitVec.toNat_add, hp4, hbl, Nat.mod_eq_of_lt hlt64]
  refine ⟨⟨hs2Pos.symm ▸ hgePtr, hs2Pos.symm ▸ hleEnd, hstr1.2.2⟩, hp4.symm ▸ hoffLen, ?_⟩
  rw [List.length_take, List.length_drop, hp4]
  exact hmin

private theorem ccp_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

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
        have hopGe4 : 4 ≤ opLen.toNat := ccp_op_ge4 ‹_›
        apply wp_call_of_spec
        apply hHint
        unfold vals Arg.val; dsimp only
        refine ⟨s, hintsBs, array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n ⋆ R,
          hstr0.1, hstr0.2.2, ccp_sep_of_eq hm (by ac_rfl), ?_⟩
        by_cases hrem : s.hints_pos.toNat ≤ s.hints_end.toNat ∧
            4 ≤ s.hints_end.toNat - s.hints_pos.toNat
        · simp only [hrem]
          intro m1 hm1
          let nWords : BitVec 32 :=
            (rd32At hintsBs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec
          let s1 : CecCtxState := { s with hints_pos := s.hints_pos + 4#64 }
          have ⟨hp4, hstr1⟩ := ccp_step4_stream hstr0 hrem
          rw [cecCtxMem_eq_At] at hm1
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hQ false s1 l2n m1 rfl rfl hstr1 ?_ (fun h => by cases h) (fun _ => rfl)
                rw [cecCtxMem_eq_At]; exact ccp_sep_of_eq hm1 (by ac_rfl)
            · ftactic =>
                refine hQ false s1 l2n m1 rfl rfl hstr1 ?_ (fun h => by cases h) (fun _ => rfl)
                rw [cecCtxMem_eq_At]; exact ccp_sep_of_eq hm1 (by ac_rfl)
            · ftactic =>
                have hnwEq : nWords = (opLen - 4#32) >>> 2 := by assumption
                have ⟨hstr2, hoffLen, hpiLen⟩ := ccp_nwords_facts hp4 hstr1 hnwEq (by assumption)
                let bitsPtr := s1.hints_pos
                let s2 : CecCtxState :=
                  { s1 with hints_pos := (bitsPtr + BitVec.setWidth 64 nWords * 4#64) }
                let off := bitsPtr.toNat - s1.hints_ptr.toNat
                let len := 4 * nWords.toNat
                have hptrOff : bitsPtr = s1.hints_ptr + BitVec.ofNat 64 off :=
                  (ptr_add_sub_cancel_toNat hstr1.1).symm
                let piBs := (hintsBs.drop off).take len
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
                  dsimp only [Rrem, piBs, off, len]; rw [hslice]; ac_rfl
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
                    dsimp only [Rrem, piBs, off, len, bitsPtr, s1] at hm3 ⊢
                    rw [hslice]
                    exact ccp_sep_of_eq hm3 (by dsimp only [piBs, off, len, bitsPtr, s1]; ac_rfl)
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
                        exact ccp_sep_of_eq ‹_› (by ac_rfl)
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