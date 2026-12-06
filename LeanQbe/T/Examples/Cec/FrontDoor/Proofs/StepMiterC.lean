/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterCommon
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `fd_emit_po_pairs` & Latch/Encode Helpers (`Proofs/StepMiterC.lean`)

Proves `fd_emit_po_pairs_wp` and latch-pair / `CEC2` encoding lemmas consumed by
`Proofs/StepMiterD.lean` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem fd_hdr20_slice {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h20 : 20 ≤ bs.length)
    (hm : (bytesMem p bs ⋆ R) m) :
    (bs.take 4).length = 4 ∧
    ((bs.drop 4).take 4).length = 4 ∧
    ((bs.drop 8).take 4).length = 4 ∧
    ((bs.drop 12).take 4).length = 4 ∧
    ((bs.drop 16).take 4).length = 4 ∧
    (bytesMem p (bs.take 4) ⋆
      bytesMem (p + 4#64) ((bs.drop 4).take 4) ⋆
      bytesMem (p + 8#64) ((bs.drop 8).take 4) ⋆
      bytesMem (p + 12#64) ((bs.drop 12).take 4) ⋆
      bytesMem (p + 16#64) ((bs.drop 16).take 4) ⋆
      bytesMem (p + 20#64) (bs.drop 20) ⋆ R) m := by
  have hl0 : (bs.take 4).length = 4 := by simp [List.length_take]; omega
  have hl1 : ((bs.drop 4).take 4).length = 4 := by simp [List.length_take]; omega
  have hl2 : ((bs.drop 8).take 4).length = 4 := by simp [List.length_take]; omega
  have hl3 : ((bs.drop 12).take 4).length = 4 := by simp [List.length_take]; omega
  have hl4 : ((bs.drop 16).take 4).length = 4 := by simp [List.length_take]; omega
  refine ⟨hl0, hl1, hl2, hl3, hl4, ?_⟩
  rw [bytesMem_split p bs (off := 4) (by omega),
    bytesMem_split (p + 4#64) (bs.drop 4) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (4 + 4 : Nat) = 8 by rfl,
    bytesMem_split (p + 8#64) (bs.drop 8) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (8 + 4 : Nat) = 12 by rfl,
    bytesMem_split (p + 12#64) (bs.drop 12) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (12 + 4 : Nat) = 16 by rfl,
    bytesMem_split (p + 16#64) (bs.drop 16) (off := 4) (by simp; omega)] at hm
  simp only [ptr_add_ofNat_assoc, List.drop_drop] at hm
  rw [show (16 + 4 : Nat) = 20 by rfl] at hm
  framecalc using hm

private theorem fd_hdr20_rejoin {p : BitVec 64} {bs : List UInt8} {w0 w1 w2 w3 w4 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem p (u32LE w0.toNat) ⋆
      bytesMem (p + 4#64) (u32LE w1.toNat) ⋆
      bytesMem (p + 8#64) (u32LE w2.toNat) ⋆
      bytesMem (p + 12#64) (u32LE w3.toNat) ⋆
      bytesMem (p + 16#64) (u32LE w4.toNat) ⋆
      bytesMem (p + 20#64) (bs.drop 20) ⋆ R) m) :
    let hdrBytes := u32sLE [w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat]
    hdrBytes.length = 20 ∧
    (bytesMem p (hdrBytes ++ bs.drop 20) ⋆ R) m := by
  let hdrBytes := u32sLE [w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat]
  have hLen : hdrBytes.length = 20 := by simp [hdrBytes, u32sLE, u32LE_len4]
  refine ⟨hLen, ?_⟩
  have h1 : hdrBytes ++ bs.drop 20 =
      u32LE w0.toNat ++ (u32LE w1.toNat ++ (u32LE w2.toNat ++
        (u32LE w3.toNat ++ (u32LE w4.toNat ++ bs.drop 20)))) := by
    simp [hdrBytes, u32sLE, List.append_assoc]
  rw [h1]
  rw [bytesMem_append, u32LE_len4]
  rw [bytesMem_append, u32LE_len4, ptr_add_ofNat_assoc, show (4 + 4 : Nat) = 8 by rfl]
  rw [bytesMem_append, u32LE_len4, ptr_add_ofNat_assoc, show (8 + 4 : Nat) = 12 by rfl]
  rw [bytesMem_append, u32LE_len4, ptr_add_ofNat_assoc, show (12 + 4 : Nat) = 16 by rfl]
  rw [bytesMem_append, u32LE_len4, ptr_add_ofNat_assoc, show (16 + 4 : Nat) = 20 by rfl]
  framecalc using hm

private theorem list_ofFn_snoc {α : Type _} (n : Nat) (f : Fin (n + 1) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++
        [f ⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_ofFn]
  by_cases hk : k < n
  · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
  · have hkEq : k = n := by simp at hk1; omega
    subst hkEq
    rw [List.getElem_append_right (by simp)]
    simp

/-- FrameCalc V2 WP soundness for `fd_emit_po_pairs`. -/
public theorem fd_emit_po_pairs_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitPoPairsSpec xs m Q X → Func.wp Γ fd_emit_po_pairs_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
      g0, g1, R, hInit, hOut0Eq, hOut1Eq, hG0Wf, hG1Wf,
      hg0I, hg0L, hg0O, hg0A, hg1I, hg1L, hg1O, hg1A, hm, hQ⟩
  rcases hInit with
    ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, hRmap, hIEq, hOEq, _hOBd, hM0, hI0, hL0, hO0, hA0,
     hM1, hI1, hL1, hO1, hA1, _hNF, hNM, _hNP, hNPiM, hNGM, hNOM, _hNOBd, hMaxN,
     hCecLen, hCecBs, _hPiLen, _hR1Len, _hL0Len, hO0Len, _hL1Len, hO1Len, hLay⟩
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  have hRmWf := parseRMap_wf hRmap
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
  have hNPiM' : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by omega
  have hMaxN' : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by omega
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  have hO0LeN : hdr0.O ≤ s.n_out_m.toNat := by
    rw [hNOM]; split <;> omega
  have hCecMin : 20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O ≤ cec2Bs.length := by omega
  unfold fdArenaMem at hm; dsimp only at hm
  let Rtail :=
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
      (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
      (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
      align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
      align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
      align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
      (cx.toNat - (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
        align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
        align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
        align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R
  let Rfix := fdCtxMem cx s ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
    array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
    array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail
  rw [fdCtxMem_eq_At, ← hI0, ← hL0] at hm
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hmH⟩ := fd_hdr20_slice (p := s.work_ptr) (bs := cec2Bs)
    (R := Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
    (m := m) (by omega) (by dsimp only [Rtail]; framecalc using hm)
  clear hm
  sym =>
    fsteps_nogrp
    fcall hWr32
    fsteps_nogrp
    fcall hWr32
    fsteps_nogrp
    fcall hWr32
    fsteps_nogrp
    fcall hWr32
    fsteps_nogrp
    fcall hWr32
    fsteps_nogrp
    tactic =>
      rename_i mPost
      obtain ⟨_, hmHdr⟩ := fd_hdr20_rejoin
        (p := s.work_ptr) (bs := cec2Bs)
        (w0 := fdCec2Magic32) (w1 := fdCec2Version32)
        (w2 := s.n_pi_m) (w3 := s.n_gates_m) (w4 := s.n_out_m)
        (R := Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
          array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
        (m := mPost) (by dsimp only [fdCec2Magic32, fdCec2Version32]; framecalc)
      let hdrBytes := u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
        s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat]
      have hHdrL : hdrBytes.length = 20 := by simp [hdrBytes, u32sLE, u32LE_len4]
      let baseOff := 20 + 8 * s.n_gates_m.toNat
      have hCec1Len : (hdrBytes ++ cec2Bs.drop 20).length = cec2Bs.length := by
        simp [hHdrL]; omega
      have hCec1Take20 : (hdrBytes ++ cec2Bs.drop 20).take 20 = hdrBytes := by
        rw [List.take_append_of_le_length (by rw [hHdrL]; decide), ← hHdrL, List.take_length]
      have hCec1Gates : ((hdrBytes ++ cec2Bs.drop 20).drop 20).take (8 * s.n_gates_m.toNat) =
          (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hHdrL]; decide), List.nil_append,
          hHdrL, Nat.sub_self, List.drop_zero]
      have hCec1Post : (hdrBytes ++ cec2Bs.drop 20).drop (baseOff + 8 * hdr0.O) =
          cec2Bs.drop (baseOff + 8 * hdr0.O) := by
        dsimp only [baseOff]
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hHdrL]; omega), List.nil_append,
          List.drop_drop, hHdrL]
        congr 1; omega
      sym =>
        floop (j : BitVec 32) ghost (curCec2 : List UInt8)
          inv
            (hJ : j.toNat ≤ hdr0.O)
            (hLen : curCec2.length = cec2Bs.length)
            (hT20 : curCec2.take 20 = hdrBytes)
            (hGates : (curCec2.drop 20).take (8 * s.n_gates_m.toNat) =
              (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat))
            (hPost : curCec2.drop (baseOff + 8 * hdr0.O) = cec2Bs.drop (baseOff + 8 * hdr0.O))
            (hEmit : (curCec2.drop baseOff).take (8 * j.toNat) =
              u32sLE (((List.ofFn fun idx : Fin j.toNat =>
                (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD idx.val 0),
                 remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                   (g1.outs.getD idx.val 0))).flatMap fun q => [q.1.toNat, q.2.toNat])))
          mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.work_ptr curCec2 ⋆
            array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
            array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
            array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
          decreasing (hdr0.O - j.toNat)
        · fsteps_nogrp
          ftactic =>
            refine ⟨hdrBytes ++ cec2Bs.drop 20, Nat.zero_le _, hCec1Len, hCec1Take20,
              hCec1Gates, hCec1Post, by simp [u32sLE], ?_⟩
            framecalc using hmHdr
        · fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < hdr0.O := by
                have : j < s.O0 := ‹_›
                rw [BitVec.lt_def, hO0] at this; exact this
              have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                have := s.O0.isLt; c0_bv_omega [hO0, hjLt]
              let dst := s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
                8#64 * BitVec.setWidth 64 j
              have hDstEq : dst = s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * j.toNat) := by
                dsimp only [dst, baseOff]
                have := j.isLt; have := s.n_gates_m.isLt
                c0_bv_omega [hLen, hCec64, hCecMin, hjLt]
              have hSl := cec2_slice_for_pair (dst := dst)
                (R := Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
                  array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
                  array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
                (m := mL) hjLt (by omega : baseOff + 8 * hdr0.O ≤ curCec2.length)
                hDstEq (by framecalc using hm)
              rcases hSl with ⟨hM0L, hM1L, hmSl⟩
              clear hm
              unfold AigerSeq.O at hg0O hg1O
              have hjO0 : j.toNat < out0.length := by omega
              have hjO1 : j.toNat < out1.length := by omega
              have hjG0 : j.toNat < g0.outs.size := by
                have hl := congrArg List.length hOut0Eq; simp at hl; omega
              have hjG1 : j.toNat < g1.outs.size := by
                have hl := congrArg List.length hOut1Eq; simp at hl; omega
              have ho0Eq : out0[j.toNat] = (g0.outs.getD j.toNat 0).toBitVec := by
                have hGet := congrArg (fun l : List (BitVec 32) => l.getD j.toNat 0#32) hOut0Eq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO0,
                  Option.getD_some, List.getElem?_map, Array.getElem?_toList] at hGet
                simp [Array.getD, hjG0, hGet]
              have ho1Eq : out1[j.toNat] = (g1.outs.getD j.toNat 0).toBitVec := by
                have hGet := congrArg (fun l : List (BitVec 32) => l.getD j.toNat 0#32) hOut1Eq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO1,
                  Option.getD_some, List.getElem?_map, Array.getElem?_toList] at hGet
                simp [Array.getD, hjG1, hGet]
              have hl0Bd : (out0[j.toNat].toNat / 2) ≤ s.M0.toNat := by
                rw [ho0Eq]
                have h := hG0Wf.outs_bd j.toNat hjG0
                have hg : g0.outs.getD j.toNat 0 = g0.outs[j.toNat] := by
                  simp [Array.getD, hjG0]
                rw [hg]
                have hm0 : g0.M = s.M0.toNat := by unfold AigerSeq.M; omega
                rw [← hm0]; simp only [UInt32.toNat_toBitVec]; omega
              have hl1Bd : (out1[j.toNat].toNat / 2) ≤ s.M1.toNat := by
                rw [ho1Eq]
                have h := hG1Wf.outs_bd j.toNat hjG1
                have hg : g1.outs.getD j.toNat 0 = g1.outs[j.toNat] := by
                  simp [Array.getD, hjG1]
                rw [hg]
                have hm1' : g1.M = s.M1.toNat := by unfold AigerSeq.M; omega
                rw [← hm1']; simp only [UInt32.toNat_toBitVec]; omega
              rw [← fdCtxMem_eq_At, ← hI0, ← hL0] at hmSl
              sym =>
                fcall hRG
                fsteps_nogrp
                fcall hWr32
                fsteps_nogrp
                fcall hRI
                fsteps_nogrp
                fcall hWr32
                fsteps_nogrp
                ftactic =>
                  rename_i mPost
                  let gLit := remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                    (g0.outs.getD j.toNat 0)
                  let iLit := remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                    (g1.outs.getD j.toNat 0)
                  have hGLitEq : (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                      (UInt32.ofBitVec out0[j.toNat])).toBitVec = gLit.toBitVec := by
                    rw [ho0Eq, hI0, hL0]
                  have hILitEq : (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                      (UInt32.ofBitVec out1[j.toNat])).toBitVec = iLit.toBitVec := by
                    rw [ho1Eq, hI0, hL0, hA0]
                  have hmBack := cec2_rejoin_pair (m := mPost)
                    (m1 := gLit.toBitVec) (m0 := iLit.toBitVec)
                    (R := fdCtxMem cx s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                      array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
                    (by omega : baseOff + 8 * j.toNat + 8 ≤ curCec2.length)
                    hDstEq (by rw [← hGLitEq, ← hILitEq]; framecalc using hm)
                  rw [hI0, hL0, fdCtxMem_eq_At] at hmBack
                  have hProps := cec2_write_pair_props
                    (mid := u32LE gLit.toBitVec.toNat ++ u32LE iLit.toBitVec.toNat)
                    hjLt (by omega : baseOff + 8 * hdr0.O ≤ curCec2.length)
                    (by simp [u32LE_len4])
                  rcases hProps with ⟨hL', hPre', hPost', hEm'⟩
                  let nextCec2 := curCec2.take (baseOff + 8 * j.toNat) ++
                    (u32LE gLit.toBitVec.toNat ++ u32LE iLit.toBitVec.toNat) ++
                    curCec2.drop (baseOff + 8 * j.toNat + 8)
                  have h20Le : 20 ≤ baseOff := by dsimp only [baseOff]; omega
                  have hPre20 : nextCec2.take 20 = hdrBytes := by
                    have h1 : nextCec2.take 20 = (nextCec2.take baseOff).take 20 := by
                      rw [List.take_take, Nat.min_eq_left h20Le]
                    rw [h1, hPre', List.take_take, Nat.min_eq_left h20Le, hT20]
                  have hGates' : (nextCec2.drop 20).take (8 * s.n_gates_m.toNat) =
                      (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) := by
                    have hDropTake : ∀ l : List UInt8,
                        (l.drop 20).take (8 * s.n_gates_m.toNat) = (l.take baseOff).drop 20 := by
                      intro l; rw [List.drop_take]; congr 1; dsimp only [baseOff]; omega
                    rw [hDropTake nextCec2, hPre', ← hDropTake curCec2, hGates]
                  have hEmNext : (nextCec2.drop baseOff).take (8 * (j.toNat + 1)) =
                      u32sLE (((List.ofFn fun idx : Fin (j.toNat + 1) =>
                        (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                          (g0.outs.getD idx.val 0),
                         remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                          (g1.outs.getD idx.val 0))).flatMap fun q => [q.1.toNat, q.2.toNat])) := by
                    rw [hEm', hEmit, list_ofFn_snoc j.toNat, List.flatMap_append, u32sLE_append]
                    simp only [u32sLE, gLit, iLit, Array.getD, UInt32.toNat_toBitVec,
                      List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  refine ⟨nextCec2,
                    ⟨by rw [hJAdd]; omega, by rw [hL', hLen], hPre20, hGates',
                     by rw [hPost', hPost], by rw [hJAdd]; exact hEmNext,
                     by framecalc using hmBack⟩,
                    by rw [hJAdd]; omega⟩
          · ftactic =>
              have hjEq : j.toNat = hdr0.O := by
                have : ¬ j.toNat < hdr0.O := by
                  intro hlt; apply ‹¬ j < s.O0›; exact BitVec.lt_def.mpr (by omega)
                omega
              have hIdxEq :
                  (List.ofFn fun idx : Fin j.toNat =>
                    (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                      (g0.outs.getD idx.val 0),
                     remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                      (g1.outs.getD idx.val 0))) =
                  (List.ofFn fun idx : Fin hdr0.O =>
                    (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                      (g0.outs.getD idx.val 0),
                     remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                      (g1.outs.getD idx.val 0))) := by
                apply List.ext_getElem (by simp [hjEq])
                intro k hk1 hk2
                simp [List.getElem_ofFn]
              have hEmitFin : (curCec2.drop baseOff).take (8 * hdr0.O) =
                  u32sLE (((List.ofFn fun idx : Fin hdr0.O =>
                    (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                      (g0.outs.getD idx.val 0),
                     remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                      (g1.outs.getD idx.val 0))).flatMap fun q => [q.1.toNat, q.2.toNat])) :=
                (congrArg (fun n => (curCec2.drop baseOff).take (8 * n)) hjEq).symm.trans
                  (hEmit.trans (congrArg u32sLE
                    (congrArg (List.flatMap fun q : UInt32 × UInt32 => [q.1.toNat, q.2.toNat])
                      hIdxEq)))
              refine hQ curCec2 _ hLen hT20 hGates hEmitFin
                (by simpa [baseOff, hjEq] using hPost) ?_
              rw [← fdCtxMem_eq_At] at hm
              dsimp only [Rtail] at hm
              unfold fdArenaMem; dsimp only; framecalc using hm


end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
