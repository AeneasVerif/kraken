/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterA
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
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

@[expose] public def decodeRMapWord (w : UInt32) : RMapEntry :=
  if w == rmapFree then .free
  else if w == rmapConst0 then .constVal false
  else if w == rmapConst1 then .constVal true
  else .goldBit (w >>> 1).toNat ((w &&& 1) != 0)

private theorem parseRMapEntriesAux_len_get {bs : List UInt8} {L0 k pos posEnd : Nat}
    {acc entries : Array RMapEntry}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (entries, posEnd)) :
    entries.size = acc.size + k ∧
    ∀ t (ht : t < acc.size), entries.getD t .free = acc[t] := by
  induction k generalizing pos acc with
  | zero =>
    unfold parseRMapEntriesAux at h; cases h
    exact ⟨rfl, fun t ht => by unfold Array.getD; simp [ht]⟩
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨w, pos'⟩
      simp only [hrd] at h
      have hStep : ∀ (e : RMapEntry),
          parseRMapEntriesAux bs L0 k pos' (acc.push e) = some (entries, posEnd) →
          entries.size = acc.size + (k + 1) ∧
          ∀ t (ht : t < acc.size), entries.getD t .free = acc[t] := by
        intro e hRec
        have ih' := ih hRec
        refine ⟨by have := ih'.1; simp [Array.size_push] at this; omega, fun t ht => ?_⟩
        have hg := ih'.2 t (by simp; omega)
        rwa [Array.getElem_push_lt ht] at hg
      by_cases hwF : w = rmapFree
      · simp only [beq_iff_eq.mpr hwF, ↓reduceIte] at h; exact hStep .free h
      · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
        by_cases hw0 : w = rmapConst0
        · simp only [hbF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw0] at h
          exact hStep (.constVal false) h
        · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
          by_cases hw1 : w = rmapConst1
          · simp only [hbF, hb0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw1] at h
            exact hStep (.constVal true) h
          · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
            simp only [hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · exact hStep (.goldBit (w >>> 1).toNat ((w &&& 1) != 0)) h

private theorem parseRMapEntriesAux_at_idx {bs : List UInt8} {L0 k pos posEnd : Nat}
    {acc entries : Array RMapEntry}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (entries, posEnd))
    {t : Nat} (ht0 : acc.size ≤ t) (ht1 : t < acc.size + k) :
    ∃ w : UInt32,
      rd32LE bs (pos + 4 * (t - acc.size)) = some (w, pos + 4 * (t - acc.size) + 4) ∧
      (w ≠ rmapFree → w ≠ rmapConst0 → w ≠ rmapConst1 → (w >>> 1).toNat < L0) ∧
      entries.getD t .free = decodeRMapWord w := by
  induction k generalizing pos acc with
  | zero => omega
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    cases hrd : rd32LE bs pos with
    | none => simp [hrd] at h
    | some p =>
      rcases p with ⟨w, pos'⟩
      have hp' : pos' = pos + 4 := by
        simp only [rd32LE] at hrd; split at hrd <;> simp_all
      simp only [hrd] at h
      by_cases hwF : w = rmapFree
      · simp only [beq_iff_eq.mpr hwF, ↓reduceIte] at h
        by_cases hEq : t = acc.size
        · subst hEq
          have hm := parseRMapEntriesAux_len_get h
          have hGet := hm.2 acc.size (by simp)
          refine ⟨w, by simpa [hp'] using hrd, fun hF => absurd hwF hF, ?_⟩
          rw [show entries.getD acc.size .free = .free by simpa [Array.getElem_push_eq] using hGet]
          simp [decodeRMapWord, hwF]
        · have ih' := ih h (by simp; omega) (by simp; omega)
          rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
          have hOffEq : pos' + 4 * (t - (acc.push .free).size) = pos + 4 * (t - acc.size) := by
            simp only [Array.size_push]; omega
          rw [hOffEq] at hr0
          exact ⟨w0, hr0, hbd0, hdec0⟩
      · have hbF : (w == rmapFree) = false := beq_false_of_ne hwF
        by_cases hw0 : w = rmapConst0
        · simp only [hbF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw0] at h
          by_cases hEq : t = acc.size
          · subst hEq
            have hm := parseRMapEntriesAux_len_get h
            have hGet := hm.2 acc.size (by simp)
            refine ⟨w, by simpa [hp'] using hrd, fun _ h0 => absurd hw0 h0, ?_⟩
            rw [show entries.getD acc.size .free = .constVal false by
              simpa [Array.getElem_push_eq] using hGet]
            rw [hw0]; rfl
          · have ih' := ih h (by simp; omega) (by simp; omega)
            rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
            have hOffEq :
                pos' + 4 * (t - (acc.push (.constVal false)).size) =
                  pos + 4 * (t - acc.size) := by
              simp only [Array.size_push]; omega
            rw [hOffEq] at hr0
            exact ⟨w0, hr0, hbd0, hdec0⟩
        · have hb0 : (w == rmapConst0) = false := beq_false_of_ne hw0
          by_cases hw1 : w = rmapConst1
          · simp only [hbF, hb0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hw1] at h
            by_cases hEq : t = acc.size
            · subst hEq
              have hm := parseRMapEntriesAux_len_get h
              have hGet := hm.2 acc.size (by simp)
              refine ⟨w, by simpa [hp'] using hrd, fun _ _ h1 => absurd hw1 h1, ?_⟩
              rw [show entries.getD acc.size .free = .constVal true by
                simpa [Array.getElem_push_eq] using hGet]
              rw [hw1]; rfl
            · have ih' := ih h (by simp; omega) (by simp; omega)
              rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
              have hOffEq :
                  pos' + 4 * (t - (acc.push (.constVal true)).size) =
                    pos + 4 * (t - acc.size) := by
                simp only [Array.size_push]; omega
              rw [hOffEq] at hr0
              exact ⟨w0, hr0, hbd0, hdec0⟩
          · have hb1 : (w == rmapConst1) = false := beq_false_of_ne hw1
            simp only [hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · by_cases hEq : t = acc.size
              · subst hEq
                have hm := parseRMapEntriesAux_len_get h
                have hGet := hm.2 acc.size (by simp)
                refine ⟨w, by simpa [hp'] using hrd, fun _ _ _ => by omega, ?_⟩
                rw [show entries.getD acc.size .free =
                    .goldBit (w >>> 1).toNat ((w &&& 1) != 0) by
                  simpa [Array.getElem_push_eq] using hGet]
                simp [decodeRMapWord, hbF, hb0, hb1]
              · have ih' := ih h (by simp; omega) (by simp; omega)
                rcases ih' with ⟨w0, hr0, hbd0, hdec0⟩
                have hOffEq :
                    pos' + 4 * (t - (acc.push (.goldBit (w >>> 1).toNat
                      ((w &&& 1) != 0))).size) = pos + 4 * (t - acc.size) := by
                  simp only [Array.size_push]; omega
                rw [hOffEq] at hr0
                exact ⟨w0, hr0, hbd0, hdec0⟩

@[expose] public def fdCountMapped (entries : Array RMapEntry) (stop : Nat) : Nat :=
  (entries.toList.take stop).foldl
    (fun acc e => match e with | .free => acc | _ => acc + 1) 0

private theorem fdCountMapped_add_countFree (xs : List RMapEntry) (a b : Nat) :
    xs.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a +
      xs.foldl (fun acc e => match e with | .free => acc | _ => acc + 1) b =
      a + b + xs.length := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases x <;> simpa [ih] using by omega

private theorem fdCountMapped_add_countFree_take (entries : Array RMapEntry) (k : Nat) :
    countFreeBefore entries k + fdCountMapped entries k = min k entries.size := by
  induction k with
  | zero => simp [countFreeBefore, fdCountMapped]
  | succ k ih =>
    by_cases hk : k < entries.size
    · unfold countFreeBefore fdCountMapped at ih ⊢
      have hk' : k < entries.toList.length := by simpa using hk
      rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases entries.toList[k] <;> simp only [] <;> omega
    · have hEq : entries.toList.take (k + 1) = entries.toList.take k := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      unfold countFreeBefore fdCountMapped at ih ⊢
      rw [hEq]
      omega

public theorem fdCountMapped_full {rm : RMap} :
    fdCountMapped rm.entries rm.entries.size = fdNMapped rm := by
  unfold fdNMapped RMap.nFree
  have h := fdCountMapped_add_countFree_take rm.entries rm.entries.size
  simp only [Nat.min_self] at h
  omega

public theorem fdCountMapped_succ {entries : Array RMapEntry} {k : Nat}
    (hk : k < entries.size) :
    fdCountMapped entries (k + 1) =
      fdCountMapped entries k + (match entries.getD k .free with | .free => 0 | _ => 1) := by
  unfold fdCountMapped
  have hk' : k < entries.toList.length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hGet : entries.toList[k] = entries.getD k .free := by
    simp [Array.getD, hk]
  rw [hGet]
  cases entries.getD k .free <;> simp

public theorem fdCountMapped_mono (entries : Array RMapEntry) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ entries.size) :
    fdCountMapped entries a ≤ fdCountMapped entries b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · rw [hEq]; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      rw [fdCountMapped_succ (by omega)]; omega

@[expose] public def fdLatchPairOf (g0 g1 : AigerSeq) (rm : RMap) (nPiM i : Nat) :
    Option (UInt32 × UInt32) :=
  match rm.entries.getD i .free with
  | .goldBit idx inv =>
    let gLit := remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD idx 0)
    let lhs := if inv then gLit ^^^ 1 else gLit
    let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i 0)
    some (lhs, rhs)
  | .constVal val =>
    let lhs : UInt32 := if val then 1 else 0
    let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i 0)
    some (lhs, rhs)
  | .free => none

private theorem fd_latchPairs_eq_range (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat) :
    (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
      (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM) := by
  have hFin : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp
  rw [← hFin, List.filterMap_map]
  rfl

private theorem fd_latchPairs_range_len (g0 g1 : AigerSeq) (rm : RMap) (nPiM k : Nat)
    (hk : k ≤ rm.entries.size) :
    ((List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length =
      fdCountMapped rm.entries k := by
  induction k with
  | zero => simp [fdCountMapped]
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih (by omega),
      fdCountMapped_succ (by omega)]
    simp only [List.filterMap_cons, List.filterMap_nil, fdLatchPairOf]
    cases rm.entries.getD k .free <;> simp

public theorem fd_latchPairs_range_succ (g0 g1 : AigerSeq) (rm : RMap) (nPiM k : Nat) :
    (List.range (k + 1)).filterMap (fdLatchPairOf g0 g1 rm nPiM) =
      (List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM) ++
        (match fdLatchPairOf g0 g1 rm nPiM k with | some q => [q] | none => []) := by
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases fdLatchPairOf g0 g1 rm nPiM k <;> rfl

public theorem u32sLE_len4 (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => simp [u32sLE]
  | cons x xs ih =>
    change (u32LE x ++ u32sLE xs).length = 4 * (xs.length + 1)
    rw [List.length_append, u32LE_len4, ih]; omega

private theorem encodeCecProbOf_shape (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (outs : List (UInt32 × UInt32)) :
    let p : CecProb := { orig := { A := nPi, nodes := nodes }, outs := outs }
    (encodeCecProbOf p).length = 20 + 8 * nodes.size + 8 * outs.length ∧
    (encodeCecProbOf p).drop (20 + 8 * nodes.size) =
      u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
  intro p
  dsimp only [p]
  have hPairLen : ∀ l : List (UInt32 × UInt32),
      (u32sLE ((l.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun q => [q.1, q.2])).length =
        8 * l.length := by
    intro l
    rw [u32sLE_len4]
    have hfm : ((l.map fun g => (g.1.toNat, g.2.toNat)).flatMap fun q => [q.1, q.2]).length =
        2 * l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]; omega
    omega
  have hMapEq : ∀ l : List (UInt32 × UInt32),
      ((l.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2]) =
        (l.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  unfold encodeCecProbOf encodeCecProb
  dsimp only
  have hHdr : (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPi,
      (nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).length,
      (outs.map fun q => (q.1.toNat, q.2.toNat)).length]).length = 20 := by
    rw [u32sLE_len4]; rfl
  have hGates : (u32sLE ((nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
      fun q => [q.1, q.2])).length = 8 * nodes.size := by
    rw [hPairLen]; simp
  have hAB : (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPi,
      (nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).length,
      (outs.map fun q => (q.1.toNat, q.2.toNat)).length] ++
      u32sLE ((nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
        fun q => [q.1, q.2])).length = 20 + 8 * nodes.size := by
    rw [List.length_append, hHdr, hGates]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hAB, hPairLen]
  · rw [← hAB, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _),
      List.nil_append, Nat.sub_self, List.drop_zero, hMapEq]

public theorem buildStepMiterProb_encode_eq {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hG0A : g0.A = g0.ands.size) (hG1A : g1.A = g1.ands.size)
    (hRmSz : rm.entries.size = g1.L) :
    let nPiM := g0.I + g0.L + rm.nFree
    let baseOff := 20 + 8 * (g0.A + g1.A) + 8 * g0.O
    (encodeCecProbOf p).length =
      20 + 8 * (g0.A + g1.A) +
        8 * (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ∧
    (g0.O + fdNMapped rm = 0 →
      (encodeCecProbOf p).drop (20 + 8 * (g0.A + g1.A)) = u32sLE [0, 0]) ∧
    (g0.O + fdNMapped rm ≠ 0 →
      (encodeCecProbOf p).drop baseOff =
        u32sLE (((List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)).flatMap
          fun q => [q.1.toNat, q.2.toNat])) := by
  intro nPiM baseOff
  have hNodesSz : p.orig.nodes.size = g0.A + g1.A := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp
      rw [← hp]
      simp [Array.size_append, hG0A, hG1A]
    · simp at hp
  have hPOuts : p.outs = buildStepMiterOuts g0 g1 rm := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp
      rw [← hp]
    · simp at hp
  have hLPLen :
      ((List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length = fdNMapped rm := by
    rw [fd_latchPairs_range_len g0 g1 rm nPiM g1.L (by omega), ← hRmSz]
    exact fdCountMapped_full
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))
  let latchPairs := (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)
  have hOutsDef : buildStepMiterOuts g0 g1 rm =
      if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := by
    have hL : (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
        latchPairs := fd_latchPairs_eq_range g0 g1 rm nPiM
    have hEq : buildStepMiterOuts g0 g1 rm =
        if (poPairs ++ (List.finRange g1.L).filterMap
          (fun i => fdLatchPairOf g0 g1 rm nPiM i.val)).isEmpty
        then [(0, 0)]
        else poPairs ++ (List.finRange g1.L).filterMap
          (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) := by
      unfold buildStepMiterOuts fdLatchPairOf; rfl
    rw [hEq, hL]
  have hShape := encodeCecProbOf_shape p.orig.A p.orig.nodes p.outs
  dsimp only at hShape
  change (encodeCecProbOf p).length = 20 + 8 * p.orig.nodes.size + 8 * p.outs.length ∧
    (encodeCecProbOf p).drop (20 + 8 * p.orig.nodes.size) =
      u32sLE (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat]) at hShape
  rw [hNodesSz, hPOuts] at hShape
  have hAllLen : (poPairs ++ latchPairs).length = g0.O + fdNMapped rm := by
    simp [poPairs, latchPairs, hLPLen]
  refine ⟨?_, ?_, ?_⟩
  · rw [hShape.1, hOutsDef]
    by_cases hz : g0.O + fdNMapped rm = 0
    · have hEmp : poPairs ++ latchPairs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hz, hEmp]
    · have hEmptyF : (poPairs ++ latchPairs).isEmpty = false := by
        cases h : (poPairs ++ latchPairs).isEmpty with
        | false => rfl
        | true =>
          rw [List.isEmpty_iff] at h
          rw [h] at hAllLen; simp at hAllLen; omega
      simp only [hEmptyF, Bool.false_eq_true, ↓reduceIte, hAllLen, hz]
  · intro hz
    have hO0 : g0.O = 0 := by omega
    have hNM0 : fdNMapped rm = 0 := by omega
    have hEmp : poPairs ++ latchPairs = [] :=
      List.eq_nil_of_length_eq_zero (by simp [poPairs, latchPairs, hLPLen, hO0, hNM0])
    rw [hShape.2, hOutsDef, hEmp]
    simp [u32sLE, List.flatMap_cons, List.flatMap_nil]
  · intro hNe
    have hEmptyF : (poPairs ++ latchPairs).isEmpty = false := by
      cases h : (poPairs ++ latchPairs).isEmpty with
      | false => rfl
      | true =>
        rw [List.isEmpty_iff] at h
        rw [h] at hAllLen; simp at hAllLen
        omega
    rw [show baseOff = (20 + 8 * (g0.A + g1.A)) + 8 * g0.O from rfl,
      ← List.drop_drop, hShape.2, hOutsDef, hEmptyF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.flatMap_append, u32sLE_append, List.drop_append]
    have hPoLen : (u32sLE (poPairs.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * g0.O := by
      rw [u32sLE_len4]
      have hfm : ∀ l : List (UInt32 × UInt32),
          (l.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, ih]; omega
      rw [hfm]; simp [poPairs]; omega
    rw [List.drop_eq_nil_of_le (by rw [hPoLen]; exact Nat.le_refl _), List.nil_append, hPoLen,
      Nat.sub_self, List.drop_zero]

public theorem fd_emit_latch_rmap_word {s : FdCtxState} {rmapBs : List UInt8}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {i : Nat}
    (hRmLen : s.rmap_len.toNat = rmapBs.length)
    (hRmap : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm)
    (hRmWf : rm.Wf hdr0.I hdr0.L hdr1.L)
    (hL1Max : hdr1.L ≤ fdAigerMaxMNat) (hiLt : i < hdr1.L) :
    ∃ w : UInt32,
      (s.rmap_len = 0#64 → w = UInt32.ofNat (2 * i)) ∧
      (s.rmap_len ≠ 0#64 →
        rd32LE rmapBs (16 + 4 * i) = some (w, 16 + 4 * i + 4)) ∧
      rm.entries.getD i .free = decodeRMapWord w := by
  by_cases hrZ : s.rmap_len = 0#64
  · have hZ : rmapBs.length = 0 := by rw [← hRmLen, hrZ]; rfl
    have hEmp := List.eq_nil_of_length_eq_zero hZ
    have hR0 : parseRMap [] hdr0.I hdr0.L hdr1.L = some rm := hEmp ▸ hRmap
    unfold parseRMap at hR0
    simp only [List.isEmpty_nil, ↓reduceIte] at hR0
    split at hR0
    · cases hR0
      refine ⟨UInt32.ofNat (2 * i), fun _ => rfl, fun hne => absurd hrZ hne, ?_⟩
      simp only [Array.getD, Array.size_ofFn, hiLt, ↓reduceDIte]
      unfold fdAigerMaxMNat at hL1Max
      have hiSmall : 2 * i < 0xFFFFFFFD := by omega
      have hbF : (UInt32.ofNat (2 * i) == rmapFree) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hRF : rmapFree.toNat = 0xFFFFFFFF := rfl
        rw [hRF, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      have hb0 : (UInt32.ofNat (2 * i) == rmapConst0) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hR0 : rmapConst0.toNat = 0xFFFFFFFE := rfl
        rw [hR0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      have hb1 : (UInt32.ofNat (2 * i) == rmapConst1) = false := beq_false_of_ne (fun h => by
        have h1 := congrArg UInt32.toNat h
        have hR1 : rmapConst1.toNat = 0xFFFFFFFD := rfl
        rw [hR1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)] at h1
        omega)
      simp only [decodeRMapWord, hbF, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      have hShr : ((UInt32.ofNat (2 * i)) >>> 1).toNat = i := by
        rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32),
          show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      have hAnd : ((UInt32.ofNat (2 * i)) &&& 1) = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [UInt32.toNat_toBitVec, UInt32.toNat_and, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 32)]
        change (2 * i) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
      rw [hShr, hAnd]; simp
    · cases hR0
  · have hNz : rmapBs.length ≠ 0 := by
      intro hZ; apply hrZ; apply BitVec.eq_of_toNat_eq; simp [hRmLen, hZ]
    obtain ⟨_, _, hEnt, _⟩ := parseRMap_destruct_some hNz hRmap
    obtain ⟨w, hrd, _, hdec⟩ :=
      parseRMapEntriesAux_at_idx hEnt (t := i) (Nat.zero_le _) (by simpa)
    exact ⟨w, fun h => absurd h hrZ, fun _ => hrd, hdec⟩

public theorem fd_emit_latch_rhs_eq {s : FdCtxState} {lnxt1 : List (BitVec 32)}
    {g0 g1 : AigerSeq} {rm : RMap} {pair : UInt32 × UInt32} {i : Nat}
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hG1Wf : g1.Wf) (hM1 : s.M1.toNat = g1.M)
    (hI0 : s.I0.toNat = g0.I) (hL0 : s.L0.toNat = g0.L) (hA0 : s.A0.toNat = g0.A)
    (hiLn1 : i < lnxt1.length)
    (hPair : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i = some pair) :
    (lnxt1[i] = (g1.latchNext.getD i 0).toBitVec ∧
      (lnxt1[i].toNat / 2) ≤ s.M1.toNat) ∧
    (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
      (UInt32.ofBitVec lnxt1[i])).toBitVec = pair.2.toBitVec := by
  have hiG1 : i < g1.latchNext.size := by
    have hl := congrArg List.length hLn1Eq; simp at hl; exact hl ▸ hiLn1
  have hg1 : g1.latchNext.getD i 0 = g1.latchNext[i] := by
    simp only [Array.getD]; split; rfl; contradiction
  have hl1Eq : lnxt1[i] = (g1.latchNext.getD i 0).toBitVec := by
    rw [hg1]; cases hLn1Eq; simp
  have hl1Bd : (lnxt1[i].toNat / 2) ≤ s.M1.toNat := by
    rw [hl1Eq, hg1, hM1]
    have h := hG1Wf.latchNext_bd i hiG1
    simp only [UInt32.toNat_toBitVec]; omega
  refine ⟨⟨hl1Eq, hl1Bd⟩, ?_⟩
  rw [hl1Eq, hI0, hL0, hA0, UInt32.ofBitVec_toBitVec]
  unfold fdLatchPairOf at hPair
  cases hE : rm.entries.getD i .free with
  | free => simp [hE] at hPair
  | constVal val => simp only [hE, Option.some.injEq] at hPair; rw [← hPair]
  | goldBit idx inv => simp only [hE, Option.some.injEq] at hPair; rw [← hPair]

public theorem fd_emit_latch_gold_lhs {s : FdCtxState} {lnxt0 : List (BitVec 32)}
    {g0 g1 : AigerSeq} {rm : RMap} {pair : UInt32 × UInt32} {i : Nat} {w : UInt32}
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hG0Wf : g0.Wf) (hM0 : s.M0.toNat = g0.M)
    (hI0 : s.I0.toNat = g0.I) (hL0 : s.L0.toNat = g0.L)
    (hIdxBd : (w >>> 1).toNat < g0.L)
    (hE : rm.entries.getD i .free = .goldBit (w >>> 1).toNat ((w &&& 1) != 0))
    (hPair : fdLatchPairOf g0 g1 rm s.n_pi_m.toNat i = some pair) :
    ∃ hiLn0 : (w >>> 1).toNat < lnxt0.length,
      (lnxt0[(w >>> 1).toNat].toNat / 2) ≤ s.M0.toNat ∧
      pair.1.toBitVec =
        (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
          (UInt32.ofBitVec lnxt0[(w >>> 1).toNat])).toBitVec ^^^
          (w.toBitVec &&& 1#32) := by
  have hiG0 : (w >>> 1).toNat < g0.latchNext.size := by rw [hG0Wf.latchNext_sz]; exact hIdxBd
  have hiLn0 : (w >>> 1).toNat < lnxt0.length := by
    have hl := congrArg List.length hLn0Eq; simp at hl; exact hl ▸ hiG0
  have hg0 : g0.latchNext.getD (w >>> 1).toNat 0 = g0.latchNext[(w >>> 1).toNat] := by
    simp only [Array.getD]; split; rfl; contradiction
  have hl0Eq : lnxt0[(w >>> 1).toNat] = (g0.latchNext.getD (w >>> 1).toNat 0).toBitVec := by
    rw [hg0]; cases hLn0Eq; simp
  have hl0Bd : (lnxt0[(w >>> 1).toNat].toNat / 2) ≤ s.M0.toNat := by
    rw [hl0Eq, hg0, hM0]
    have h := hG0Wf.latchNext_bd (w >>> 1).toNat hiG0
    simp only [UInt32.toNat_toBitVec]; omega
  refine ⟨hiLn0, hl0Bd, ?_⟩
  unfold fdLatchPairOf at hPair
  simp only [hE, Option.some.injEq] at hPair
  rw [← hPair, hl0Eq, hI0, hL0, UInt32.ofBitVec_toBitVec]
  cases hBit : ((w &&& 1) != 0)
  · have hEq0 : w &&& 1 = 0 := by cases h : (w &&& 1 == 0) <;> simp_all
    have hz : (w.toBitVec &&& 1#32) = 0#32 := congrArg UInt32.toBitVec hEq0
    simp [hz]
  · have ho : (w.toBitVec &&& 1#32) = 1#32 := by
      have h1 := bne_iff_ne.mp hBit
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      simp only [UInt32.toNat_toBitVec]
      have hMod : w.toNat % 2 = 1 := by
        have hb : w.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
        have hNe0 : w.toNat &&& 1 ≠ 0 := fun h => by
          apply h1; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toNat_eq h
        have := Nat.and_one_is_mod w.toNat; omega
      change w.toNat &&& 1 = 1; have := Nat.and_one_is_mod w.toNat; omega
    simp [ho, UInt32.toBitVec_xor]

@[expose] public def fdEmitLatchRtail (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (out0 out1 : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
    (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
  region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
    (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
  region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
    (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
  array (t := i32) s.out0 out0 ⋆
  region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
    (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
  region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
    (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
  array (t := i32) s.out1 out1 ⋆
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

public theorem fd_emit_latch_zero_next_eq {cec2Bs : List UInt8} {p : CecProb}
    {baseOff : Nat} {g0 g1 : AigerSeq}
    (hLen : cec2Bs.length = baseOff + 8)
    (hBase : baseOff = 20 + 8 * (g0.A + g1.A))
    (hTake : cec2Bs.take baseOff = (encodeCecProbOf p).take baseOff)
    (hDropEnc : (encodeCecProbOf p).drop (20 + 8 * (g0.A + g1.A)) = u32sLE [0, 0]) :
    cec2Bs.take baseOff ++ (u32LE 0 ++ u32LE 0) ++ cec2Bs.drop (baseOff + 8) =
      encodeCecProbOf p := by
  have hDropEmpty : cec2Bs.drop (baseOff + 8) = [] :=
    List.drop_eq_nil_of_le (by omega)
  have hMid : u32LE 0 ++ u32LE 0 = u32sLE [0, 0] := by
    simp [u32sLE, List.flatMap_cons, List.flatMap_nil]
  rw [hDropEmpty, List.append_nil, hMid, hTake, ← hBase] at *
  rw [← hDropEnc]
  exact List.take_append_drop _ _

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
