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
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `fd_emit_po_pairs` & Latch/Encode Helpers (`Proofs/StepMiterC.lean`)

Proves `fd_emit_po_pairs_wp` and latch-pair / `CEC2` encoding lemmas consumed by
`Proofs/StepMiterD.lean` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv64_setWidth32_eq_ofNat (j : BitVec 32) :
    BitVec.setWidth 64 j = BitVec.ofNat 64 j.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ptr_off_20_8_8 (p : BitVec 64) (a b : BitVec 32) :
    p + 20#64 + 8#64 * BitVec.setWidth 64 a + 8#64 * BitVec.setWidth 64 b =
      p + BitVec.ofNat 64 (20 + 8 * a.toNat + 8 * b.toNat) := by
  rw [bv64_setWidth32_eq_ofNat a, bv64_setWidth32_eq_ofNat b]
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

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

private theorem nat_sub_add1_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by omega

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fdArenaMem_frame_po (s : FdCtxState) (cx : BitVec 64)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rtail,
      ∀ (cec2' : List UInt8),
        cec2'.length = s.cec2_len.toNat →
        (fdArenaMem s cx cec2' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s).At cx) ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆
          array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨region (s.work_ptr + BitVec.ofNat 64 s.cec2_len.toNat) (off - s.cec2_len.toNat) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro cec2' hCL
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [hCL, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.out1 out1)]
  simp only [sep_pull (array (t := i32) s.out0 out0)]
  simp only [sep_pull (array (t := i32) s.remap1_latch r1Latch)]
  simp only [sep_pull (array (t := i32) s.pi_val piVal)]
  simp only [sep_pull (bytesMem s.work_ptr cec2')]
  simp only [sep_pull (Eq ((toFdCtx s).At cx))]

private theorem fd_po_init_bds {nG nO o0 nm cLen : Nat}
    (hNOM : nO = if o0 + nm = 0 then 1 else o0 + nm)
    (hCL : cLen = 20 + 8 * nG + 8 * nO) :
    o0 ≤ nO ∧ 20 ≤ cLen ∧ 20 + 8 * nG + 8 * o0 ≤ cLen := by
  have h1 : o0 ≤ nO := by rw [hNOM]; split <;> omega
  exact ⟨h1, by omega, by omega⟩

private theorem fd_pair_end_le {b j n len : Nat} (hj : j < n) (h : b + 8 * n ≤ len) :
    b + 8 * j + 8 ≤ len := by omega

private theorem fd_po_hdr_init_props (hdrBytes cec2Bs : List UInt8) (nG o0 : Nat)
    (hHdrL : hdrBytes.length = 20) (hCecMin : 20 + 8 * nG + 8 * o0 ≤ cec2Bs.length) :
    (hdrBytes ++ cec2Bs.drop 20).length = cec2Bs.length ∧
    (hdrBytes ++ cec2Bs.drop 20).take 20 = hdrBytes ∧
    ((hdrBytes ++ cec2Bs.drop 20).drop 20).take (8 * nG) = (cec2Bs.drop 20).take (8 * nG) ∧
    (hdrBytes ++ cec2Bs.drop 20).drop (20 + 8 * nG + 8 * o0) =
      cec2Bs.drop (20 + 8 * nG + 8 * o0) := by
  refine ⟨by simp [hHdrL]; omega,
    by rw [List.take_append_of_le_length (Nat.le_of_eq hHdrL.symm), ← hHdrL, List.take_length],
    by rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_eq hHdrL), List.nil_append,
      hHdrL, Nat.sub_self, List.drop_zero], ?_⟩
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hHdrL]; omega), List.nil_append,
    List.drop_drop, hHdrL]
  congr 1; omega

private theorem fd_po_lit_bd {out : BitVec 32} {outs : Array UInt32} {j sM gM : Nat}
    (hOutEq : out = (outs.getD j 0).toBitVec) (hj : j < outs.size)
    (hBd : (outs[j]'hj).toNat ≤ 2 * gM + 1) (hM : gM = sM) :
    out.toNat / 2 ≤ sM := by
  have hg : outs.getD j 0 = outs[j]'hj := by simp [Array.getD, hj]
  rw [hOutEq, hg, UInt32.toNat_toBitVec]
  rw [hM] at hBd
  omega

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
  rcases hInit.1 with ⟨_, hHdr0⟩
  rcases hInit.2.1 with ⟨_, hHdr1⟩
  have t2 := hInit.2.2
  have hRmap := t2.1
  have hIEq := t2.2.1
  have hOEq := t2.2.2.1
  have t6 := t2.2.2.2.2
  have hM0 := t6.1
  have hI0 := t6.2.1
  have hL0 := t6.2.2.1
  have hO0 := t6.2.2.2.1
  have hA0 := t6.2.2.2.2.1
  have t11 := t6.2.2.2.2.2
  have hM1 := t11.1
  have hL1 := t11.2.2.1
  have hA1 := t11.2.2.2.2.1
  have t19 := t11.2.2.2.2.2.2.2.2
  have hNPiM := t19.1
  have hNGM := t19.2.1
  have hNOM := t19.2.2.1
  have hMaxN := t19.2.2.2.2.1
  have hCecLen := t19.2.2.2.2.2.1
  have hCecBs := t19.2.2.2.2.2.2.1
  have t26 := t19.2.2.2.2.2.2.2
  have hO0Len := t26.2.2.2.1
  have hO1Len := t26.2.2.2.2.2.1
  rcases parseAigerHdr_props hHdr0 with ⟨_, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨_, hM1Sum⟩
  have hM0Sum' : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat := by
    rw [hM0, hI0, hL0, hA0]; exact hM0Sum
  have hM1Sum' : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat := by
    rw [hM1, hI0, hIEq, hL1, hA1]; exact hM1Sum
  have hRmWf := parseRMap_wf hRmap
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
  have hNPiM' : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by
    rw [hNPiM, hI0, hL0]
  have hPiLe0 : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by
    rw [hNPiM']; exact Nat.le_add_right _ _
  have hMaxN' : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by
    rwa [hA0, hA1, ← hNGM]
  have hMaxN0 : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hMaxN'
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  obtain ⟨_, h20LeCec, hCecMin⟩ := fd_po_init_bds hNOM (hCecBs.trans hCecLen)
  clear hInit t2 t6 t11 t19 t26
  obtain ⟨Rtail, hFr⟩ := fdArenaMem_frame_po s cx
    (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
    lnxt0 out0 lnxt1 out1 R
  have hFr0 := hFr cec2Bs hCecBs
  rw [hFr0, ← hI0, ← hL0] at hm
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hmH⟩ := fd_hdr20_slice (p := s.work_ptr) (bs := cec2Bs)
    (R := Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
      array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
    (m := m) h20LeCec (by framecalc using hm)
  clear hm hFr0
  obtain ⟨hdrBytes, hHdrDef⟩ : ∃ hb, hb = u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat,
      s.n_pi_m.toNat, s.n_gates_m.toNat, s.n_out_m.toNat] := ⟨_, rfl⟩
  have hHdrL : hdrBytes.length = 20 := by rw [hHdrDef]; simp [u32sLE, u32LE_len4]
  obtain ⟨baseOff, hBaseDef⟩ : ∃ bo, bo = 20 + 8 * s.n_gates_m.toNat := ⟨_, rfl⟩
  obtain ⟨hCec1Len, hCec1Take20, hCec1Gates, hCec1Post⟩ :=
    fd_po_hdr_init_props hdrBytes cec2Bs s.n_gates_m.toNat hdr0.O hHdrL hCecMin
  rw [← hBaseDef] at hCec1Post
  have h20LeBase : 20 ≤ baseOff := by rw [hBaseDef]; exact Nat.le_add_right 20 _
  have hDropTake20 : ∀ l : List UInt8,
      (l.drop 20).take (8 * s.n_gates_m.toNat) = (l.take baseOff).drop 20 := by
    intro l; rw [List.drop_take, hBaseDef, Nat.add_sub_cancel_left]
  sym =>
    fsteps_nogrp
    fcall hWr32; fsteps_nogrp
    fcall hWr32; fsteps_nogrp
    fcall hWr32; fsteps_nogrp
    fcall hWr32; fsteps_nogrp
    fcall hWr32; fsteps_nogrp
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
      rw [← hHdrDef, hI0, hL0] at hmHdr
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
              have hjLt : j.toNat < hdr0.O := hO0 ▸ BitVec.lt_def.mp ‹j < s.O0›
              have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                bv32_add1_toNat (Nat.lt_of_le_of_lt (hO0 ▸ hjLt) s.O0.isLt)
              have hBaseLeCur : baseOff + 8 * hdr0.O ≤ curCec2.length := by
                rw [hLen, hBaseDef]; exact hCecMin
              have hDstEq :
                  s.work_ptr + 20#64 + 8#64 * BitVec.setWidth 64 s.n_gates_m +
                    8#64 * BitVec.setWidth 64 j =
                  s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * j.toNat) := by
                rw [hBaseDef]; exact bv64_ptr_off_20_8_8 _ _ _
              obtain ⟨hM0L, hM1L, hmSl⟩ := cec2_slice_for_pair
                (R := Eq ((toFdCtx s).At cx) ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
                  array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
                  array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
                (m := mL) hjLt hBaseLeCur hDstEq (by framecalc using hm)
              clear hm
              have hjO0 : j.toNat < out0.length := hO0Len.symm ▸ hjLt
              have hjO1 : j.toNat < out1.length := hO1Len.symm ▸ hOEq ▸ hjLt
              have hjG0 : j.toNat < g0.outs.size := by
                rw [hG0Wf.outs_sz, hg0O]; exact hjLt
              have hjG1 : j.toNat < g1.outs.size := by
                rw [hG1Wf.outs_sz, hg1O, ← hOEq]; exact hjLt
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
              have hl0Bd : out0[j.toNat].toNat / 2 ≤ s.M0.toNat :=
                fd_po_lit_bd ho0Eq hjG0 (hG0Wf.outs_bd j.toNat hjG0)
                  (by unfold AigerSeq.M; rw [hg0I, hg0L, hg0A, ← hM0Sum, ← hM0])
              have hl1Bd : out1[j.toNat].toNat / 2 ≤ s.M1.toNat :=
                fd_po_lit_bd ho1Eq hjG1 (hG1Wf.outs_bd j.toNat hjG1)
                  (by unfold AigerSeq.M; rw [hg1I, hg1L, hg1A, ← hM1Sum, ← hM1])
              rw [← fdCtxMem_eq_At, ← hI0, ← hL0] at hmSl
              sym =>
                fcall hRG; fsteps_nogrp
                fcall hWr32; fsteps_nogrp
                fcall hRI; fsteps_nogrp
                fcall hWr32; fsteps_nogrp
                ftactic =>
                  rename_i mPost
                  obtain ⟨gLit, hgDef⟩ : ∃ gl, gl = remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat
                      rm.piConsts (g0.outs.getD j.toNat 0) := ⟨_, rfl⟩
                  obtain ⟨iLit, hiDef⟩ : ∃ il, il = remapImplLit hdr0.I hdr0.L hdr0.A
                      s.n_pi_m.toNat rm (g1.outs.getD j.toNat 0) := ⟨_, rfl⟩
                  have hGLitEq : (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                      (UInt32.ofBitVec out0[j.toNat])).toBitVec = gLit.toBitVec := by
                    rw [hgDef, ho0Eq, hI0, hL0]
                  have hILitEq : (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                      (UInt32.ofBitVec out1[j.toNat])).toBitVec = iLit.toBitVec := by
                    rw [hiDef, ho1Eq, hI0, hL0, hA0]
                  have hPairLe : baseOff + 8 * j.toNat + 8 ≤ curCec2.length :=
                    fd_pair_end_le hjLt hBaseLeCur
                  have hmBack := cec2_rejoin_pair (m := mPost)
                    (m1 := gLit.toBitVec) (m0 := iLit.toBitVec)
                    (R := fdCtxMem cx s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                      array (t := i32) s.out0 out0 ⋆ array (t := i32) s.out1 out1 ⋆ Rtail)
                    hPairLe hDstEq (by rw [← hGLitEq, ← hILitEq]; framecalc using hm)
                  rw [hI0, hL0, fdCtxMem_eq_At] at hmBack
                  obtain ⟨hL', hPre', hPost', hEm'⟩ := cec2_write_pair_props
                    (mid := u32LE gLit.toBitVec.toNat ++ u32LE iLit.toBitVec.toNat)
                    hjLt hBaseLeCur (by simp [u32LE_len4])
                  obtain ⟨nextCec2, hnDef⟩ : ∃ nc, nc = curCec2.take (baseOff + 8 * j.toNat) ++
                      (u32LE gLit.toBitVec.toNat ++ u32LE iLit.toBitVec.toNat) ++
                      curCec2.drop (baseOff + 8 * j.toNat + 8) := ⟨_, rfl⟩
                  rw [← hnDef] at hmBack hL' hPre' hPost' hEm'
                  have hPre20 : nextCec2.take 20 = hdrBytes := by
                    have h1 : nextCec2.take 20 = (nextCec2.take baseOff).take 20 := by
                      rw [List.take_take, Nat.min_eq_left h20LeBase]
                    rw [h1, hPre', List.take_take, Nat.min_eq_left h20LeBase, hT20]
                  have hGates' : (nextCec2.drop 20).take (8 * s.n_gates_m.toNat) =
                      (cec2Bs.drop 20).take (8 * s.n_gates_m.toNat) := by
                    rw [hDropTake20 nextCec2, hPre', ← hDropTake20 curCec2, hGates]
                  have hEmNext : (nextCec2.drop baseOff).take (8 * (j.toNat + 1)) =
                      u32sLE (((List.ofFn fun idx : Fin (j.toNat + 1) =>
                        (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts
                          (g0.outs.getD idx.val 0),
                         remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm
                          (g1.outs.getD idx.val 0))).flatMap fun q => [q.1.toNat, q.2.toNat])) := by
                    rw [hEm', hEmit, list_ofFn_snoc j.toNat, List.flatMap_append, u32sLE_append,
                      hgDef, hiDef]
                    simp only [u32sLE, Array.getD, UInt32.toNat_toBitVec,
                      List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  refine ⟨nextCec2,
                    ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hjLt, by rw [hL', hLen], hPre20,
                     hGates', by rw [hPost', hPost], by rw [hJAdd]; exact hEmNext,
                     by framecalc using hmBack⟩,
                    by rw [hJAdd]; exact nat_sub_add1_lt hjLt⟩
          · ftactic =>
              have hjEq : j.toNat = hdr0.O :=
                Nat.le_antisymm hJ (Nat.le_of_not_lt
                  (hO0 ▸ fun hlt => ‹¬ j < s.O0› (BitVec.lt_def.mpr hlt)))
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
              refine hQ curCec2 _ hLen (hHdrDef ▸ hT20) hGates (hBaseDef ▸ hEmitFin)
                (by rw [hBaseDef] at hPost; exact hPost) ?_
              exact (hFr curCec2 (hLen.trans hCecBs)).symm ▸ hm


end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
