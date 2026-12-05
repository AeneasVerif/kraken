/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `bmc_frame` (`Cec/Bmc/Proofs/Frame.lean`)

Proves `bmc_frame_wp` (`set_option framecalc.check true`, `<= std3`): one unrolled frame
(`A` ANDs, `C` guards, bad gate, output pair, latch-map advance) against `bmcFrameSpec`, using
the callee contracts `bmcEmitAndsSpec`, `bmcEmitGuardSpec` and `bmcAdvanceSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc

/-! ## 1. Pure Helpers -/

private theorem lmapAt_size {g : Aiger19} (hwf : g.base.Wf) (k : Nat) :
    ∀ t, (Bmc.lmapAt g k t).size = g.base.L
  | 0 => by simp [Bmc.lmapAt, Bmc.lmap0, Bmc.lmap0Of, hwf.latchReset_sz]
  | t + 1 => by simp [Bmc.lmapAt, Bmc.lmapNext, hwf.latchNext_sz]

private theorem bmcPairsFlat_append (xs ys : List (UInt32 × UInt32)) :
    bmcPairsFlat (xs ++ ys) = bmcPairsFlat xs ++ bmcPairsFlat ys := by
  simp [bmcPairsFlat, List.flatMap_append]

private theorem bmcPairsFlat_length (xs : List (UInt32 × UInt32)) :
    (bmcPairsFlat xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bmcPairsFlat] at ih ⊢; omega

/-- FrameCalc V2 WP soundness for `bmc_frame`. -/
public theorem bmc_frame_wp (Γ : Env)
    (hAnds : Γ.Has "bmc_emit_ands" bmcEmitAndsSpec)
    (hGuard : Γ.Has "bmc_emit_guard" bmcEmitGuardSpec)
    (hAdv : Γ.Has "bmc_advance" bmcAdvanceSpec) :
    ∀ xs m Q X, bmcFrameSpec xs m Q X → Func.wp Γ bmc_frame_body xs m Q X := by
  rintro ⟨cx, bx, t, g, lmPtr, lnPtr, ⟨⟩⟩ m Q X ⟨s, b, gm, i, k, ln0, dst0, out0, R, hAll⟩
  dsimp only at hAll
  obtain ⟨hWf, hMatch, hBM, htk, hg, hLn0, hDst0, hOut0, hm, hQ⟩ := hAll
  obtain ⟨hI, hL, hA, hM, hNb, hC, hMmax⟩ := hMatch
  obtain ⟨hNpi, hBlk, hProp, hK, hOk⟩ := hBM
  simp only [Bmc.ok, Bool.and_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨hiB, hkO⟩, hNodes⟩ := hOk
  have hBW := hWf.base_wf
  have hLmSz : (Bmc.lmapAt gm k t.toNat).size = s.L.toNat := by
    rw [lmapAt_size hBW, hL]
  have hAndsSz : gm.base.ands.size = s.A.toNat := by rw [hBW.ands_sz, hA]
  have hLnxtSz : gm.base.latchNext.size = s.L.toNat := by rw [hBW.latchNext_sz, hL]
  have hMaxM : s.M.toNat ≤ wcAigerMaxMNat := hMmax
  simp only [wcAigerMaxMNat, Ref.cecMaxNodes, Ref.cecMaxOut, Bmc.nPi, Bmc.blk] at *
  have hMdef : gm.base.M = gm.base.I + gm.base.L + gm.base.A := rfl
  have hBlkLe : gm.base.A + gm.cons.size + 1 ≤ (k + 1) * (gm.base.A + gm.cons.size + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hIle : t.toNat * gm.base.I ≤ (k + 1) * gm.base.I :=
    Nat.mul_le_mul_right _ (by omega)
  have hTBlk : t.toNat * (gm.base.A + gm.cons.size + 1) + (gm.base.A + gm.cons.size + 1) ≤
      (k + 1) * (gm.base.A + gm.cons.size + 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hIL : s.I.toNat + s.L.toNat < 2 ^ 32 := by omega
  have hA2 : 2 * s.A.toNat + 1 < 2 ^ 32 := by omega
  have hC2 : 2 * s.C.toNat + 1 < 2 ^ 32 := by omega
  have hTI : t.toNat * s.I.toNat + 1 < 2 ^ 26 := by rw [← hI]; omega
  have hTB : t.toNat * b.blk.toNat + b.blk.toNat + b.n_pi.toNat + 1 < 2 ^ 26 := by
    rw [hBlk, hNpi]; omega
  have hPibN : (1 + t * s.I).toNat = 1 + t.toNat * s.I.toNat := by
    have := t.isLt; have := s.I.isLt
    wnf; omega
  have hTBN : (t * b.blk).toNat = t.toNat * b.blk.toNat := by
    have := t.isLt; have := b.blk.isLt
    wnf; omega
  have hBaseN : (b.n_pi + 1 + t * b.blk).toNat = b.n_pi.toNat + 1 + t.toNat * b.blk.toNat := by
    have := t.isLt; have := b.blk.isLt; have := b.n_pi.isLt
    wnf; omega
  have hDp : b.gate0 + BitVec.ofNat 64 (8 * (BitVec.toNat t * (gm.base.A + gm.cons.size + 1))) =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth, hTBN, hBlk]
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8]; omega
  have hGA : bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk) +
        BitVec.ofNat 64 (4 * (dst0.take (2 * s.A.toNat)).length) := by
    rw [List.length_take, ← hDp, ptr_add_ofNat_assoc]
    unfold bmcGuardAddr
    congr 2
    rw [hBaseN, hBlk]; omega
  rw [hDp, ← List.take_append_drop (2 * s.A.toNat) dst0, ← array_i32_join hGA] at hm
  simp only [bmcModelMem] at hm
  simp only [wcCtxMem_eq_At, bmcCtxMem_eq_At] at hm
  have hTakeLen : (List.take (2 * s.A.toNat) dst0).length = 2 * s.A.toNat := by
    rw [List.length_take]; omega
  have hDropLen : (List.drop (2 * s.A.toNat) dst0).length = 2 * (s.C.toNat + 1) := by
    rw [List.length_drop]; omega
  have hPB : b.prop.toNat < gm.badLits.size := by omega
  have hB1 : b.n_pi.toNat + 1 ≤ (b.n_pi + 1 + t * b.blk).toNat := by omega
  have hB2 : (b.n_pi + 1 + t * b.blk).toNat - b.n_pi.toNat - 1 + s.A.toNat < 2 ^ 32 := by
    omega
  sym =>
    fsteps_nogrp
    ftactic => rw [← wcCtxMem_eq_At] at hm
    fcall hAnds
    ftactic => rw [← bmcCtxMem_eq_At] at hm
    fcall hGuard
    ftactic => rw [bmcCtxMem_eq_At] at hm
    fsteps_nogrp
    fcall hAdv
    fsteps_nogrp
    ftactic =>
      rename_i _ o1 ho1 _ _ _ o2 ho2 _ _ _
      subst ho2 ho1
      obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, out0 = [x0, x1] := by
        match out0, hOut0 with
        | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
      simp only [Nat.reduceDiv, List.set_cons_zero, List.set_cons_succ] at hm
      have hBase' : (b.n_pi + 1 + t * b.blk).toNat = Bmc.base gm k t.toNat := by
        rw [hBaseN, hNpi, hBlk]; simp only [Bmc.base, Bmc.nPi, Bmc.blk]
      have hRm : Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
          (b.n_pi + 1 + t * b.blk).toNat = Bmc.remapAt gm k (Bmc.lmapAt gm k t.toNat) t.toNat := by
        unfold Bmc.remapAt Bmc.pib
        rw [hPibN, hBase', ← hI, ← hL]
      have hGE : Bmc.guardEnd s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩ s.C.toNat =
          Bmc.guardIn gm k (t.toNat + 1) := by
        subst hg
        rw [hBase', ← hA, ← hC]; rfl
      have hX : bmcPairsFlat (Bmc.frameGates gm i k t.toNat) =
          bmcPairsFlat (Bmc.andGates (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat)
            (1 + t * s.I).toNat (b.n_pi + 1 + t * b.blk).toNat) gm.base.ands) ++
          bmcPairsFlat (Bmc.guardGates s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩
            (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
              (b.n_pi + 1 + t * b.blk).toNat) gm.cons ++
            [(Bmc.guardEnd s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩ s.C.toNat,
              Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
                (b.n_pi + 1 + t * b.blk).toNat (gm.badLits.getD b.prop.toNat 0))]) := by
        subst hg
        rw [hRm, hBase', ← hA, ← hC, hProp, ← bmcPairsFlat_append]
        simp only [Bmc.frameGates, Bmc.frameAnds, Bmc.frameGuards, Bmc.frameBad, Bmc.guardOut,
          List.append_assoc]
      have hXlen : (bmcPairsFlat (Bmc.andGates (Bmc.remap s.I.toNat s.L.toNat
          (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat (b.n_pi + 1 + t * b.blk).toNat)
            gm.base.ands)).length = (List.take (2 * s.A.toNat) dst0).length := by
        rw [bmcPairsFlat_length, hTakeLen]; simp [Bmc.andGates, hAndsSz]
      have hV : (Bmc.outLit gm k t.toNat).toBitVec =
          2#32 * (b.n_pi + 1#32 + t * b.blk + b.blk - 1#32) := by
        apply BitVec.eq_of_toNat_eq
        rw [UInt32.toNat_toBitVec, Bmc.outLit, UInt32.toNat_ofNat']
        have := t.isLt; have := b.blk.isLt; have := b.n_pi.isLt
        wnf
        rw [hNpi, hBlk]; simp only [Bmc.base, Bmc.nPi, Bmc.blk]
        rw [hNpi, hBlk] at hTB
        omega
      rw [hGE]
      apply hQ
      rw [hX, hDp, ← array_i32_join (p := bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat)
        (by rw [hGA, hXlen])]
      have hLn : Bmc.lmapAt gm k (t.toNat + 1) = gm.base.latchNext.map
          (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
            (b.n_pi + 1 + t * b.blk).toNat) := by
        rw [hRm]; rfl
      have hOutL : bmcPairsFlat [(Bmc.outLit gm k t.toNat, 0)] =
          [2#32 * (b.n_pi + 1#32 + t * b.blk + b.blk - 1#32), 0#32] := by
        simp only [bmcPairsFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil, hV]
        rfl
      rw [hLn, hOutL, bmcCtxMem_eq_At]
      simp only [bmcModelMem]
      framecalc using hm

end LeanQbe.T.Examples.Cec.Bmc.Proofs
