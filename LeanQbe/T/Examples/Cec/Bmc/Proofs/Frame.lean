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

private theorem list_eq_two {α : Type _} : ∀ {xs : List α}, xs.length = 2 →
    ∃ x0 x1, xs = [x0, x1]
  | [x0, x1], _ => ⟨x0, x1, rfl⟩

private theorem bv32_mul_toNat_lt {a b : BitVec 32} (h : a.toNat * b.toNat < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv32_add_toNat_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv32_outLit_eq {npi blk t : BitVec 32}
    (htb : t.toNat * blk.toNat + blk.toNat + npi.toNat + 1 < 2 ^ 26)
    (htbn : (t * blk).toNat = t.toNat * blk.toNat) :
    (UInt32.ofNat (2 * (npi.toNat + 1 + t.toNat * blk.toNat + blk.toNat - 1))).toBitVec =
      2#32 * (npi + 1#32 + t * blk + blk - 1#32) := by
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
  have ha : (npi + 1#32).toNat = npi.toNat + 1 :=
    bv32_add_toNat_lt (a := npi) (b := 1#32) (by rw [h1]; omega)
  have hb : (npi + 1#32 + t * blk).toNat = npi.toNat + 1 + t.toNat * blk.toNat :=
    (bv32_add_toNat_lt (a := npi + 1#32) (b := t * blk) (by rw [ha, htbn]; omega)).trans
      (by rw [ha, htbn])
  have hc : (npi + 1#32 + t * blk + blk).toNat = npi.toNat + 1 + t.toNat * blk.toNat + blk.toNat :=
    (bv32_add_toNat_lt (a := npi + 1#32 + t * blk) (b := blk) (by rw [hb]; omega)).trans
      (by rw [hb])
  have hd : (npi + 1#32 + t * blk + blk - 1#32).toNat =
      npi.toNat + 1 + t.toNat * blk.toNat + blk.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hc, h1]; omega)), hc, h1]
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', BitVec.toNat_mul, h2, hd,
    Nat.mod_eq_of_lt (by omega)]

private theorem bmc_frame_arith_bounds {I L A C M k t npi blk : Nat}
    (hMmax : M ≤ 67108862) (hMdef : M = I + L + A) (htk : t ≤ k) (hkO : k + 1 ≤ 1048576)
    (hNodes : npi + 1 + (k + 1) * blk < 67108864)
    (hNpi : npi = (k + 1) * I + L) (hBlk : blk = A + C + 1) :
    I + L < 2 ^ 32 ∧ 2 * A + 1 < 2 ^ 32 ∧ 2 * C + 1 < 2 ^ 32 ∧
      t * I + 1 < 2 ^ 26 ∧ t * blk + blk + npi + 1 < 2 ^ 26 := by
  have hIle : t * I ≤ (k + 1) * I := Nat.mul_le_mul_right _ (by omega)
  have hTBlk : t * blk + blk ≤ (k + 1) * blk := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hBlkLe : blk ≤ (k + 1) * blk := Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem bmc_frame_post {Q : Tup Val [i32] → Mem 64 → Prop}
    {cx bx : BitVec 64} {s : WcCtxState} {b : BmcCtxState} {gm : Aiger19} {i k : Nat}
    {t g : BitVec 32} {lnPtr lmPtr : BitVec 64} {dst0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hA : gm.base.A = s.A.toNat) (hC : gm.cons.size = s.C.toNat)
    (hI : gm.base.I = s.I.toNat) (hL : gm.base.L = s.L.toNat)
    (hNpi' : b.n_pi.toNat = (k + 1) * gm.base.I + gm.base.L)
    (hBlk' : b.blk.toNat = gm.base.A + gm.cons.size + 1)
    (hProp : b.prop.toNat = i) (hAndsSz : gm.base.ands.size = s.A.toNat)
    (hBlk : Bmc.blk gm = b.blk.toNat)
    (hTB : t.toNat * b.blk.toNat + b.blk.toNat + b.n_pi.toNat + 1 < 2 ^ 26)
    (hTBN : (t * b.blk).toNat = t.toNat * b.blk.toNat)
    (hBaseN : (b.n_pi + 1 + t * b.blk).toNat = b.n_pi.toNat + 1 + t.toNat * b.blk.toNat)
    (hPibN : (1 + t * s.I).toNat = 1 + t.toNat * s.I.toNat)
    (hTakeLen : (List.take (2 * s.A.toNat) dst0).length = 2 * s.A.toNat)
    (hGA : bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk) +
        BitVec.ofNat 64 (4 * (dst0.take (2 * s.A.toNat)).length))
    (hDp : b.gate0 + BitVec.ofNat 64 (8 * (t.toNat * (gm.base.A + gm.cons.size + 1))) =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk))
    (hg : g = (Bmc.guardIn gm k t.toNat).toBitVec)
    (hm : (wcCtxMem cx s ⋆ Eq ((toBmcCtx b).At bx) ⋆
      array (t := i32) s.lnxt (wcU32List gm.base.latchNext) ⋆
      bytesMem s.lrst (wcRstBytes gm.base.latchReset) ⋆
      array (t := i32) s.bad (wcU32List gm.badLits) ⋆
      array (t := i32) s.cons (wcU32List gm.cons) ⋆
      array (t := i32) s.ands (wcAndsFlat gm.base.ands) ⋆
      array (t := i32) lmPtr (wcU32List (Bmc.lmapAt gm k t.toNat)) ⋆
      array (t := i32) lnPtr (wcU32List (gm.base.latchNext.map
        (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
          (b.n_pi + 1 + t * b.blk).toNat))) ⋆
      array (t := i32) (b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk))
        (bmcPairsFlat (Bmc.andGates (Bmc.remap s.I.toNat s.L.toNat
          (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
            (b.n_pi + 1 + t * b.blk).toNat) gm.base.ands)) ⋆
      array (t := i32) (bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat)
        (bmcPairsFlat (Bmc.guardGates s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩
          (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat)
            (1 + t * s.I).toNat (b.n_pi + 1 + t * b.blk).toNat) gm.cons ++
          [(Bmc.guardEnd s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩ s.C.toNat,
            Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat)
              (1 + t * s.I).toNat (b.n_pi + 1 + t * b.blk).toNat
                (gm.badLits.getD b.prop.toNat 0))])) ⋆
      array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t.toNat))
        [2#32 * (b.n_pi + 1#32 + t * b.blk + b.blk - 1#32), 0#32] ⋆ R) m)
    (hQ : ∀ m', (wcCtxMem cx s ⋆ bmcCtxMem bx b ⋆ bmcModelMem s gm ⋆
      array (t := i32) lmPtr (wcU32List (Bmc.lmapAt gm k t.toNat)) ⋆
      array (t := i32) lnPtr (wcU32List (Bmc.lmapAt gm k (t.toNat + 1))) ⋆
      array (t := i32) (b.gate0 + BitVec.ofNat 64 (8 * (t.toNat * Bmc.blk gm)))
        (bmcPairsFlat (Bmc.frameGates gm i k t.toNat)) ⋆
      array (t := i32) (b.out0 + BitVec.ofNat 64 (8 * t.toNat))
        (bmcPairsFlat [(Bmc.outLit gm k t.toNat, (0 : UInt32))]) ⋆ R) m' →
      Q ((Bmc.guardIn gm k (t.toNat + 1)).toBitVec, ()) m') :
    Q ((Bmc.guardEnd s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩ s.C.toNat).toBitVec, ()) m := by
  have hBase' : (b.n_pi + 1 + t * b.blk).toNat = Bmc.base gm k t.toNat := by
    rw [hBaseN, hNpi', hBlk']; rfl
  have hRm : Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
      (b.n_pi + 1 + t * b.blk).toNat = Bmc.remapAt gm k (Bmc.lmapAt gm k t.toNat) t.toNat := by
    unfold Bmc.remapAt Bmc.pib
    rw [hPibN, hBase', ← hI, ← hL]
  have hGE : Bmc.guardEnd s.A.toNat (b.n_pi + 1 + t * b.blk).toNat ⟨g⟩ s.C.toNat =
      Bmc.guardIn gm k (t.toNat + 1) := by
    subst hg; rw [hBase', ← hA, ← hC]; rfl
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
    rw [hRm, hBase', ← hA, ← hC, hProp, ← wcPairsFlat_append]
    simp only [Bmc.frameGates, Bmc.frameAnds, Bmc.frameGuards, Bmc.frameBad, Bmc.guardOut,
      List.append_assoc]
  have hXlen : (bmcPairsFlat (Bmc.andGates (Bmc.remap s.I.toNat s.L.toNat
      (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat (b.n_pi + 1 + t * b.blk).toNat)
        gm.base.ands)).length = (List.take (2 * s.A.toNat) dst0).length := by
    rw [wcPairsFlat_length, hTakeLen]; simp [Bmc.andGates, hAndsSz]
  have hV : (Bmc.outLit gm k t.toNat).toBitVec =
      2#32 * (b.n_pi + 1#32 + t * b.blk + b.blk - 1#32) := by
    rw [Bmc.outLit, show Bmc.base gm k t.toNat = b.n_pi.toNat + 1 + t.toNat * b.blk.toNat from
      by rw [← hBase', hBaseN], hBlk]
    exact bv32_outLit_eq hTB hTBN
  rw [hGE]
  apply hQ
  rw [hX, show Bmc.blk gm = gm.base.A + gm.cons.size + 1 from rfl, hDp,
    ← array_i32_join (p := bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat) (by rw [hGA, hXlen])]
  have hLn : Bmc.lmapAt gm k (t.toNat + 1) = gm.base.latchNext.map
      (Bmc.remap s.I.toNat s.L.toNat (Bmc.lmapAt gm k t.toNat) (1 + t * s.I).toNat
        (b.n_pi + 1 + t * b.blk).toNat) := by
    rw [hRm]; rfl
  have hOutL : bmcPairsFlat [(Bmc.outLit gm k t.toNat, 0)] =
      [2#32 * (b.n_pi + 1#32 + t * b.blk + b.blk - 1#32), 0#32] := by
    simp only [bmcPairsFlat, wcPairsFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil, hV]
    rfl
  rw [hLn, hOutL, bmcCtxMem_eq_At]
  simp only [bmcModelMem, wcModelMem]
  exact wc_sep_of_eq hm (by ac_rfl)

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
  have hMmax' : s.M.toNat ≤ 67108862 := hMmax
  have hkO' : k + 1 ≤ 1048576 := hkO
  have hNodes' : b.n_pi.toNat + 1 + (k + 1) * b.blk.toNat < 67108864 := by
    rw [hNpi, hBlk]; exact hNodes
  have hNpi' : b.n_pi.toNat = (k + 1) * gm.base.I + gm.base.L := hNpi
  have hBlk' : b.blk.toNat = gm.base.A + gm.cons.size + 1 := hBlk
  obtain ⟨hIL0, hA20, hC20, hTI0, hTB⟩ := bmc_frame_arith_bounds (M := gm.base.M)
    (by rw [hM]; exact hMmax') rfl htk hkO' hNodes' hNpi' hBlk'
  have hIL : s.I.toNat + s.L.toNat < 2 ^ 32 := by rw [← hI, ← hL]; exact hIL0
  have hA2 : 2 * s.A.toNat + 1 < 2 ^ 32 := by rw [← hA]; exact hA20
  have hC2 : 2 * s.C.toNat + 1 < 2 ^ 32 := by rw [← hC]; exact hC20
  have hTI : t.toNat * s.I.toNat + 1 < 2 ^ 26 := by rw [← hI]; exact hTI0
  have h1bv : (1 : BitVec 32).toNat = 1 := rfl
  have hPibN : (1 + t * s.I).toNat = 1 + t.toNat * s.I.toNat := by
    have hmul : (t * s.I).toNat = t.toNat * s.I.toNat :=
      bv32_mul_toNat_lt (a := t) (b := s.I)
        (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hTI (by decide)))
    exact (bv32_add_toNat_lt (a := 1) (b := t * s.I)
      (by rw [h1bv, hmul, Nat.add_comm]; exact Nat.lt_trans hTI (by decide))).trans
      (by rw [h1bv, hmul])
  have hTBN : (t * b.blk).toNat = t.toNat * b.blk.toNat :=
    bv32_mul_toNat_lt (a := t) (b := b.blk)
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hTB) (by decide))
  have hBaseN : (b.n_pi + 1 + t * b.blk).toNat = b.n_pi.toNat + 1 + t.toNat * b.blk.toNat := by
    have ha : (b.n_pi + 1).toNat = b.n_pi.toNat + 1 :=
      (bv32_add_toNat_lt (a := b.n_pi) (b := 1) (by
        rw [h1bv]
        have hle : b.n_pi.toNat + 1 ≤ t.toNat * b.blk.toNat + b.blk.toNat + b.n_pi.toNat + 1 := by
          rw [Nat.add_assoc]; exact Nat.le_add_left _ _
        exact Nat.lt_trans (Nat.lt_of_le_of_lt hle hTB) (by decide))).trans (by rw [h1bv])
    exact (bv32_add_toNat_lt (a := b.n_pi + 1) (b := t * b.blk) (by
      rw [ha, hTBN]
      have hle : b.n_pi.toNat + 1 + t.toNat * b.blk.toNat ≤
          t.toNat * b.blk.toNat + b.blk.toNat + b.n_pi.toNat + 1 :=
        (fun x y z : Nat => by omega) (t.toNat * b.blk.toNat) b.blk.toNat b.n_pi.toNat
      exact Nat.lt_trans (Nat.lt_of_le_of_lt hle hTB) (by decide))).trans (by rw [ha, hTBN])
  have hDp : b.gate0 + BitVec.ofNat 64 (8 * (BitVec.toNat t * (gm.base.A + gm.cons.size + 1))) =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    have htbLt : t.toNat * b.blk.toNat < 2 ^ 26 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hTB
    have hlt64 : 8 * (t.toNat * b.blk.toNat) < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left htbLt (by decide)) (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth, hTBN, h8,
      Nat.mod_eq_of_lt (Nat.lt_trans htbLt (by decide)), ← hBlk', Nat.mod_eq_of_lt hlt64]
  have hTakeLe : 2 * s.A.toNat ≤ dst0.length := by
    rw [hDst0, Bmc.blk, ← hA]
    exact Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hTakeLen : (List.take (2 * s.A.toNat) dst0).length = 2 * s.A.toNat := by
    rw [List.length_take, Nat.min_eq_left hTakeLe]
  have hDropLen : (List.drop (2 * s.A.toNat) dst0).length = 2 * (s.C.toNat + 1) := by
    rw [List.length_drop, hDst0, Bmc.blk, ← hA, ← hC]
    exact (fun a c : Nat => by omega) s.A.toNat s.C.toNat
  have hGA : bmcGuardAddr s b (b.n_pi + 1 + t * b.blk).toNat =
      b.gate0 + 8 * BitVec.setWidth 64 (t * b.blk) +
        BitVec.ofNat 64 (4 * (dst0.take (2 * s.A.toNat)).length) := by
    rw [hTakeLen, ← hDp, ptr_add_ofNat_assoc]
    unfold bmcGuardAddr
    congr 2
    rw [hBaseN, ← hBlk']
    exact (fun n x a : Nat => by omega) b.n_pi.toNat (t.toNat * b.blk.toNat) s.A.toNat
  rw [show Bmc.blk gm = gm.base.A + gm.cons.size + 1 from rfl] at hm
  rw [hDp, ← List.take_append_drop (2 * s.A.toNat) dst0, ← array_i32_join hGA] at hm
  simp only [bmcModelMem, wcModelMem] at hm
  simp only [wcCtxMem_eq_At, bmcCtxMem_eq_At] at hm
  have hPB : b.prop.toNat < gm.badLits.size := by rw [hProp]; exact hiB
  have hB1 : b.n_pi.toNat + 1 ≤ (b.n_pi + 1 + t * b.blk).toNat := by
    rw [hBaseN]; exact Nat.le_add_right _ _
  have hB2 : (b.n_pi + 1 + t * b.blk).toNat - b.n_pi.toNat - 1 + s.A.toNat < 2 ^ 32 := by
    rw [hBaseN, show b.n_pi.toNat + 1 + t.toNat * b.blk.toNat - b.n_pi.toNat - 1 =
      t.toNat * b.blk.toNat from (fun a b : Nat => by omega) b.n_pi.toNat (t.toNat * b.blk.toNat)]
    have haLe : s.A.toNat ≤ b.blk.toNat := by
      rw [hBlk', ← hA]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_left haLe _)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hTB))
      (by decide)
  clear hMmax' hkO' hNodes' hIL0 hA20 hC20 hTI0 hTakeLe h1bv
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
      obtain ⟨x0, x1, rfl⟩ := list_eq_two hOut0
      simp only [Nat.reduceDiv, List.set_cons_zero, List.set_cons_succ] at hm
      exact bmc_frame_post (cx := cx) (bx := bx) (lnPtr := lnPtr) (lmPtr := lmPtr) (R := R)
        hA hC hI hL hNpi' hBlk' hProp hAndsSz hBlk'.symm hTB hTBN hBaseN hPibN hTakeLen hGA hDp
        hg (by simp only [Array.getD, hPB, ↓reduceDIte] at hm ⊢; exact wc_sep_of_eq hm (by ac_rfl))
        hQ

end LeanQbe.T.Examples.Cec.Bmc.Proofs
