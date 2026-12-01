/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsShiftMulExterns
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shift_var
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.ShiftHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_blast_shift_var` (`Proofs.OpsShiftMul.bv_blast_shift_var`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem shiftVar_sbit_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mJ : Mem 64}
    {h : BitVec 64} {aOff w bOff nw op : BitVec 32} {p j : Nat} {dist : BitVec 32}
    {hdr0 hdrJ : BVHdrState} {g0 gJ : Aig} {awJ : List (BitVec 64)}
    {htJ lp0 lpJ : List (BitVec 32)} {R : Mem 64 → Prop} {J_sb : Cont [i32]}
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hw_pos : 0 < w.toNat) (hp2 : 2 ^ p < w.toNat) (hj_lt : j < w.toNat)
    (hj32 : (BitVec.ofNat 32 j).toNat = j) (hdist : dist.toNat = 2 ^ p)
    (hlpJ_len : lpJ.length = lp0.length) (_hfrJ : hdr0.OpsFrame hdrJ)
    (hwf_outJ : SliceLitsWf gJ lpJ hdr0.lits_len.toNat w.toNat)
    (hev_outJ : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
      evalPoolSlice gJ ρ lpJ hdr0.lits_len.toNat w.toNat = bvShiftCur op va vb p)
    (hmJ : (bvHdrMem h hdrJ ⋆ array64 hdrJ.aig_ptr awJ ⋆
      array (t := i32) hdrJ.ht_ptr htJ ⋆ array (t := i32) hdr0.lits_ptr lpJ ⋆ R) mJ)
    (hJ_sb : ∀ (s : BitVec 32),
      ((s >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) →
      (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
        SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
        SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
        gJ.evalLit ρ (UInt32.ofBitVec s) =
          if op = 19#32 then
            if 2 ^ p ≤ j then (bvShiftCur op va vb p).getLsbD (j - 2 ^ p) else false
          else if op = 20#32 then
            if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p) else false
          else
            if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p)
            else (bvShiftCur op va vb p).getLsbD (w.toNat - 1)) →
      J_sb (s, ()) mJ) :
    wp Γ Q X (shiftVarSbitExpr w op hdr0.lits_len hdr0.lits_ptr
      (BitVec.ofNat 32 j) dist J_sb) mJ := by
  let SbitP : BitVec 32 → Prop := fun s =>
    ((s >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
    (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
      gJ.evalLit ρ (UInt32.ofBitVec s) =
        if op = 19#32 then
          if 2 ^ p ≤ j then (bvShiftCur op va vb p).getLsbD (j - 2 ^ p) else false
        else if op = 20#32 then
          if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p) else false
        else
          if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p)
          else (bvShiftCur op va vb p).getLsbD (w.toNat - 1))
  dsimp only [shiftVarSbitExpr, svCmp, svBin, svLoadLit, svZext, svAdd64]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hop19 : op = 19#32 := by bv_omega
        refine shift1_wp_join1_fwd (Inv := fun s m => SbitP s ∧ m = mJ)
          (fun s m ⟨h1, hm⟩ => hm ▸ hJ_sb s h1.1 h1.2) ?_
        intro J_sb' hJ_sb'
        sym =>
          fsteps
          · ftactic =>
              have hge_dist : 2 ^ p ≤ j := by bv_omega
              have hidx_sw : (hdr0.lits_len + (BitVec.ofNat 32 j - dist)).toNat =
                  hdr0.lits_len.toNat + (j - 2 ^ p) := by
                have hj_sub : (BitVec.ofNat 32 j - dist).toNat = j - 2 ^ p := by bv_omega
                rw [BitVec.toNat_add, hj_sub,
                  Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
              have hidx_bd : (hdr0.lits_len + (BitVec.ofNat 32 j - dist)).toNat <
                  lpJ.length := by rw [hidx_sw, hlpJ_len, hcap0]; omega
              sym =>
                fsteps
                ftactic =>
                  have hsb := shiftVar_sbit_idx_lit hwf_outJ hev_outJ
                    (by rw [hlpJ_len, hcap0]; omega) (by omega : j - 2 ^ p < w.toNat)
                    (Or.inl ⟨hop19, hge_dist, rfl⟩)
                  have hget : lpJ[(hdr0.lits_len + (BitVec.ofNat 32 j - dist)).toNat]'hidx_bd =
                      lpJ[hdr0.lits_len.toNat + (j - 2 ^ p)]'(by rw [hlpJ_len, hcap0]; omega) := by
                    congr 1
                  rw [hget]
                  exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩
          · ftactic =>
              have hlt_dist : ¬ 2 ^ p ≤ j := by bv_omega
              have hsb : SbitP 0#32 :=
                shiftVar_sbit_zero_lit (Or.inl ⟨hop19, hlt_dist⟩) (Or.inl hop19)
              exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩
    · ftactic =>
        have hop_ne19 : op ≠ 19#32 := by bv_omega
        refine shift1_wp_join1_fwd (Inv := fun s m => SbitP s ∧ m = mJ)
          (fun s m ⟨h1, hm⟩ => hm ▸ hJ_sb s h1.1 h1.2) ?_
        intro J_sb' hJ_sb'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hop20 : op = 20#32 := by bv_omega
              have hw_sub : (w - dist).toNat = w.toNat - 2 ^ p := by bv_omega
              refine shift1_wp_join1_fwd (Inv := fun s m => SbitP s ∧ m = mJ) hJ_sb' ?_
              intro J_sb'' hJ_sb''
              sym =>
                fsteps
                · ftactic =>
                    have hj_wdist : j < w.toNat - 2 ^ p := by bv_omega
                    have hidx_sw : (hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat =
                        hdr0.lits_len.toNat + (j + 2 ^ p) := by
                      rw [BitVec.toNat_add, BitVec.toNat_add, hj32, hdist,
                        Nat.mod_eq_of_lt (by have := w.isLt; omega),
                        Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                    have hidx_bd : (hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat <
                        lpJ.length := by rw [hidx_sw, hlpJ_len, hcap0]; omega
                    sym =>
                      fsteps
                      ftactic =>
                        have hsb := shiftVar_sbit_idx_lit hwf_outJ hev_outJ
                          (by rw [hlpJ_len, hcap0]; omega) (by omega : j + 2 ^ p < w.toNat)
                          (Or.inr (Or.inl ⟨hop_ne19, hop20, hj_wdist, rfl⟩))
                        have hget :
                            lpJ[(hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat]'hidx_bd =
                            lpJ[hdr0.lits_len.toNat + (j + 2 ^ p)]'(by
                              rw [hlpJ_len, hcap0]; omega) := by
                          congr 1
                        rw [hget]
                        exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩
                · ftactic =>
                    have hj_ge : ¬ j < w.toNat - 2 ^ p := by bv_omega
                    have hsb : SbitP 0#32 :=
                      shiftVar_sbit_zero_lit (Or.inr ⟨hop_ne19, hj_ge⟩) (Or.inr hop20)
                    exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩
          · ftactic =>
              have hop_ne20 : op ≠ 20#32 := by bv_omega
              have hw_sub : (w - dist).toNat = w.toNat - 2 ^ p := by bv_omega
              refine shift1_wp_join1_fwd (Inv := fun s m => SbitP s ∧ m = mJ) hJ_sb' ?_
              intro J_sb'' hJ_sb''
              sym =>
                fsteps
                · ftactic =>
                    have hj_wdist : j < w.toNat - 2 ^ p := by bv_omega
                    have hidx_sw : (hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat =
                        hdr0.lits_len.toNat + (j + 2 ^ p) := by
                      rw [BitVec.toNat_add, BitVec.toNat_add, hj32, hdist,
                        Nat.mod_eq_of_lt (by have := w.isLt; omega),
                        Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                    have hidx_bd : (hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat <
                        lpJ.length := by rw [hidx_sw, hlpJ_len, hcap0]; omega
                    sym =>
                      fsteps
                      ftactic =>
                        have hsb := shiftVar_sbit_idx_lit hwf_outJ hev_outJ
                          (by rw [hlpJ_len, hcap0]; omega) (by omega : j + 2 ^ p < w.toNat)
                          (Or.inr (Or.inr (Or.inl ⟨hop_ne19, hop_ne20, hj_wdist, rfl⟩)))
                        have hget :
                            lpJ[(hdr0.lits_len + (BitVec.ofNat 32 j + dist)).toNat]'hidx_bd =
                            lpJ[hdr0.lits_len.toNat + (j + 2 ^ p)]'(by
                              rw [hlpJ_len, hcap0]; omega) := by
                          congr 1
                        rw [hget]
                        exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩
                · ftactic =>
                    have hj_ge : ¬ j < w.toNat - 2 ^ p := by bv_omega
                    have hidx_sw : (hdr0.lits_len + (w - 1#32)).toNat =
                        hdr0.lits_len.toNat + (w.toNat - 1) := by
                      rw [BitVec.toNat_add,
                        show (w - 1#32).toNat = w.toNat - 1 from shift1_sub1_toNat hw_pos,
                        Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                    have hidx_bd : (hdr0.lits_len + (w - 1#32)).toNat <
                        lpJ.length := by rw [hidx_sw, hlpJ_len, hcap0]; omega
                    sym =>
                      fsteps
                      ftactic =>
                        have hsb := shiftVar_sbit_idx_lit hwf_outJ hev_outJ
                          (by rw [hlpJ_len, hcap0]; omega) (by omega : w.toNat - 1 < w.toNat)
                          (Or.inr (Or.inr (Or.inr ⟨hop_ne19, hop_ne20, hj_ge, rfl⟩)))
                        have hget :
                            lpJ[(hdr0.lits_len + (w - 1#32)).toNat]'hidx_bd =
                            lpJ[hdr0.lits_len.toNat + (w.toNat - 1)]'(by
                              rw [hlpJ_len, hcap0]; omega) := by
                          congr 1
                        rw [hget]
                        exact ⟨⟨hsb.1, hsb.2⟩, rfl⟩

private theorem shiftVar_inner_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mP : Mem 64}
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hCopy : Γ.Has "bv_copy_lits" bvCopyLitsSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff w bOff nw op cond dist : BitVec 32} {p : Nat}
    {hdr0 hdrP : BVHdrState} {g0 gP : Aig} {awP : List (BitVec 64)}
    {htP lp0 lpP : List (BitVec 32)} {R : Mem 64 → Prop} {J_ac : Cont []}
    (_hoom0 : hdr0.oom = 0#32)
    (_hop_t : decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true)
    (hop_disj : op = 19#32 ∨ op = 20#32 ∨ op = 21#32)
    (_hsla : sliceOkBool hdr0 aOff w = true) (_hslb : sliceOkBool hdr0 bOff nw = true)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hl2_eq : (hdr0.lits_len + w + w).toNat = hdr0.lits_len.toNat + w.toNat + w.toNat)
    (hw_pos : 0 < w.toNat) (hp_lt : p < nw.toNat) (hp_lt32 : p < 32) (hp2_lt : 2 ^ p < w.toNat)
    (hb_hi : bOff.toNat + nw.toNat ≤ hdr0.lits_len.toNat)
    (hdist : dist.toNat = 2 ^ p)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat nw.toNat)
    (hinvP : ShiftPhase2Inv aOff w bOff nw op hdr0 g0 lp0 R (p, hdrP, gP, awP, htP, lpP) mP h)
    (hcond_eq : cond = lp0.getD (bOff.toNat + p) 0#32)
    (hJ_ac : ∀ (mN : Mem 64), (∃ hdrN gN awN htN lpN,
      ShiftPhase2Inv aOff w bOff nw op hdr0 g0 lp0 R (p + 1, hdrN, gN, awN, htN, lpN) mN h) →
      J_ac () mN)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ q < hdr0.lits_len.toNat, litsPool'.getD q 0#32 = lp0.getD q 0#32) →
      (hdr0.oom ≠ 0#32 ∨ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff nw = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff nw = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (bvShiftSem op va vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (shiftVarInnerExpr h w op hdr0.lits_len hdr0.lits_ptr
      (hdr0.lits_len + w) (hdr0.lits_len + w) cond dist J_ac) mP := by
  subst hcond_eq
  rcases hinvP with ⟨hp_nw, hp_32, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP,
    hevP, hmP⟩
  dsimp only [shiftVarInnerExpr, svCmp, svBin, svAddrLit, svLoadLit, svLoadOom, svZext, svAdd64]
  refine wp_while_state (α := Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
      List (BitVec 32))
    (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => w.toNat - j)
    (fun st mJ => ShiftInnerInv aOff w bOff nw op hdr0 g0 lp0 R p st mJ h) ?_ ?_
  · intro J_in hJ_in
    sym =>
      fsteps
      ftactic =>
        exact hJ_in (0, hdrP, gP, awP, htP, lpP) mP
          ⟨Nat.zero_le _, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP, hevP,
            fun _ h0 => absurd h0 (Nat.not_lt_zero _),
            fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _), by framecalc⟩
  · intro J_in ⟨j, hdrJ, gJ, awJ, htJ, lpJ⟩ mJ hinvJ ih_in
    have hj_w := hinvJ.1
    have hj32 : (BitVec.ofNat 32 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j < w.toNat := by bv_omega
          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_outJ,
            hev_outJ, hwf_tmpJ, hev_tmpJ, hmJ⟩
          refine wp_join_state (α := BitVec 32) (fun s => (s, ()))
            (fun sbit mSb =>
              ((sbit >>> 1).toNat < gJ.A + 1 + gJ.nodes.size) ∧
              (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
                SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
                SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
                gJ.evalLit ρ (UInt32.ofBitVec sbit) =
                  if op = 19#32 then
                    if 2 ^ p ≤ j then (bvShiftCur op va vb p).getLsbD (j - 2 ^ p) else false
                  else if op = 20#32 then
                    if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p)
                    else false
                  else
                    if j < w.toNat - 2 ^ p then (bvShiftCur op va vb p).getLsbD (j + 2 ^ p)
                    else (bvShiftCur op va vb p).getLsbD (w.toNat - 1)) ∧ mSb = mJ) ?_ ?_
          · intro _ sbit mSb ⟨hsbit_bd, hsbit_ev, hmSb⟩; subst hmSb
            have htmpj_sw : (hdr0.lits_len + w + BitVec.ofNat 32 j).toNat =
                hdr0.lits_len.toNat + w.toNat + j := by
              rw [BitVec.toNat_add, hl1_eq, hj32,
                Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
            have houtj_sw : (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
                hdr0.lits_len.toNat + j := by
              rw [BitVec.toNat_add, hj32,
                Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
            have hout_bd : (hdr0.lits_len + BitVec.ofNat 32 j).toNat < lpJ.length :=
              by rw [houtj_sw, hlpJ_len, hcap0]; omega
            have hout_ag :
                lpJ[(hdr0.lits_len + BitVec.ofNat 32 j).toNat]'hout_bd =
                lpJ.getD (hdr0.lits_len.toNat + j) 0#32 := by
              rw [← ops_getD_eq_getElem lpJ 0#32 hout_bd, houtj_sw]
            have hwf_condJ : ((lp0.getD (bOff.toNat + p) 0#32) >>> 1).toNat <
                gJ.A + 1 + gJ.nodes.size := by
              have hsz : g0.A + 1 + g0.nodes.size ≤ gJ.A + 1 + gJ.nodes.size := by
                have := hextJ.1; have := hextJ.2.1; omega
              exact Nat.lt_of_lt_of_le (hwfb0 p hp_lt) hsz
            sym =>
              fsteps
              ftactic =>
                c0_hcall hIte
                refine ⟨hdrJ, gJ, awJ, htJ, array (t := i32) hdr0.lits_ptr lpJ ⋆ R, haigJ,
                  fun _ => ⟨by rw [haigJ.aig_len_eq]; exact hwf_condJ,
                    by rw [haigJ.aig_len_eq]; exact hsbit_bd,
                    by rw [hout_ag, haigJ.aig_len_eq]; exact hwf_outJ j hj_lt⟩,
                  by framecalc, ?_⟩
                intro ret hdrN gN awN htN mN hfrN hextN _ haigN hoomN _ hevN hmN
                have hfr0N := hfrJ.trans hfrN.mono
                have hext0N := Aig.extends_trans hextJ hextN
                have hlenN : hdrN.lits_len = hdr0.lits_len + w + w := hfrN.lits_len.trans hlenJ
                sym =>
                  fsteps
                  · ftactic =>
                      have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                      have hlenN_n :
                          hdrN.lits_len.toNat = hdr0.lits_len.toNat + w.toNat + w.toNat := by
                        rw [hlenN, hl2_eq]
                      have hrel_bd : (hdr0.lits_len + w).toNat ≤ hdrN.lits_len.toNat := by
                        rw [hl1_eq, hlenN_n]; omega
                      fcall hRel
                      sym =>
                        fsteps
                        ftactic =>
                          have hfrO : hdr0.OpsFrame { hdrN with lits_len := hdr0.lits_len + w } :=
                            hfr0N.with_lits_len (hdr0.lits_len + w)
                          have haigO := shift1_aigInv_with_lits_len haigN (hdr0.lits_len + w)
                          exact shiftVar_oom_close
                            (hdr' := { hdrN with lits_len := hdr0.lits_len + w })
                            (lp' := lpJ.set (hdr0.lits_len.toNat + w.toNat + j) ret)
                            hfrO hext0N haigO (by simp [hlpJ_len])
                            (by dsimp only; rw [hl1_eq]; omega)
                            (by dsimp only; rw [hl1_eq, hfr0N.lits_cap]; omega)
                            (fun q hq => by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                                ← List.getD_eq_getElem?_getD]
                              exact hpreJ q hq)
                            hoom_ne (by
                              dsimp only
                              rw [show array (t := i32) hdrN.lits_ptr
                                    (lpJ.set (hdr0.lits_len.toNat + w.toNat + j) ret) =
                                  array (t := i32) hdr0.lits_ptr
                                    (lpJ.set (hdr0.lits_len.toNat + w.toNat + j) ret) from
                                congrArg (array (t := i32) · _) hfr0N.lits_ptr, ← htmpj_sw]
                              framecalc) hQ
                  · ftactic =>
                      have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                      obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                      rw [haigN.aig_len_eq] at hret_bd
                      have hstep := shiftVar_ite_step_ok hlpJ_len hpreJ hwfb0 hp_lt hwf_outJ
                        hev_outJ hwf_tmpJ hev_tmpJ hj_lt hop_disj hp2_lt
                        (by rw [hlpJ_len, hcap0]; omega) hextN hret_bd hsbit_ev
                        (fun ρ => by rw [hret_ev ρ, hout_ag]) rfl hextJ
                        (by rw [hcap0]; omega)
                      rw [shift1_bv32_succ_add (by have := w.isLt; omega)]
                      exact ih_in (j + 1, hdrN, gN, awN, htN, _) _ (by dsimp only; omega)
                        ⟨by omega, hfr0N, hext0N, haigN, hoomN0, hlenN, hstep.1, hstep.2.1,
                          hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2,
                          by rw [← htmpj_sw]; framecalc⟩
          · intro J_sb hJ_sb
            exact shiftVar_sbit_wp hcap0 hfit1 hw_pos hp2_lt hj_lt hj32 hdist hlpJ_len hfrJ
              hwf_outJ hev_outJ hmJ fun s hb he => hJ_sb s mJ ⟨hb, he, rfl⟩
      · ftactic =>
          have hj_eq : j = w.toNat := by bv_omega
          subst hj_eq
          rcases hinvJ with ⟨_, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_outJ,
            hev_outJ, hwf_tmpJ, hev_tmpJ, hmJ⟩
          have hlt_cap : lpJ.length < 2 ^ 32 := by rw [hlpJ_len, hcap0]; exact hdr0.lits_cap.isLt
          have hdst_bd : hdr0.lits_len.toNat + w.toNat ≤ lpJ.length := by
            rw [hlpJ_len, hcap0]; omega
          have hsrc_bd : (hdr0.lits_len + w).toNat + w.toNat ≤ lpJ.length := by
            rw [hl1_eq, hlpJ_len, hcap0]; omega
          have hdisj : hdr0.lits_len.toNat + w.toNat ≤ (hdr0.lits_len + w).toNat ∨
              (hdr0.lits_len + w).toNat + w.toNat ≤ hdr0.lits_len.toNat :=
            Or.inl (by rw [hl1_eq]; exact Nat.le_refl _)
          c0_hcall hCopy
          refine ⟨hdrJ, lpJ, array64 hdrJ.aig_ptr awJ ⋆ array (t := i32) hdrJ.ht_ptr htJ ⋆ R,
            hlt_cap, hdst_bd, hsrc_bd, hdisj, by rw [hfrJ.lits_ptr]; framecalc, ?_⟩
          intro lpN mN hlpN_len houtN hinN hmN
          sym =>
            fsteps
            ftactic =>
              exact ⟨hdrJ, gJ, awJ, htJ, lpN, shiftInnerInv_to_phase2 hp_lt hp_lt32
                ⟨Nat.le_refl _, hfrJ, hextJ, haigJ, hoomJ, hlenJ, hlpJ_len, hpreJ, hwf_outJ,
                  hev_outJ, hwf_tmpJ, hev_tmpJ, hmJ⟩
                hlpN_len houtN (by rw [hl1_eq] at hinN; exact hinN) (by framecalc)⟩

private theorem shiftVar_phase2_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {m2 : Mem 64}
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hCopy : Γ.Has "bv_copy_lits" bvCopyLitsSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff w bOff nw op : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)}
    {ht0 lp0 lp1 : List (BitVec 32)} {R : Mem 64 → Prop} {J_fin : Cont [i32]}
    (hoom0 : hdr0.oom = 0#32)
    (hop_t : decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true)
    (hop_disj : op = 19#32 ∨ op = 20#32 ∨ op = 21#32)
    (hsla : sliceOkBool hdr0 aOff w = true) (hslb : sliceOkBool hdr0 bOff nw = true)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hw_pos : 0 < w.toNat) (hnw_pos : 0 < nw.toNat)
    (hb_hi : bOff.toNat + nw.toNat ≤ hdr0.lits_len.toNat)
    (hfr1 : hdr0.OpsFrame { hdr0 with lits_len := hdr0.lits_len + w })
    (haig1 : AigInv { hdr0 with lits_len := hdr0.lits_len + w } g0 aw0 ht0)
    (hlp1_len : lp1.length = lp0.length)
    (hout1 : ∀ p, p < hdr0.lits_len.toNat ∨ hdr0.lits_len.toNat + w.toNat ≤ p →
      lp1.getD p 0#32 = lp0.getD p 0#32)
    (hwfc1 : SliceLitsWf g0 lp1 hdr0.lits_len.toNat w.toNat)
    (hev1 : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
      evalPoolSlice g0 ρ lp1 hdr0.lits_len.toNat w.toNat = bvShiftCur op va vb 0)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat nw.toNat)
    (hm2 : (bvHdrMem h { hdr0 with lits_len := hdr0.lits_len + w } ⋆
      (array64 hdr0.aig_ptr aw0 ⋆ array (t := i32) hdr0.ht_ptr ht0 ⋆
        array (t := i32) hdr0.lits_ptr lp1 ⋆ R)) m2)
    (hJ_fin : ∀ st m', ShiftStageInv aOff w bOff nw op hdr0 g0 lp0 R st m' h →
      J_fin (BitVec.ofNat 32 st.1, ()) m')
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ q < hdr0.lits_len.toNat, litsPool'.getD q 0#32 = lp0.getD q 0#32) →
      (hdr0.oom ≠ 0#32 ∨ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff nw = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff nw = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (bvShiftSem op va vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (shiftVarPhase2Expr h w bOff nw op hdr0.lits_len hdr0.lits_ptr J_fin) m2 := by
  dsimp only [shiftVarPhase2Expr, svCmp, svBin, svDist64, svZext, svShl64, svTrunc, svLoadLit,
    svLoadOom, svAdd64]
  fcall hMark
  fcall hAlloc
  by_cases hfit2 : w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat
  · have hcond2 :
        { hdr0 with lits_len := hdr0.lits_len + w }.oom = 0#32 ∧
        { hdr0 with lits_len := hdr0.lits_len + w }.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
        w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat :=
      ⟨hoom0, by rw [hl1_eq]; omega, hfit2⟩
    have hfr2 := hfr1.trans (ops_lits_alloc_ok_frame { hdr0 with lits_len := hdr0.lits_len + w } w)
    have haig2 := shift1_aigInv_with_lits_len haig1 (hdr0.lits_len + w + w)
    have hl2_eq : (hdr0.lits_len + w + w).toNat = hdr0.lits_len.toNat + w.toNat + w.toNat := by
      rw [BitVec.toNat_add, hl1_eq, Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
    dsimp only
    rw [ite_eq_left (by simpa using hcond2)]
    intro m2' hm2'
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_while_state (ts := [i32])
          (α := Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
            List (BitVec 32))
          (fun (p, _) => (BitVec.ofNat 32 p, ())) (fun (p, _) => nw.toNat - p)
          (fun st mP => ShiftPhase2Inv aOff w bOff nw op hdr0 g0 lp0 R st mP h) ?_ ?_
        · intro J_w hJ_w
          sym =>
            fsteps
            ftactic =>
              exact hJ_w (0, { hdr0 with lits_len := hdr0.lits_len + w + w }, g0, aw0, ht0, lp1) _
                ⟨Nat.zero_le _, by decide, hfr2, shift1_aig_le_self g0, haig2, hoom0, rfl,
                  hlp1_len, fun q hq => hout1 q (Or.inl hq), hwfc1, hev1, by framecalc⟩
        · intro J_w ⟨p, hdrP, gP, awP, htP, lpP⟩ mP hinvP ih_w
          have hp_nw := hinvP.1
          have hp32_tn : (BitVec.ofNat 32 p).toNat = p := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nw.isLt; omega)]
          refine wp_join0 (fun mR => ∃ hdrR gR awR htR lpR,
              (p < nw.toNat → w.toNat ≤ 2 ^ p) ∧
              ShiftPhase2Inv aOff w bOff nw op hdr0 g0 lp0 R (p, hdrR, gR, awR, htR, lpR)
                mR h) ?_ ?_
          · intro _ mR ⟨hdrR, gR, awR, htR, lpR, hpwR, hinvR⟩
            have hlenR_n : hdrR.lits_len.toNat = hdr0.lits_len.toNat + w.toNat + w.toNat := by
              rw [hinvR.2.2.2.2.2.2.1, hl2_eq]
            have hrel_bd : (hdr0.lits_len + w).toNat ≤ hdrR.lits_len.toNat := by
              rw [hl1_eq, hlenR_n]; omega
            have hmR : (bvHdrMem h hdrR ⋆ array64 hdrR.aig_ptr awR ⋆
                array (t := i32) hdrR.ht_ptr htR ⋆ array (t := i32) hdrR.lits_ptr lpR ⋆ R) mR := by
              rw [hinvR.2.2.1.lits_ptr]
              exact hinvR.2.2.2.2.2.2.2.2.2.2.2
            fcall hRel
            sym =>
              fsteps
              ftactic =>
                simp only [ite_eq_left hrel_bd] at hm
                exact hJ_fin (p, { hdrR with lits_len := hdr0.lits_len + w }, gR, awR, htR, lpR)
                  _ (shiftStageInv_of_rel hpwR hinvR (by
                    rw [show array (t := i32) hdr0.lits_ptr lpR =
                        array (t := i32) hdrR.lits_ptr lpR from
                      congrArg (array (t := i32) · lpR) hinvR.2.2.1.lits_ptr.symm]
                    framecalc))
          · intro J_rel hJ_rel
            rcases hinvP with ⟨_, hp_32, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP,
              hevP, hmP⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hp_lt : p < nw.toNat := by
                    have h1 : p % 2 ^ 32 < nw.toNat := ‹_›
                    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_nw nw.isLt)] at h1; exact h1
                  have hp_lt32 : p < 32 := by
                    have h1 : p % 2 ^ 32 < BitVec.toNat 32 := ‹_›
                    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_nw nw.isLt)] at h1; exact h1
                  have hp2_lt : 2 ^ p < w.toNat := by
                    have h1 : (1#64 <<< (p % 2 ^ 32 % 2 ^ 64 % 64)).toNat < w.toNat % 2 ^ 64 := ‹_›
                    have hp_mod : p % 2 ^ 32 % 2 ^ 64 % 64 = p := by omega
                    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                      show (1#64 : BitVec 64).toNat = 1 from rfl, hp_mod, Nat.one_mul,
                      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
                      Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))] at h1
                    exact h1
                  have hdist := shift1_dist_toNat hp_lt32
                  have hb_sw : ((bOff + BitVec.ofNat 32 p).setWidth 64).toNat =
                      bOff.toNat + p := by
                    rw [bv32_setWidth64_toNat, BitVec.toNat_add, hp32_tn,
                      Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                  have hb_bd : ((bOff + BitVec.ofNat 32 p).setWidth 64).toNat <
                      lpP.length := by rw [hb_sw, hlpP_len, hcap0]; omega
                  refine wp_join0 (fun mN => ∃ hdrN gN awN htN lpN,
                      ShiftPhase2Inv aOff w bOff nw op hdr0 g0 lp0 R
                        (p + 1, hdrN, gN, awN, htN, lpN) mN h) ?_ ?_
                  · intro _ mN ⟨hdrN, gN, awN, htN, lpN, hinvN⟩
                    sym =>
                      fsteps
                      ftactic =>
                        rw [shift1_bv32_succ_add (by have := nw.isLt; omega)]
                        exact ih_w (p + 1, hdrN, gN, awN, htN, lpN) mN (by dsimp only; omega) hinvN
                  · intro J_ac hJ_ac
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hcond_eq :
                              lpP[((bOff + BitVec.ofNat 32 p).setWidth 64).toNat]'hb_bd =
                                lp0.getD (bOff.toNat + p) 0#32 := by
                            rw [← ops_getD_eq_getElem lpP 0#32 hb_bd, hb_sw]
                            exact hpreP _ (by omega)
                          exact shiftVar_inner_wp hRel hCopy hIte hoom0 hop_t hop_disj hsla hslb
                            hcap0 hfit1 hfit2 hl1_eq hl2_eq hw_pos hp_lt hp_lt32 hp2_lt hb_hi
                            hdist hwfb0
                            ⟨hp_nw, hp_32, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP,
                              hwfP, hevP, hmP⟩
                            hcond_eq hJ_ac hQ
                      · ftactic =>
                          have hcond0' : lpP.getD (bOff.toNat + p) 0#32 = 0#32 := by
                            rw [← Nat.mod_eq_of_lt (show bOff.toNat + p < 2 ^ 32 by
                                have := hdr0.lits_cap.isLt; omega),
                              ops_getD_eq_getElem lpP 0#32 (by
                                rw [Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega),
                                  hlpP_len, hcap0]
                                omega)]
                            exact hc
                          exact ⟨hdrP, gP, awP, htP, lpP,
                            shiftPhase2Inv_cond_false hp_lt hp_lt32 hp2_lt hop_disj
                              (by rw [hcap0]; omega) hb_hi
                              ⟨hp_nw, hp_32, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP,
                                hwfP, hevP, hmP⟩ hcond0'⟩
              · ftactic =>
                  have hp_lt32 : p < 32 := by
                    have h1 : p % 2 ^ 32 < BitVec.toNat 32 := ‹_›
                    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_nw nw.isLt)] at h1; exact h1
                  have hpw_le : w.toNat ≤ 2 ^ p := by
                    have hp_mod : p % 2 ^ 32 % 2 ^ 64 % 64 = p := by omega
                    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                      show BitVec.toNat (1 : BitVec 64) = 1 from rfl, hp_mod, Nat.one_mul,
                      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
                      Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))] at hc
                    omega
                  exact ⟨hdrP, gP, awP, htP, lpP, fun _ => hpw_le, hp_nw, hp_32, hfrP, hextP,
                    haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP, hevP, hmP⟩
              · ftactic =>
                  have hp_eq32 : p = 32 := by
                    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_nw nw.isLt),
                      show BitVec.toNat (32 : BitVec 32) = 32 from rfl] at hc
                    omega
                  have hpw_le : w.toNat ≤ 2 ^ p := by rw [hp_eq32]; exact Nat.le_of_lt w.isLt
                  exact ⟨hdrP, gP, awP, htP, lpP, fun _ => hpw_le, hp_nw, hp_32, hfrP, hextP,
                    haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP, hevP, hmP⟩
              · ftactic =>
                  have hp_eq : p = nw.toNat := by
                    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp_nw nw.isLt)] at hc; omega
                  exact ⟨hdrP, gP, awP, htP, lpP, fun hlt => absurd hp_eq (Nat.ne_of_lt hlt),
                    hp_nw, hp_32, hfrP, hextP, haigP, hoomP, hlenP, hlpP_len, hpreP, hwfP, hevP,
                    hmP⟩
  · have hcond2 : ¬ ({ hdr0 with lits_len := hdr0.lits_len + w }.oom = 0#32 ∧
        { hdr0 with lits_len := hdr0.lits_len + w }.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
        w.toNat ≤ hdr0.lits_cap.toNat - (hdr0.lits_len + w).toNat) := fun h => hfit2 h.2.2
    have hoom1 : (if { hdr0 with lits_len := hdr0.lits_len + w }.oom ≠ 0#32 then
        { hdr0 with lits_len := hdr0.lits_len + w }.oom else 1#32) = 1#32 :=
      ite_eq_right (fun h => h hoom0)
    dsimp only
    rw [ite_eq_right (fun h => absurd h hcond2)]
    intro m3 hm3
    rw [hoom1] at hm3
    sym =>
      fsteps
      ftactic =>
        fcall hRel
        sym =>
          fsteps
          ftactic =>
            have hfr3 := hfr1.trans
              (ops_lits_pure_guard_oom { hdr0 with lits_len := hdr0.lits_len + w }).2.2.2
            have haig3 := shift1_aigInv_with_oom haig1 1#32
            exact shiftVar_oom_close hfr3 (shift1_aig_le_self g0) haig3 hlp1_len
              (by dsimp only; rw [hl1_eq]; omega) (by dsimp only; rw [hl1_eq]; omega)
              (fun q hq => hout1 q (Or.inl hq)) (show (1#32 : BitVec 32) ≠ 0#32 from by decide)
              (by framecalc) hQ

private theorem shiftVar_fill_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mK : Mem 64}
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff w bOff nw op ah : BitVec 32} {p0 k : Nat}
    {hdr0 hdrK : BVHdrState} {g0 gK : Aig} {awK : List (BitVec 64)}
    {htK lp0 lpS : List (BitVec 32)} {R : Mem 64 → Prop} {J_out2 : Cont []}
    (hop_disj : op = 19#32 ∨ op = 20#32 ∨ op = 21#32)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hw_pos : 0 < w.toNat)
    (hp0_nw : p0 ≤ nw.toNat) (hpw : w.toNat ≤ 2 ^ p0)
    (hlpS_len : lpS.length = lp0.length)
    (hpreS : ∀ q < hdr0.lits_len.toNat, lpS.getD q 0#32 = lp0.getD q 0#32)
    (hdone : k = nw.toNat ∨ ah = 1#32) (hk_hiE : k ≤ nw.toNat)
    (hfrE : hdr0.OpsFrame hdrK) (hextE : g0 ≤ gK) (haigE : AigInv hdrK gK awK htK)
    (hoomE : hdrK.oom = 0#32) (hlenE : hdrK.lits_len = hdr0.lits_len + w)
    (hwf_ahE : (ah >>> 1).toNat < gK.A + 1 + gK.nodes.size)
    (hwf_sE : SliceLitsWf gK lpS hdr0.lits_len.toNat w.toNat)
    (heval_ahE : ∀ (ρ : Nat → Bool) (vb : BitVec nw.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
      gK.evalLit ρ (UInt32.ofBitVec ah) = anyOrBool (fun i => vb.getLsbD i) p0 k)
    (heval_sE : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
      SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
      SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
      evalPoolSlice gK ρ lpS hdr0.lits_len.toNat w.toNat = bvShiftCur op va vb p0)
    (hmE : (bvHdrMem h hdrK ⋆ array64 hdrK.aig_ptr awK ⋆
      array (t := i32) hdrK.ht_ptr htK ⋆ array (t := i32) hdr0.lits_ptr lpS ⋆ R) mK)
    (hJ_out2 : ∀ (xs : Tup Val []) (m : Mem 64),
      ShiftDoneInv aOff w bOff nw op hdr0 g0 lp0 R h m → J_out2 xs m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat → hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ q < hdr0.lits_len.toNat, litsPool'.getD q 0#32 = lp0.getD q 0#32) →
      (hdr0.oom ≠ 0#32 ∨ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff nw = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff nw = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (bvShiftSem op va vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (shiftVarFillExpr h w op hdr0.lits_len hdr0.lits_ptr ah J_out2) mK := by
  dsimp only [shiftVarFillExpr, svCmp, svBin, svAddrLit, svLoadLit, svLoadOom, svZext, svAdd64]
  refine wp_join_state (α := BitVec 32) (fun f => (f, ()))
    (fun f mFl => (f >>> 1).toNat < gK.A + 1 + gK.nodes.size ∧
      (∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
        SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
        SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
        gK.evalLit ρ (UInt32.ofBitVec f) =
          if op = 21#32 then (bvShiftCur op va vb p0).getLsbD (w.toNat - 1)
          else false) ∧ mFl = mK) ?_ ?_
  · intro _ fill mFl ⟨hwf_fl, hev_fl, hmFl⟩; cases hmFl
    have hany_fin := shiftVar_any_fin_eval hdone hk_hiE heval_ahE
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_while_state (α := Nat × BVHdrState × Aig × List (BitVec 64) ×
            List (BitVec 32) × List (BitVec 32))
          (fun (j, _) => (BitVec.ofNat 32 j, ())) (fun (j, _) => w.toNat - j)
          (fun st mL =>
            ShiftFillInv aOff w bOff nw op hdr0 g0 lp0 R p0 ah fill st mL h) ?_ ?_
        · intro J_fl hJ_fl
          sym =>
            fsteps
            ftactic =>
              exact hJ_fl (0, hdrK, gK, awK, htK, lpS) mK
                ⟨Nat.zero_le _, hfrE, hextE, haigE, hoomE, hlenE, hlpS_len, hpreS, hwf_ahE,
                  hwf_fl, hwf_sE, hany_fin, hev_fl, fun ρ va vb i hi hva hvb => by
                    rw [ite_eq_right (by omega), ← evalPoolSlice_getLsbD hi,
                      heval_sE ρ va vb hva hvb],
                  by framecalc⟩
        · intro J_fl ⟨j, hdrL, gL, awL, htL, lpL⟩ mL hinvL ih_fl
          have hj_w := hinvL.1
          have hj32 : (BitVec.ofNat 32 j).toNat = j := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hj_lt : j < w.toNat := by bv_omega
                rcases hinvL with ⟨_, hfrL, hextL, haigL, hoomL, hlenL, hlpL_len, hpreL,
                  hwf_ahL, hwf_flL, hwf_sL, hany_L, hev_flL, hbefL, hmL⟩
                have houtj_sw : (hdr0.lits_len + BitVec.ofNat 32 j).toNat =
                    hdr0.lits_len.toNat + j := by
                  rw [BitVec.toNat_add, hj32,
                    Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                have hout_bd : (hdr0.lits_len + BitVec.ofNat 32 j).toNat <
                    lpL.length := by rw [houtj_sw, hlpL_len, hcap0]; omega
                have hout_ag :
                    lpL[(hdr0.lits_len + BitVec.ofNat 32 j).toNat]'hout_bd =
                    lpL.getD (hdr0.lits_len.toNat + j) 0#32 := by
                  rw [← ops_getD_eq_getElem lpL 0#32 hout_bd, houtj_sw]
                sym =>
                  fsteps
                  ftactic =>
                    c0_hcall hIte
                    refine ⟨hdrL, gL, awL, htL, array (t := i32) hdr0.lits_ptr lpL ⋆ R, haigL,
                      fun _ => ⟨by rw [haigL.aig_len_eq]; exact hwf_ahL,
                        by rw [haigL.aig_len_eq]; exact hwf_flL,
                        by rw [hout_ag, haigL.aig_len_eq]; exact hwf_sL j hj_lt⟩,
                      by framecalc, ?_⟩
                    intro ret hdrN gN awN htN mN hfrN hextN _ haigN hoomN _ hevN hmN
                    have hfr0N := hfrL.trans hfrN.mono
                    have hext0N := Aig.extends_trans hextL hextN
                    have hlenN : hdrN.lits_len = hdr0.lits_len + w := hfrN.lits_len.trans hlenL
                    sym =>
                      fsteps
                      · ftactic =>
                          have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                          exact shiftVar_oom_close
                            (lp' := lpL.set (hdr0.lits_len.toNat + j) ret)
                            hfr0N hext0N haigN (by simp [hlpL_len])
                            (by rw [hlenN, hl1_eq]; omega)
                            (by rw [hlenN, hl1_eq, hfr0N.lits_cap]; omega)
                            (fun q hq => by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                                ← List.getD_eq_getElem?_getD]
                              exact hpreL q hq)
                            hoom_ne (by rw [hfr0N.lits_ptr, ← houtj_sw]; framecalc) hQ
                      · ftactic =>
                          have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                          obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                          rw [haigN.aig_len_eq] at hret_bd
                          have hstep := shiftVar_fill_ite_step_ok hlpL_len hpreL hwf_ahL hwf_flL
                            hwf_sL hany_L hev_flL hbefL hj_lt hw_pos hop_disj hpw
                            (by rw [hlpL_len, hcap0]; omega) hextN hret_bd
                            (fun ρ => by rw [hret_ev ρ, hout_ag]) rfl hp0_nw
                          rw [shift1_bv32_succ_add (by have := w.isLt; omega)]
                          exact ih_fl (j + 1, hdrN, gN, awN, htN, _) _ (by dsimp only; omega)
                            ⟨by omega, hfr0N, hext0N, haigN, hoomN0, hlenN, hstep.1, hstep.2.1,
                              hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
                              hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2,
                              by rw [← houtj_sw]; framecalc⟩
            · ftactic =>
                have hj_eq : j = w.toNat := by bv_omega
                subst hj_eq
                exact shiftFillInv_done hinvL
  · intro J_fl hJ_fl
    sym =>
      fsteps
      · ftactic =>
          have hop21 : op = 21#32 := by bv_omega
          have hwm1_sw : (hdr0.lits_len + (w - 1#32)).toNat =
              hdr0.lits_len.toNat + (w.toNat - 1) := by
            rw [BitVec.toNat_add,
              show (w - 1#32).toNat = w.toNat - 1 from shift1_sub1_toNat hw_pos,
              Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
          have hwm1_bd : (hdr0.lits_len + (w - 1#32)).toNat <
              lpS.length := by rw [hwm1_sw, hlpS_len, hcap0]; omega
          sym =>
            fsteps
            ftactic =>
              have hwm1_eq :
                  lpS[(hdr0.lits_len + (w - 1#32)).toNat]'hwm1_bd =
                  lpS[hdr0.lits_len.toNat + (w.toNat - 1)]'(by
                    rw [hlpS_len, hcap0]; omega) := by
                congr 1
              rw [hwm1_eq]
              refine ⟨by
                rw [← ops_getD_eq_getElem lpS 0#32 (by rw [hlpS_len, hcap0]; omega)]
                exact hwf_sE (w.toNat - 1) (by omega), fun ρ va vb hva hvb => ?_, rfl⟩
              rw [ite_eq_left hop21]
              exact (shiftVar_sbit_in_bounds hwf_sE (heval_sE ρ va vb hva hvb)
                (by rw [hlpS_len, hcap0]; omega) (by omega)).2
      · ftactic =>
          have hop_ne : op ≠ 21#32 := by bv_omega
          exact ⟨SliceLitsWf.zero_shr1 gK, fun ρ _ _ _ _ => by
            change gK.evalLit ρ (UInt32.ofBitVec 0#32) = _
            rw [ite_eq_right hop_ne, evalLit_ofBv_zero], rfl⟩

private theorem shiftVar_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {mS : Mem 64}
    (hOr : Γ.Has "bv_aig_or" bvAigOrSpec) (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec)
    {h : BitVec 64} {aOff w bOff nw op : BitVec 32} {p0 : Nat}
    {hdr0 hdrS : BVHdrState} {g0 gS : Aig} {awS : List (BitVec 64)}
    {htS lp0 lpS : List (BitVec 32)} {R : Mem 64 → Prop}
    (hoom0 : hdr0.oom = 0#32)
    (hop_t : decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true)
    (hop_disj : op = 19#32 ∨ op = 20#32 ∨ op = 21#32)
    (hsla : sliceOkBool hdr0 aOff w = true) (hslb : sliceOkBool hdr0 bOff nw = true)
    (hcap0 : lp0.length = hdr0.lits_cap.toNat)
    (hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat)
    (hl1_eq : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hw_pos : 0 < w.toNat)
    (hb_hi : bOff.toNat + nw.toNat ≤ hdr0.lits_len.toNat)
    (hwfb0 : SliceLitsWf g0 lp0 bOff.toNat nw.toNat)
    (hstS : ShiftStageInv aOff w bOff nw op hdr0 g0 lp0 R (p0, hdrS, gS, awS, htS, lpS) mS h)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig) (aigWords' : List (BitVec 64))
      (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr0.OpsFrame hdr' → g0 ≤ g' → AigInv hdr' g' aigWords' htSlots' →
      litsPool'.length = lp0.length → hdr0.lits_len.toNat ≤ hdr'.lits_len.toNat →
      (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (∀ q < hdr0.lits_len.toNat, litsPool'.getD q 0#32 = lp0.getD q 0#32) →
      (hdr0.oom ≠ 0#32 ∨ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = false ∨
        sliceOkBool hdr0 aOff w = false ∨ sliceOkBool hdr0 bOff nw = false → hdr'.oom ≠ 0#32) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (hdr'.oom = 0#32 →
        hdr0.oom = 0#32 ∧ decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32) = true ∧
        sliceOkBool hdr0 aOff w = true ∧ sliceOkBool hdr0 bOff nw = true ∧
        ret = hdr0.lits_len ∧ hdr'.lits_len = hdr0.lits_len + w ∧
        SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (va : BitVec w.toNat) (vb : BitVec nw.toNat),
          SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat) va →
          SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat) vb →
          SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) (bvShiftSem op va vb)) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (shiftVarTailExpr h w bOff nw op hdr0.lits_len hdr0.lits_ptr
      (BitVec.ofNat 32 p0)) mS := by
  have hpreS := hstS.2.2.2.2.2.2.2.2.2.1
  have hlpS_len := hstS.2.2.2.2.2.2.2.2.1
  have hp0_nw := hstS.1; have hp0_32 := hstS.2.1; have hpw0 := hstS.2.2.1
  dsimp only [shiftVarTailExpr, svCmp, svBin, svAddrLit, svLoadLit, svLoadOom, svZext, svAdd64]
  refine wp_join_group (fun _ mF => ShiftDoneInv aOff w bOff nw op hdr0 g0 lp0 R h mF) ?_ ?_
  · intro _ _ mF ⟨hdrF, gF, awF, htF, lpF, hfrF, hextF, haigF, hoomF, hlenF, hlpF_len, hpreF,
      hwfF, hevF, hmF⟩
    sym =>
      fsteps
      ftactic =>
        have hlenF_n : hdrF.lits_len.toNat = hdr0.lits_len.toNat + w.toNat := by rw [hlenF, hl1_eq]
        exact shiftVar_ok_close hoom0 hop_t hsla hslb hfrF hextF haigF hlpF_len
          (by rw [hlenF_n]; omega) (by rw [hlenF_n, hfrF.lits_cap]; omega) hcap0 (by omega)
          hpreF hoomF hlenF hwfF hevF hmF hQ
  · intro J_out hJ_out
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp0_lt : p0 < nw.toNat := by
            rw [Nat.mod_eq_of_lt hp0_32] at hc; exact hc
          have hpw : w.toNat ≤ 2 ^ p0 := hpw0 hp0_lt
          refine wp_while_state (α := Nat × BitVec 32 × BVHdrState × Aig × List (BitVec 64) ×
              List (BitVec 32))
            (fun (k, ah, _) => (BitVec.ofNat 32 k, ah, ()))
            (fun (k, ah, _) => nw.toNat - k + if ah = 1#32 then 0 else 1)
            (fun st mK => ShiftOrInv aOff w bOff nw op hdr0 g0 lp0 R p0 st mK h lpS) ?_ ?_
          · intro J_or hJ_or
            sym =>
              fsteps
              ftactic =>
                rcases hstS with ⟨_, _, _, hfrS, hextS, haigS, hoomS, hlenS, _, _, hwfS, hevS, hmS⟩
                exact hJ_or (p0, 0#32, hdrS, gS, awS, htS) mS
                  ⟨Nat.le_refl _, hp0_nw, fun h1 => absurd h1 (by decide), hfrS, hextS, haigS,
                    hoomS, hlenS, SliceLitsWf.zero_shr1 gS, hwfS,
                    fun ρ _ _ => by rw [evalLit_ofBv_zero, anyOrBool_le _ (Nat.le_refl _)],
                    hevS, by framecalc⟩
          · intro J_or ⟨k, ah, hdrK, gK, awK, htK⟩ mK hinvK ih_or
            have hk_nw := hinvK.2.1
            have hk32 : (BitVec.ofNat 32 k).toNat = k := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nw.isLt; omega)]
            refine wp_join0 (fun mEx => mEx = mK ∧ (k = nw.toNat ∨ ah = 1#32)) ?_ ?_
            · intro _ mEx ⟨hmEx, hdone⟩; cases hmEx
              rcases hinvK with ⟨hk_loE, hk_hiE, hah1E, hfrE, hextE, haigE, hoomE, hlenE, hwf_ahE,
                hwf_sE, heval_ahE, heval_sE, hmE⟩
              refine wp_join_group (fun _ mF => ShiftDoneInv aOff w bOff nw op hdr0 g0 lp0 R h mF)
                (fun _ _ mF hd => by
                  sym =>
                    fsteps
                    ftactic => exact hd) ?_
              intro J_out2 hJ_out2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hah_nz : ah ≠ 0#32 := by bv_omega
                    exact shiftVar_fill_wp hIte hop_disj hcap0 hfit1 hl1_eq hw_pos hp0_nw hpw
                      hlpS_len hpreS hdone hk_hiE hfrE hextE haigE hoomE hlenE hwf_ahE hwf_sE
                      heval_ahE heval_sE hmE hJ_out2 hQ
                · ftactic =>
                    have hah0 : ah = 0#32 := by bv_omega
                    subst hah0
                    have hk_eq : k = nw.toNat := hdone.elim id (fun h => by cases h)
                    subst hk_eq
                    exact shiftOrInv_noHi_done hp0_nw (Nat.le_refl _) hdone hlpS_len
                      hpreS ⟨hk_loE, hk_hiE, hah1E, hfrE, hextE, haigE, hoomE, hlenE, hwf_ahE,
                        hwf_sE, heval_ahE, heval_sE, hmE⟩
            · intro J_ex hJ_ex
              rcases hinvK with ⟨hk_lo, hk_hi, hah1, hfrK, hextK, haigK, hoomK, hlenK, hwf_ah,
                hwf_sK, heval_ah, heval_sK, hmK⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk_lt : k < nw.toNat := by
                      have h1 : k % 2 ^ 32 < nw.toNat := ‹_›
                      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_nw nw.isLt)] at h1; exact h1
                    have hah_ne : ah ≠ 1#32 := by bv_omega
                    have hb_sw : (bOff + BitVec.ofNat 32 k).toNat =
                        bOff.toNat + k := by
                      rw [BitVec.toNat_add, hk32,
                        Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                    have hb_bd : (bOff + BitVec.ofNat 32 k).toNat <
                        lpS.length := by rw [hb_sw, hlpS_len, hcap0]; omega
                    have hlp_bk : lpS[(bOff + BitVec.ofNat 32 k).toNat]'hb_bd =
                        lp0.getD (bOff.toNat + k) 0#32 := by
                      rw [← ops_getD_eq_getElem lpS 0#32 hb_bd, hb_sw]
                      exact hpreS _ (by omega)
                    have hwf_bk : ((lp0.getD (bOff.toNat + k) 0#32) >>> 1).toNat <
                        gK.A + 1 + gK.nodes.size := by
                      have hsz : g0.A + 1 + g0.nodes.size ≤ gK.A + 1 + gK.nodes.size := by
                        have := hextK.1; have := hextK.2.1; omega
                      exact Nat.lt_of_lt_of_le (hwfb0 k hk_lt) hsz
                    sym =>
                      fsteps
                      ftactic =>
                        c0_hcall hOr
                        refine ⟨hdrK, gK, awK, htK,
                          array (t := i32) hdr0.lits_ptr lpS ⋆ R, haigK,
                          fun _ => ⟨by rw [haigK.aig_len_eq]; exact hwf_ah,
                            by rw [hlp_bk, haigK.aig_len_eq]; exact hwf_bk⟩,
                          by framecalc, ?_⟩
                        intro ret hdrN gN awN htN mN hfrN hextN _ haigN hoomN _ hevN hmN
                        have hfr0N := hfrK.trans hfrN.mono
                        have hext0N := Aig.extends_trans hextK hextN
                        have hlenN : hdrN.lits_len = hdr0.lits_len + w :=
                          hfrN.lits_len.trans hlenK
                        sym =>
                          fsteps
                          · ftactic =>
                              have hoom_ne : hdrN.oom ≠ 0#32 := by bv_omega
                              exact shiftVar_oom_close hfr0N hext0N haigN hlpS_len
                                (by rw [hlenN, hl1_eq]; omega)
                                (by rw [hlenN, hl1_eq, hfr0N.lits_cap]; omega)
                                hpreS hoom_ne (by rw [hfr0N.lits_ptr]; framecalc) hQ
                          · ftactic =>
                              have hoomN0 : hdrN.oom = 0#32 := by bv_omega
                              obtain ⟨hret_bd, hret_ev⟩ := hevN hoomN0
                              rw [haigN.aig_len_eq] at hret_bd
                              rw [shift1_bv32_succ_add (by have := nw.isLt; omega)]
                              exact ih_or (k + 1, ret, hdrN, gN, awN, htN) mN
                                (by dsimp only; simp only [hah_ne, ↓reduceIte]; split <;> omega)
                                (shiftOrInv_or_step (_awK := awK) (_htK := htK) hk_lo hk_lt
                                  hfrK hextK hlenK hwf_sK heval_ah heval_sK hfrN hextN
                                  haigN hoomN0 hret_bd
                                  (fun ρ => by dsimp only at hret_ev ⊢; rw [hret_ev ρ, hlp_bk])
                                  hwfb0 (by rw [hcap0]; omega) (by framecalc))
                · ftactic =>
                    have hah1_eq : ah = 1#32 := by bv_omega
                    exact ⟨rfl, Or.inr hah1_eq⟩
                · ftactic =>
                    have hk_lt2 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk_nw nw.isLt
                    have hk_eq : k = nw.toNat := by
                      rw [Nat.mod_eq_of_lt hk_lt2] at hc; omega
                    subst hk_eq
                    exact ⟨rfl, Or.inl rfl⟩
      · ftactic =>
          have hp0_eq : p0 = nw.toNat := by
            rw [Nat.mod_eq_of_lt hp0_32] at hc; omega
          exact shiftStageInv_tail_done hstS hp0_eq

/-- FrameCalc WP soundness proof for `bv_blast_shift_var` against `bvBlastShiftVarSpec`. -/
public theorem bv_blast_shift_var_wp (Γ : Env)
    (hSlice : Γ.Has "bv_slice_ok" smBvSliceOkSpec)
    (hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hCopy : Γ.Has "bv_copy_lits" bvCopyLitsSpec)
    (hOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hIte : Γ.Has "bv_aig_ite" bvAigIteSpec) :
    ∀ xs m Q X, bvBlastShiftVarSpec xs m Q X → Func.wp Γ bv_blast_shift_var_body xs m Q X := by
  rintro ⟨h, aOff, w, bOff, nw, op, ⟨⟩⟩ m0 Q X
    ⟨hdr0, g0, aw0, ht0, lp0, R, haig0, hcap0, _hreq, hwf0, hm0, hQ⟩
  unfold Func.wp
  rw [bv_blast_shift_var_split_eq]
  dsimp only [svCmp, svLoadOom, svAdd64]
  let opOk : Bool := decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32)
  refine wp_join0 (fun m1 => m1 = m0 ∧ opOk = true) ?_ ?_
  · intro _ m1 ⟨hm1, hop_t⟩; rw [hm1] at *
    have hop_disj : op = 19#32 ∨ op = 20#32 ∨ op = 21#32 := by simpa [opOk] using hop_t
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join0 (fun mb => mb = m0 ∧
          (hdr0.oom ≠ 0#32 ∨ sliceOkBool hdr0 aOff w = false ∨
            sliceOkBool hdr0 bOff nw = false)) ?_ ?_
        · intro _ mb ⟨hmb, hbad⟩; subst hmb
          sym =>
            fsteps
            ftactic =>
              exact shiftVar_bad_close haig0
                (by rcases hbad with h1 | h1 | h1
                    · exact Or.inl h1
                    · exact Or.inr (Or.inr (Or.inl h1))
                    · exact Or.inr (Or.inr (Or.inr h1)))
                (by framecalc) hQ
        · intro J_bad hJ_bad
          sym =>
            fsteps
            · ftactic => exact ⟨rfl, Or.inl (by bv_omega)⟩
            · ftactic =>
                have hoom0 : hdr0.oom = 0#32 := by bv_omega
                fcall hSlice
                sym =>
                  fsteps
                  · ftactic =>
                      have hsla : sliceOkBool hdr0 aOff w = true := by
                        cases hok : sliceOkBool hdr0 aOff w <;> simp_all
                      fcall hSlice
                      sym =>
                        fsteps
                        · ftactic =>
                            have hslb : sliceOkBool hdr0 bOff nw = true := by
                              cases hok : sliceOkBool hdr0 bOff nw <;> simp_all
                            clear hJ_bad
                            have ⟨hwfa0, hwfb0⟩ := hwf0 hoom0 hop_t hsla hslb
                            have hsla' := hsla; rw [sliceOkBool_true_iff] at hsla'
                            have hslb' := hslb; rw [sliceOkBool_true_iff] at hslb'
                            by_cases hfit1 : w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat
                            · have ⟨_, _⟩ := pureOp_guard_false_alloc hcap0 hoom0 hsla hfit1
                              fcall hAlloc
                              have hfr1 := ops_lits_alloc_ok_frame hdr0 w
                              have haig1 := shift1_aigInv_with_lits_len haig0 (hdr0.lits_len + w)
                              have hl1_eq :
                                  (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat := by
                                rw [BitVec.toNat_add,
                                  Nat.mod_eq_of_lt (by have := hdr0.lits_cap.isLt; omega)]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hw0 : w = 0#32 := by bv_omega
                                    exact shiftVar_ok_close hoom0 hop_t hsla hslb hfr1
                                      (shift1_aig_le_self g0) haig1 rfl
                                      (by dsimp only; rw [hl1_eq]; omega)
                                      (by dsimp only; rw [hl1_eq]; omega) hcap0
                                      (by rw [hw0]; simp [hsla'.1]) (fun _ _ => rfl) hoom0 rfl
                                      (fun j hj => by rw [hw0] at hj; cases hj)
                                      (fun _ _ _ _ _ => BitVec.eq_of_getLsbD_eq fun _ hi => by
                                        rw [hw0] at hi; cases hi)
                                      (by framecalc) hQ
                                · ftactic =>
                                    have hw_pos : 0 < w.toNat := by bv_omega
                                    have hlt_cap : lp0.length < 2 ^ 32 := by
                                      rw [hcap0]; exact hdr0.lits_cap.isLt
                                    have hdst_bd : hdr0.lits_len.toNat + w.toNat ≤ lp0.length := by
                                      rw [hcap0]; omega
                                    have hsrc_bd : aOff.toNat + w.toNat ≤ lp0.length := by
                                      rw [hcap0]; omega
                                    have hdisj : hdr0.lits_len.toNat + w.toNat ≤ aOff.toNat ∨
                                        aOff.toNat + w.toNat ≤ hdr0.lits_len.toNat :=
                                      Or.inr (by omega)
                                    fcall hCopy
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hnw0 : nw = 0#32 := by bv_omega
                                          rename_i lp1 _ hlp1_len hout1 hin1
                                          refine shiftVar_ok_close hoom0 hop_t hsla hslb hfr1
                                            (shift1_aig_le_self g0) haig1 hlp1_len
                                            (by dsimp only; rw [hl1_eq]; omega)
                                            (by dsimp only; rw [hl1_eq]; omega) hcap0 (by omega)
                                            (fun q hq => hout1 q (Or.inl hq)) hoom0 rfl
                                            (SliceLitsWf.of_agree hin1 hwfa0)
                                            (fun ρ va vb hva _ => by
                                              have hev :
                                                  evalPoolSlice g0 ρ lp1 hdr0.lits_len.toNat
                                                    w.toNat = va := by
                                                rw [evalPoolSlice_of_agree hin1]
                                                exact evalPoolSlice_eq_of_sliceDenotes
                                                  (by rw [hcap0]; omega) hva
                                              rw [hev]
                                              have hnw0_n : nw.toNat = 0 := by rw [hnw0]; decide
                                              exact (bvShiftCur_zero op va vb).symm.trans
                                                (bvShiftCur_eq_sem_of_no_hi va vb (Nat.zero_le _)
                                                  (anyOrBool_le _ (by omega))))
                                            (by framecalc) hQ
                                      · ftactic =>
                                          have hnw_pos : 0 < nw.toNat := by bv_omega
                                          rename_i lp1 _ hlp1_len hout1 hin1
                                          have hwfc1 :
                                              SliceLitsWf g0 lp1 hdr0.lits_len.toNat w.toNat :=
                                            SliceLitsWf.of_agree hin1 hwfa0
                                          have hev1 : ∀ (ρ : Nat → Bool) (va : BitVec w.toNat)
                                              (vb : BitVec nw.toNat),
                                              SliceDenotes g0 ρ (litsSlice lp0 aOff.toNat w.toNat)
                                                va →
                                              SliceDenotes g0 ρ (litsSlice lp0 bOff.toNat nw.toNat)
                                                vb →
                                              evalPoolSlice g0 ρ lp1 hdr0.lits_len.toNat w.toNat =
                                                bvShiftCur op va vb 0 :=
                                            fun ρ va vb hva _ => by
                                              rw [evalPoolSlice_of_agree hin1,
                                                evalPoolSlice_eq_of_sliceDenotes
                                                  (by rw [hcap0]; omega) hva,
                                                bvShiftCur_zero]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_state (α := Nat × BVHdrState × Aig ×
                                                  List (BitVec 64) × List (BitVec 32) ×
                                                  List (BitVec 32))
                                                (fun st => (BitVec.ofNat 32 st.1, ()))
                                                (fun st mS => ShiftStageInv aOff w bOff nw op hdr0
                                                  g0 lp0 R st mS h) ?_ ?_
                                              · intro _ ⟨p0, hdrS, gS, awS, htS, lpS⟩ mS hstS
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    exact shiftVar_tail_wp hOr hIte hoom0 hop_t
                                                      hop_disj hsla hslb hcap0 hfit1 hl1_eq hw_pos
                                                      (by omega) hwfb0 hstS hQ
                                              · intro J_fin hJ_fin
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact shiftVar_phase2_wp hAlloc hMark hRel
                                                        hCopy hIte hoom0 hop_t hop_disj hsla hslb
                                                        hcap0 hfit1 hl1_eq hw_pos hnw_pos (by omega)
                                                        hfr1 haig1 hlp1_len hout1 hwfc1 hev1 hwfb0
                                                        (by framecalc) hJ_fin hQ
                                                  · ftactic =>
                                                      have hw1 : w.toNat = 1 := by bv_omega
                                                      exact hJ_fin (0,
                                                        { hdr0 with lits_len := hdr0.lits_len + w },
                                                        g0, aw0, ht0, lp1) _
                                                        ⟨Nat.zero_le _, by decide,
                                                          fun _ => by
                                                            rw [hw1, Nat.pow_zero]
                                                            exact Nat.le_refl _,
                                                          hfr1, shift1_aig_le_self g0, haig1, hoom0,
                                                          rfl, hlp1_len,
                                                          fun q hq => hout1 q (Or.inl hq), hwfc1,
                                                          hev1, by framecalc⟩
                            · have hcond1 : ¬ (hdr0.oom = 0#32 ∧
                                  hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
                                  w.toNat ≤ hdr0.lits_cap.toNat - hdr0.lits_len.toNat) :=
                                fun h => hfit1 h.2.2
                              have hoom1 : (if hdr0.oom ≠ 0#32 then hdr0.oom else 1#32) = 1#32 :=
                                ite_eq_right (fun h => h hoom0)
                              fcall hAlloc
                              sym =>
                                fsteps
                                ftactic =>
                                  exact shiftVar_oom_close (ops_lits_pure_guard_oom hdr0).2.2.2
                                    (shift1_aig_le_self g0) (shift1_aigInv_with_oom haig0 1#32)
                                    rfl (Nat.le_refl _) hsla'.1 (fun _ _ => rfl)
                                    (show (1#32 : BitVec 32) ≠ 0#32 from by decide)
                                    (by framecalc) hQ
                        · ftactic =>
                            exact ⟨rfl, Or.inr (Or.inr
                              (by cases hok : sliceOkBool hdr0 bOff nw <;> simp_all))⟩
                  · ftactic =>
                      exact ⟨rfl, Or.inr (Or.inl
                        (by cases hok : sliceOkBool hdr0 aOff w <;> simp_all))⟩
  · intro J_badOp hJ_badOp
    sym =>
      fsteps
      · ftactic =>
          exact shiftVar_bad_close haig0 (Or.inr (Or.inl (by
            simp only [decide_eq_false_iff_not, not_or]
            exact ⟨by bv_omega, by bv_omega, by bv_omega⟩))) (by framecalc) hQ
      · ftactic => exact ⟨rfl, by simp [opOk, (by bv_omega : op = 21#32)]⟩
      · ftactic => exact ⟨rfl, by simp [opOk, (by bv_omega : op = 20#32)]⟩
      · ftactic => exact ⟨rfl, by simp [opOk, (by bv_omega : op = 19#32)]⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
