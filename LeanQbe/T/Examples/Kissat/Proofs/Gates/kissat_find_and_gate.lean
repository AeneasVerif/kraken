/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_find_and_gate`
(`Proofs.Gates.kissat_find_and_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def andRestArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveGateM8_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveGateM8Arrs vs =
      (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h andRestArrs vs) := by
  rw [bveGateM8Arrs, bveElimClauseArrs, andRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem arrSet_bveElim_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h andRestArrs vs) := by
  rw [bveElimClauseArrs, andRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem arrLensOk_gateM8_of_elim {h h' : FullHdr} {vs' : ArrVals}
    {lm : List (BitVec 8)}
    (hr : GatesBveHdrRel h h') (hlen : ArrLensOk h' bveElimClauseArrs vs')
    (hlm : lm.length = 2 * h.max_vars.toNat) :
    ArrLensOk h' bveGateM8Arrs (vs'.set .lit_mark lm) := by
  intro a ha
  rcases hr with ⟨ag, ni, nr, rfl⟩
  simp only [bveGateM8Arrs, List.mem_cons] at ha
  rcases ha with rfl | ha
  · simpa [ArrVals.set, ArrVals.get, expectedArrLen, hlm]
  · have hne : a ≠ .lit_mark := fun heq => by subst heq; simp [bveElimClauseArrs] at ha
    rw [ArrVals.get_set_ne vs' hne lm]
    exact hlen a ha

private theorem gatesBveHdrRel_fields {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.cur_vars = h.cur_vars ∧ h'.max_vars = h.max_vars ∧
    h'.arena_cap = h.arena_cap ∧ h'.scratch_cap = h.scratch_cap ∧
    h'.wlen = h.wlen ∧ h'.arena = h.arena ∧ h'.values = h.values ∧
    h'.lit_mark = h.lit_mark ∧ h'.scratch_buf = h.scratch_buf := by
  rcases hr with ⟨ag, ni, nr, rfl⟩
  rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
    a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53,
    a54, a55, a56, a57, a58⟩
  cases d
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv32_and_idx_mul4 (off idx : BitVec 32)
    (hsum : off.toNat + idx.toNat < 2 ^ 32) :
    (((off + idx).setWidth 64) * 4#64).toNat / 4 = off.toNat + idx.toNat := by
  bv_omega

private theorem bv32_and_add_toNat (off idx : BitVec 32)
    (hsum : off.toNat + idx.toNat < 2 ^ 32) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  bv_omega

private theorem bv32_and_mask_mul4 (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by grind

private theorem bv32_and_w2_mul4 (w : BitVec 32) :
    (((w.setWidth 64) + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by grind

private theorem bv32_and_w3k_mul4 (w k : BitVec 32) :
    (((w.setWidth 64) + 3#64 + k.setWidth 64) * 4#64).toNat / 4 = w.toNat + 3 + k.toNat := by grind

private theorem bv32_and_imm_mul4 (k : BitVec 32) (hk : k.toNat < 16384) :
    ((k.setWidth 64) * 4#64).toNat / 4 = k.toNat := by
  bv_omega

private theorem lm_set0_preserve {lm : List (BitVec 8)} {idx : Nat} {P : Nat → Prop}
    (hprev : ∀ y < lm.length, lm[y]?.getD 0#8 ≠ 0#8 → P y) :
    ∀ y < (lm.set idx 0#8).length, (lm.set idx 0#8)[y]?.getD 0#8 ≠ 0#8 → P y := by
  intro y hy hnz
  rw [List.length_set] at hy
  by_cases heq : y = idx
  · subst heq
    rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hy), List.getElem_set_self,
      Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hnz; exact hprev y hy hnz

private theorem gateEntry_bin_lt {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hent : GateEntryOk ar nv w) (hbin : (w &&& 0x80000000#32) ≠ 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
  unfold GateEntryOk at hent; rwa [ite_eq_left hbin] at hent

private theorem scrFrame_win_elim {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (h12 : ScrFrame scr1 scr2 4002 4132) :
    scr2.length = scr0.length ∧
    ∀ i < scr0.length, (i < 4002 ∨ (4132 ≤ i ∧ i ≠ 4133)) → scr2[i]? = scr0[i]? := by
  refine ⟨h12.1.trans h01.1, fun i hi hor => ?_⟩
  have hi1 : i < scr1.length := h01.1 ▸ hi
  have h01_i : scr1[i]? = scr0[i]? := h01.2 i hi (by omega)
  have h12_i : scr2[i]? = scr1[i]? := h12.2 i hi1 (by omega)
  exact h12_i.trans h01_i

private theorem scrFrame_4133_trans {scr0 scr1 scr2 : List (BitVec 32)}
    (h01 : ScrFrame scr0 scr1 4133 4134) (hlen2 : scr2.length = scr1.length)
    (h12 : ∀ k < scr1.length, k ≠ 4133 → scr2[k]? = scr1[k]?) :
    ScrFrame scr0 scr2 4133 4134 := by
  refine ⟨hlen2.trans h01.1, fun k hk hor => ?_⟩
  have hk1 : k < scr1.length := h01.1 ▸ hk
  have hne : k ≠ 4133 := by omega
  exact (h12 k hk1 hne).trans (h01.2 k hk hor)

private def andClearOppExpr (pScr pLm : BitVec 64) (oppOff oppN : BitVec 32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_13 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_13.fst, Arg.var oppN, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.add i32, (Arg.var oppOff, Arg.var p_13.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld =>
         Expr.group (sig := [[]]) (fun _Js_1 =>
           Blocks.cons (fun _p =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_13.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_14 =>
            Expr.store (Arg.var p_14.fst) (Arg.var p.fst) (Expr.jump Js.1 ()))
           (Expr.jump Js.1 ()))
        k)
    Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.imm 0, ())

private theorem and_clear_opp_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm1 : List (BitVec 8)) (nv : Nat)
    (R : Mem 64 → Prop) (oppOff oppN : BitVec 32) (m1 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (k : Expr Val Cont [.bool])
    (hlm : 2 * nv ≤ lm1.length) (hscr16 : 16384 ≤ scr.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002) (hon : oppN.toNat ≤ 2001)
    (hn_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (scr[oppOff.toNat + j]?.getD 0#32))
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (hk : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm1.length → LitMarkClear lm2 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (andClearOppExpr h.scratch_buf h.lit_mark oppOff oppN k) m1 := by
  unfold andClearOppExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => oppN.toNat - st.1.toNat)
    (fun (jc, lm2) m2 =>
      lm2.length = lm1.length ∧ jc.toNat ≤ oppN.toNat ∧
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, jc.toNat ≤ u ∧ u < oppN.toNat ∧
          let w := scr[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2) ?_ ?_
  · intro L2 hL2
    sym => fsteps_nogrp; ftactic =>
    exact hL2 (0#32, lm1) m1 ⟨rfl, Nat.zero_le _, fun x hx hnz => by
      obtain ⟨u, hu, hw⟩ := hmk1 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩, hm1⟩
  · rintro L2 ⟨jc, lm2⟩ m2 ⟨hlm2, hjc_le, hrem2, hm2⟩ hRec2
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hjc_lt : jc.toNat < oppN.toNat := by assumption
        have hoj_mul4 := bv32_and_idx_mul4 oppOff jc (by omega)
        have hoj_add := bv32_and_add_toNat oppOff jc (by omega)
        have hoj_sc : oppOff.toNat + jc.toNat < scr.length := by omega
        let wc := scr[oppOff.toNat + jc.toNat]'hoj_sc
        have hwc_get : scr[oppOff.toNat + jc.toNat]?.getD 0#32 = wc :=
          getElem?_getD_eq scr hoj_sc 0#32
        have hjc1 : (jc + 1#32).toNat = jc.toNat + 1 := by bv_omega
        sym => fsteps_nogrp; ftactic =>
        refine wp_join0 (fun m2' => ∃ lm2' : List (BitVec 8),
          lm2'.length = lm1.length ∧
          (∀ x < lm1.length, lm2'[x]?.getD 0#8 ≠ 0#8 →
            ∃ u, jc.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
              let w := scr[oppOff.toNat + u]?.getD 0#32
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lm2' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2') ?_ ?_
        · rintro J2 m2' ⟨lm2', hlm2', hrem2', hm2'⟩
          rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
          exact hRec2 (jc + 1#32, lm2') m2' (by dsimp only; rw [hjc1]; omega)
            ⟨hlm2', by omega, by simpa only [hjc1] using hrem2', hm2'⟩
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hwc_c0 : scr[(oppOff + jc).toNat]'(by rw [hoj_add]; exact hoj_sc) = wc := by
                simp only [hoj_add]; rfl
              have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by rw [← hwc_c0]; assumption
              have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                have h1 := hn_ok jc.toNat hjc_lt; rw [hwc_get] at h1
                exact h1 hwc_bin
              have hot_lm : ((wc &&& 0x7FFFFFFF#32).setWidth 64).toNat < lm2.length := by
                rw [bv32_setWidth64_toNat, hlm2]; omega
              sym => fsteps_nogrp; ftactic =>
              rename_i m_st pk_st hpk_st _ hm_st
              have hpk_eq : pk_st = lm2.set (wc &&& 0x7FFFFFFF#32).toNat 0#8 := by
                rw [hpk_st, hwc_c0]
              have hlen_st : pk_st.length = lm1.length := by rw [hpk_eq, List.length_set, hlm2]
              have hm_st' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                  array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark pk_st ⋆
                  array (t := i32) h.scratch_buf scr ⋆ R) m_st := by
                framecalc
              refine ⟨pk_st, hlen_st, ?_, hm_st'⟩
              rw [hpk_eq, ← bv32_setWidth64_toNat (wc &&& 0x7FFFFFFF#32)]
              have hclr := lm_clear_step hot_lm (P := fun y =>
                ∃ u, jc.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                  let w := scr[oppOff.toNat + u]?.getD 0#32
                  (w &&& 0x80000000#32) ≠ 0#32 ∧ y = (w &&& 0x7FFFFFFF#32).toNat)
                (fun y hy hnz => by
                  obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y (hlm2 ▸ hy) hnz
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                  · left; rw [bv32_setWidth64_toNat, hyeq, hwc_get]
                  · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩)
              intro y hy; exact hclr y (by rw [List.length_set, hlm2]; exact hy)
            · ftactic =>
              have hwc_c0 : scr[(oppOff + jc).toNat]'(by rw [hoj_add]; exact hoj_sc) = wc := by
                simp only [hoj_add]; rfl
              have hwc_nb : (wc &&& 0x80000000#32) = 0#32 := by rw [← hwc_c0]; assumption
              refine ⟨lm2, hlm2, fun y hy hnz => ?_, hm2⟩
              obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem2 y hy hnz
              rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
              · rw [hwc_get] at hwu; exact absurd hwc_nb hwu
              · exact ⟨u, by omega, hu2, hwu, hyeq⟩
      · ftactic =>
        have hclr2 : LitMarkClear lm2 := fun x hx =>
          Classical.byContradiction fun hnz => by
            obtain ⟨u, hu1, hu2, _⟩ := hrem2 x (hlm2 ▸ hx) hnz; omega
        exact hk lm2 m2 hlm2 hclr2 hm2

private def andUnmarkClauseExpr (pAr pLm pVals : BitVec 64) (cr lit sz : BitVec 32)
    (after : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_27 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_27.fst, Arg.var sz, ())⟩ fun p_28 =>
      Expr.jnz (Arg.var p_28.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cr, ())⟩ fun p_29 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_29.fst, Arg.imm 3, ())⟩ fun p_30 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_27.fst, ())⟩ fun p_31 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_30.fst, Arg.var p_31.fst, ())⟩ fun p_32 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_32.fst, Arg.imm 4, ())⟩ fun p_33 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_33.fst, ())⟩ fun p_34 =>
         Expr.load i32 (Arg.var p_34.fst) fun ld =>
         Expr.group (sig := [[]]) (fun _Js_1 =>
           Blocks.cons (fun _ =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_27.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var lit, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p.fst, ())⟩ fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld_8 =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_8, ())⟩ fun p_35 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.eq i32, (Arg.var p_35.fst, Arg.var p.fst, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_36 =>
               Expr.store (Arg.var p_36.fst) (Arg.var p.fst) (Expr.jump Js.1 ()))
              (Expr.jump Js.1 ()))
           (Expr.jump Js.1 ()))
        after)
    Blocks.nil) fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private theorem and_unmark_clause_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm1 : List (BitVec 8)) (nv : Nat) (R : Mem 64 → Prop)
    (oppOff oppN cr lit sz : BitVec 32) (m1 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (after : Expr Val Cont [.bool])
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm1.length)
    (hcr_ok : GateClauseOk ar nv cr.toNat) (hsz : sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat)
    (hmk1 : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (hAfter : ∀ (lm2 : List (BitVec 8)) (m2 : Mem 64),
      lm2.length = lm1.length →
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2 →
      wp Γ Q X after m2) :
    wp Γ Q X (andUnmarkClauseExpr h.arena h.lit_mark h.values cr lit sz after) m1 := by
  have hcr_bd : cr.toNat + 3 + sz.toNat ≤ ar.length := by rw [hsz]; exact hcr_ok.1
  have hcr_lt : ∀ t < sz.toNat, (ar[cr.toNat + 3 + t]?.getD 0#32).toNat < 2 * nv := by
    intro t ht; rw [hsz] at ht; exact hcr_ok.2 t ht
  unfold andUnmarkClauseExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => sz.toNat - st.1.toNat)
    (fun (k, lm2) m2 =>
      lm2.length = lm1.length ∧ k.toNat ≤ sz.toNat ∧
      (∀ x < lm1.length, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2) ?_ ?_
  · intro L hL
    sym => fsteps_nogrp; ftactic => exact hL (0#32, lm1) m1 ⟨rfl, Nat.zero_le _, hmk1, hm1⟩
  · rintro L ⟨k, lm2⟩ m2 ⟨hlm2, hk_le, hmk2, hm2⟩ hRec
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hk_lt : k.toNat < sz.toNat := by assumption
        have hwk_mul4 := bv32_and_w3k_mul4 cr k
        have hwk_ar : cr.toNat + 3 + k.toNat < ar.length := by omega
        let lu := ar[cr.toNat + 3 + k.toNat]'hwk_ar
        have hlu_get : ar[cr.toNat + 3 + k.toNat]?.getD 0#32 = lu :=
          getElem?_getD_eq ar hwk_ar 0#32
        have hlu_lt : lu.toNat < 2 * nv := by
          have := hcr_lt k.toNat hk_lt; rwa [hlu_get] at this
        have hlu_vals : (lu.setWidth 64).toNat < vals.length := by
          rw [bv32_setWidth64_toNat]; omega
        have hlun_xor := bv32_xor1_lt lu hlu_lt
        have hlun_lm : ((lu ^^^ 1#32).setWidth 64).toNat < lm2.length := by
          rw [bv32_setWidth64_toNat, hlm2]; omega
        have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
        sym => fsteps_nogrp; ftactic =>
        refine wp_join0 (fun m2' => ∃ lm2' : List (BitVec 8),
          lm2'.length = lm1.length ∧
          (∀ x < lm1.length, lm2'[x]?.getD 0#8 ≠ 0#8 →
            ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lm2' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2') ?_ ?_
        · rintro J m2' ⟨lm2', hlm2', hmk2', hm2'⟩
          rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
          exact hRec (k + 1#32, lm2') m2' (by dsimp only; rw [hk1]; omega)
            ⟨hlm2', by omega, hmk2', hm2'⟩
        · intro J hJ
          have hwk_c0 : (cr.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              cr.toNat + 3 + k.toNat := by
            have := cr.isLt; have := k.isLt; bv_omega
          have hlu_hc : ar[(cr.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
              by rw [hwk_c0]; exact hwk_ar) = lu := by
            simp only [hwk_c0]; rfl
          have hlu_st : ar[((cr.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'(
              by rw [hwk_mul4]; exact hwk_ar) = lu := by
            simp only [hwk_mul4]; rfl
          simp only [hlu_st]
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i m_st pk_st hpk_st _ hm_st
              have hpk_eq : pk_st = lm2.set (lu ^^^ 1#32).toNat 0#8 := hpk_st
              have hlen_st : pk_st.length = lm1.length := by rw [hpk_eq, List.length_set, hlm2]
              have hmk_st : ∀ x < lm1.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                  ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
                    (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
                rw [hpk_eq]
                have hpr := lm_set0_preserve (lm := lm2) (idx := (lu ^^^ 1#32).toNat)
                  (P := fun y => ∃ u < oppN.toNat,
                    let w := scr[oppOff.toNat + u]?.getD 0#32
                    (w &&& 0x80000000#32) ≠ 0#32 ∧ y = (w &&& 0x7FFFFFFF#32).toNat)
                  (fun y hy => hmk2 y (hlm2 ▸ hy))
                intro x hx; exact hpr x (by rw [List.length_set, hlm2]; exact hx)
              exact ⟨pk_st, hlen_st, hmk_st, by framecalc⟩
            · ftactic => exact ⟨lm2, hlm2, hmk2, hm2⟩
            · ftactic => exact ⟨lm2, hlm2, hmk2, hm2⟩
      · ftactic => exact hAfter lm2 m2 hlm2 hmk2 hm2

private def andFinishOppExpr (pScr pLm : BitVec 64)
    (oppOff oppN litMask oppMask foundI : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_29 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_29.fst, Arg.var oppN, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.add i32, (Arg.var oppOff, Arg.var p_29.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld =>
         Expr.group (sig := [[]]) (fun _Js_1 =>
           Blocks.cons (fun _ =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_29.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p =>
            Expr.group (sig := [[]]) (fun _Js_1 =>
              Blocks.cons (fun _ => Expr.jump Js.1 ()) Blocks.nil) fun Js =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_30 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p_30.fst, ())⟩ fun p_31 =>
            Expr.load i8 (Arg.var p_31.fst) fun ld =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_32 =>
            Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld, ())⟩ fun p_33 =>
            Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p_32.fst, ())⟩ fun p_34 =>
            Expr.let_ ⟨OpCode.ne i32, (Arg.var p_33.fst, Arg.var p_34.fst, ())⟩ fun p_35 =>
            Expr.jnz (Arg.var p_35.fst)
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_36 =>
               Expr.store (Arg.var p_36.fst) (Arg.var p.fst) (Expr.jump Js.1 ()))
              (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_29.fst, Arg.imm 5, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i32, (Arg.var oppMask, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_36 =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p_36.fst, Arg.imm 4, ())⟩ fun p_37 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_37.fst, ())⟩ fun p_38 =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
               Expr.load i32 (Arg.var p.fst) fun ld =>
               Expr.let_ ⟨OpCode.and i32, (Arg.var p_29.fst, Arg.imm 31, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
               Expr.store (Arg.var p.fst) (Arg.var p_38.fst) (Expr.jump Js.1 ())))
           (Expr.jump Js.1 ()))
        (Expr.let_ ⟨OpCode.lshr i32, (Arg.var foundI, Arg.imm 5, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i32, (Arg.var litMask, Arg.var p.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var foundI, Arg.imm 31, ())⟩ fun p_30 =>
         Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_30.fst, ())⟩ fun p_31 =>
         Expr.store (Arg.var p_31.fst) (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4130, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
            Expr.store (Arg.imm (t := i32) 1) (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4131, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
               Expr.store (Arg.imm (t := i32) 0) (Arg.var p.fst)
                 (Expr.ret (Arg.imm true, ()))))))
    Blocks.nil) fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private theorem and_finish_opp_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm2 : List (BitVec 8)) (nv : Nat) (R : Mem 64 → Prop)
    (oppOff oppN litMask oppMask foundI : BitVec 32) (m2 : Mem 64)
    (Q : Post [.bool]) (X : XPost)
    (hlm : 2 * nv ≤ lm2.length) (hscr16 : 16384 ≤ scr.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002) (hon : oppN.toNat ≤ 2001)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hfi_lt : foundI.toNat < 2001)
    (ho_ok : ∀ j < oppN.toNat, GateBinEntryOk nv (scr[oppOff.toNat + j]?.getD 0#32))
    (hmk2 : ∀ x < lm2.length, lm2[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < oppN.toNat, let w := scr[oppOff.toNat + u]?.getD 0#32;
        (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat)
    (hm2 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2)
    (hQ : ∀ (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm2.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (true, ()) m') :
    wp Γ Q X (andFinishOppExpr h.scratch_buf h.lit_mark
      oppOff oppN litMask oppMask foundI) m2 := by
  unfold andFinishOppExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8) × List (BitVec 32))
    (fun st => (st.1, ())) (fun st => oppN.toNat - st.1.toNat)
    (fun (jf, lmf, scrf) mf =>
      lmf.length = lm2.length ∧ jf.toNat ≤ oppN.toNat ∧ ScrFrame scr scrf 4002 4132 ∧
      (∀ x < lm2.length, lmf[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, jf.toNat ≤ u ∧ u < oppN.toNat ∧
          let w := scr[oppOff.toNat + u]?.getD 0#32
          (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmf ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf) ?_ ?_
  · intro L hL
    sym => fsteps_nogrp; ftactic =>
    exact hL (0#32, lm2, scr) m2 ⟨rfl, Nat.zero_le _, scrFrame_refl scr _ _,
      fun x hx hnz => by obtain ⟨u, hu, hw⟩ := hmk2 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hw⟩,
      hm2⟩
  · rintro L ⟨jf, lmf, scrf⟩ mf ⟨hlmf, hjf_le, hfrf, hremf, hmf⟩ hRec
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hjf_lt : jf.toNat < oppN.toNat := by assumption
        have hoj_mul4 := bv32_and_idx_mul4 oppOff jf (by omega)
        have hoj_add := bv32_and_add_toNat oppOff jf (by omega)
        have hlenf : scrf.length = scr.length := hfrf.1
        have hoj_sc : oppOff.toNat + jf.toNat < scrf.length := by omega
        let wf := scrf[oppOff.toNat + jf.toNat]'hoj_sc
        have hwf_eq : scr[oppOff.toNat + jf.toNat]?.getD 0#32 = wf := by
          rw [← hfrf.2 (oppOff.toNat + jf.toNat) (by omega) (Or.inl (by omega)),
            getElem?_getD_eq scrf hoj_sc 0#32]
        have hjf1 : (jf + 1#32).toNat = jf.toNat + 1 := by bv_omega
        sym => fsteps_nogrp; ftactic =>
        refine wp_join0 (fun mf' => ∃ (lmf' : List (BitVec 8)) (scrf' : List (BitVec 32)),
          lmf'.length = lm2.length ∧ ScrFrame scr scrf' 4002 4132 ∧
          (∀ x < lm2.length, lmf'[x]?.getD 0#8 ≠ 0#8 →
            ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
              let w := scr[oppOff.toNat + u]?.getD 0#32
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lmf' ⋆ array (t := i32) h.scratch_buf scrf' ⋆ R) mf')
          ?_ ?_
        · rintro J mf' ⟨lmf', scrf', hlmf', hfrf', hremf', hmf'⟩
          rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
          exact hRec (jf + 1#32, lmf', scrf') mf' (by dsimp only; rw [hjf1]; omega)
            ⟨hlmf', by omega, hfrf', by simpa only [hjf1] using hremf', hmf'⟩
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hwf_c0 : scrf[(oppOff + jf).toNat]'(by rw [hoj_add]; exact hoj_sc) = wf := by
                simp only [hoj_add]; rfl
              have hwf_bin : (wf &&& 0x80000000#32) ≠ 0#32 := by rw [← hwf_c0]; assumption
              have hot_lt : (wf &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                have h1 := ho_ok jf.toNat hjf_lt; rw [hwf_eq] at h1; exact h1 hwf_bin
              have hot_lm : ((wf &&& 0x7FFFFFFF#32).setWidth 64).toNat < lmf.length := by
                rw [bv32_setWidth64_toNat, hlmf]; omega
              have hmf_bd := m8_mask_idx_lo oppMask jf hom_k (by omega)
              have hmf_mul4 := bv32_and_mask_mul4 oppMask jf hom_k (by omega)
              have hmf_sc : (oppMask + (jf >>> (5 : Nat))).toNat < scrf.length := by
                have := hmf_bd.2.2; omega
              sym => fsteps_nogrp; ftactic =>
              refine wp_join0 (fun mf' => ∃ (lmf' : List (BitVec 8)) (scrf' : List (BitVec 32)),
                lmf'.length = lm2.length ∧ ScrFrame scr scrf' 4002 4132 ∧
                (∀ x < lm2.length, lmf'[x]?.getD 0#8 ≠ 0#8 →
                  ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                    let w := scr[oppOff.toNat + u]?.getD 0#32
                    (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                  array (t := i8) h.lit_mark lmf' ⋆
                  array (t := i32) h.scratch_buf scrf' ⋆ R) mf') ?_ ?_
              · rintro Jb mf' hinv; rw [Blocks.get_here]; exact hJ mf' hinv
              · intro Jb hJb
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    rename_i m_lm lm_st hlm_st _ hm_lm
                    have hpk_eq : lm_st = lmf.set (wf &&& 0x7FFFFFFF#32).toNat 0#8 := by
                      rw [hlm_st, hwf_c0]
                    have hlen_st : lm_st.length = lm2.length := by
                      rw [hpk_eq, List.length_set, hlmf]
                    refine ⟨lm_st, scrf, hlen_st, hfrf, ?_, by framecalc⟩
                    rw [hpk_eq, ← bv32_setWidth64_toNat (wf &&& 0x7FFFFFFF#32)]
                    have hclr := lm_clear_step hot_lm (P := fun y =>
                      ∃ u, jf.toNat + 1 ≤ u ∧ u < oppN.toNat ∧
                        let w := scr[oppOff.toNat + u]?.getD 0#32
                        (w &&& 0x80000000#32) ≠ 0#32 ∧ y = (w &&& 0x7FFFFFFF#32).toNat)
                      (fun y hy hnz => by
                        obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y (hlmf ▸ hy) hnz
                        rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                        · left; rw [bv32_setWidth64_toNat, hyeq, hwf_eq]
                        · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩)
                    intro y hy; exact hclr y (by rw [List.length_set, hlmf]; exact hy)
                  · ftactic =>
                    have hlm_z : lmf[(wf &&& 0x7FFFFFFF#32).toNat]?.getD 0#8 = 0#8 := by
                      have hc : (BitVec.setWidth 32 (lmf[(
                          ((scrf[(oppOff + jf).toNat]'(by rw [hoj_add]; exact hoj_sc)) &&&
                          0x7FFFFFFF#32).setWidth 64).toNat]'(by
                          rw [hwf_c0]; exact hot_lm))) = 0#32 := by
                        simpa only [hwf_c0] using (by assumption :
                          (lmf[(((scrf[(oppOff + jf).toNat]'(
                            by rw [hoj_add]; exact hoj_sc)) &&& 0x7FFFFFFF#32).setWidth 64).toNat]'
                            (by rw [hwf_c0]; exact hot_lm)).setWidth 32 = 0#32)
                      rw [getElem?_getD_eq lmf (by rw [← bv32_setWidth64_toNat]; exact hot_lm) 0#8]
                      grind
                    rename_i m_st scr_st hscr_st _ hm_st
                    have hfr_st : ScrFrame scr scr_st 4002 4132 := by
                      rw [hscr_st]
                      exact scrFrame_trans hfrf
                        (scrFrame_set hmf_bd.2.1 (Nat.lt_trans hmf_bd.2.2 (by decide)))
                    refine ⟨lmf, scr_st, hlmf, hfr_st, fun y hy hnz => ?_, by framecalc⟩
                    obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
                    rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                    · rw [hwf_eq] at hyeq
                      rw [← hyeq] at hlm_z
                      exact absurd hlm_z hnz
                    · exact ⟨u, by omega, hu2, hwu, hyeq⟩
            · ftactic =>
              have hwf_c0 : scrf[(oppOff + jf).toNat]'(by rw [hoj_add]; exact hoj_sc) = wf := by
                simp only [hoj_add]; rfl
              have hwf_nb : (wf &&& 0x80000000#32) = 0#32 := by rw [← hwf_c0]; assumption
              refine ⟨lmf, scrf, hlmf, hfrf, fun y hy hnz => ?_, hmf⟩
              obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hremf y hy hnz
              rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
              · rw [hwf_eq] at hwu; exact absurd hwf_nb hwu
              · exact ⟨u, by omega, hu2, hwu, hyeq⟩
      · ftactic =>
        have hclr_f : LitMarkClear lmf := fun x hx =>
          Classical.byContradiction fun hnz => by
            obtain ⟨u, hu1, hu2, _⟩ := hremf x (hlmf ▸ hx) hnz; omega
        have hfm_mul4 := bv32_and_mask_mul4 litMask foundI hlm_k hfi_lt
        have hfm_bd := m8_mask_idx_lo litMask foundI hlm_k hfi_lt
        have hlenf : scrf.length = scr.length := hfrf.1
        have hfm_sc : (litMask + (foundI >>> (5 : Nat))).toNat < scrf.length := by
          have := hfm_bd.2.2; omega
        have h4130_m := bv32_and_imm_mul4 4130#32 (by decide)
        have h4131_m := bv32_and_imm_mul4 4131#32 (by decide)
        have h4130_lt : 4130 < scrf.length := by omega
        have h4131_lt : 4131 < scrf.length := by omega
        sym => fsteps_nogrp; ftactic =>
        rename_i m_1 pk_1 hpk_1 _ _ m_2 pk_2 hpk_2 _ _ m_f pk_f hpk_f _ hm_f
        have hfr_f : ScrFrame scr pk_f 4002 4132 := by
          rw [hpk_f, hpk_2, hpk_1]
          exact scrFrame_trans (scrFrame_trans (scrFrame_trans hfrf
            (scrFrame_set hfm_bd.2.1 (by have := hfm_bd.2.2; omega)))
            (scrFrame_set (lo := 4002) (hi := 4132) (idx := 16520 / 4) (by decide) (by decide)))
            (scrFrame_set (lo := 4002) (hi := 4132) (idx := 16524 / 4) (by decide) (by decide))
        exact hQ lmf pk_f m_f hlmf hclr_f hfr_f (by framecalc)

private def andClauseLoopExpr (pAr pLm pVals : BitVec 64) (w lit sz cv : BitVec 32)
    (kDone : Tup Val [.bool, .bool, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[.bool, .bool, i32]]) (fun _Js_done => Blocks.cons kDone Blocks.nil)
    fun Js_done =>
    Expr.group (sig := [[.bool, .bool, i32]]) (fun Js_4 =>
      Blocks.cons (fun p_44 =>
        Expr.let_ ⟨OpCode.ult i32, (Arg.var p_44.snd.snd.fst, Arg.var sz, ())⟩ fun p_45 =>
        Expr.jnz (Arg.var p_45.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var w, ())⟩ fun p_46 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p_46.fst, Arg.imm 3, ())⟩ fun p_47 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_44.snd.snd.fst, ())⟩ fun p_48 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var p_47.fst, Arg.var p_48.fst, ())⟩ fun p_49 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p_49.fst, Arg.imm 4, ())⟩ fun p_50 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_50.fst, ())⟩ fun p_51 =>
           Expr.load i32 (Arg.var p_51.fst) fun ld =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_52 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cv, ())⟩ fun p_53 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.imm 2, Arg.var p_53.fst, ())⟩ fun p_54 =>
           Expr.let_ ⟨OpCode.uge i64, (Arg.var p_52.fst, Arg.var p_54.fst, ())⟩ fun p_55 =>
           Expr.jnz (Arg.var p_55.fst)
             (Expr.jump Js_done.1 (Arg.imm false, Arg.imm false, Arg.var p_44.snd.snd.fst, ()))
             (Expr.group (sig := [[.bool, .bool]]) (fun _Js_step =>
                Blocks.cons (fun p =>
                  Expr.let_ ⟨OpCode.add i32, (Arg.var p_44.snd.snd.fst, Arg.imm 1, ())⟩ fun p_56 =>
                  Expr.jump Js_4.1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_56.fst, ()))
                  Blocks.nil) fun Js_step =>
              Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var lit, ())⟩ fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
                 Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p.fst, ())⟩ fun p =>
                 Expr.load i8 (Arg.var p.fst) fun ld_9 =>
                 Expr.group (sig := [[.bool, .bool]]) (fun _Js_val =>
                   Blocks.cons (fun p =>
                     Expr.jump Js_step.1 (Arg.var p.fst, Arg.var p.snd.fst, ()))
                     Blocks.nil) fun Js_val =>
                 Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
                 Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_9, ())⟩ fun p_56 =>
                 Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
                 Expr.let_ ⟨OpCode.sgt i32, (Arg.var p_56.fst, Arg.var p.fst, ())⟩ fun p =>
                 Expr.jnz (Arg.var p.fst)
                   (Expr.jump Js_val.1 (Arg.imm false, Arg.imm true, ()))
                   (Expr.group (sig := [[.bool]]) (fun _Js_ok =>
                      Blocks.cons (fun p =>
                        Expr.jump Js_val.1 (Arg.var p.fst, Arg.var p_44.snd.fst, ()))
                        Blocks.nil) fun Js_ok =>
                    Expr.jnz (Arg.var p_44.fst)
                      (Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
                       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_9, ())⟩ fun p_57 =>
                       Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
                       Expr.let_ ⟨OpCode.eq i32, (Arg.var p_57.fst, Arg.var p.fst, ())⟩ fun p =>
                       Expr.jnz (Arg.var p.fst)
                         (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
                          Expr.load i8 (Arg.var p.fst) fun ld =>
                          Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld, ())⟩ fun p_58 =>
                          Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p.fst, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.eq i32, (Arg.var p_58.fst, Arg.var p.fst, ())⟩ fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (Expr.jump Js_ok.1 (Arg.imm false, ()))
                            (Expr.jump Js_ok.1 (Arg.var p_44.fst, ())))
                         (Expr.jump Js_ok.1 (Arg.var p_44.fst, ())))
                      (Expr.jump Js_ok.1 (Arg.var p_44.fst, ()))))
                (Expr.jump Js_step.1 (Arg.var p_44.fst, Arg.var p_44.snd.fst, ()))))
          (Expr.jump Js_done.1 (Arg.var p_44.fst, Arg.var p_44.snd.fst,
            Arg.var p_44.snd.snd.fst, ())))
      Blocks.nil) fun Js_4 => Expr.jump Js_4.1 (Arg.imm true, Arg.imm false, Arg.imm 0, ())

private theorem and_clause_loop_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar : List (BitVec 32)) (vals lm : List (BitVec 8)) (R_loop : Mem 64 → Prop)
    (w lit sz : BitVec 32) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (kDone : Tup Val [.bool, .bool, i32] → Expr Val Cont [.bool])
    (hcv_lt : h.cur_vars.toNat < 2 ^ 31)
    (hvals_len : 2 * h.cur_vars.toNat ≤ vals.length)
    (hlm_len : 2 * h.cur_vars.toNat ≤ lm.length)
    (hw_sz : w.toNat + 3 + sz.toNat ≤ ar.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ R_loop) m)
    (hkDone : ∀ (ok sat : Bool) (kf : BitVec 32),
      (ok = true → ∀ k' < sz.toNat,
        (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      (sat = true → ∀ k' < sz.toNat,
        (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      wp Γ Q X (kDone (ok, sat, kf, ())) m) :
    wp Γ Q X (andClauseLoopExpr h.arena h.lit_mark h.values w lit sz
      (BitVec.setWidth 32 h.cur_vars) kDone) m := by
  have hcv32 : (BitVec.setWidth 32 h.cur_vars).toNat = h.cur_vars.toNat := by grind
  unfold andClauseLoopExpr
  refine wp_join_group (ts := [.bool, .bool, i32])
    (fun (ok_f, sat_f, _) mf => mf = m ∧
      (ok_f = true → ∀ k' < sz.toNat,
        (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (sat_f = true → ∀ k' < sz.toNat,
        (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat)) ?_ ?_
  · rintro _ ⟨ok_f, sat_f, kf, ⟨⟩⟩ mf ⟨hmf_eq, hok, hsat⟩
    rw [hmf_eq, Blocks.get_here]; exact hkDone ok_f sat_f kf hok hsat
  · intro Js_done hJs_done
    refine wp_loop_group (ts := [.bool, .bool, i32])
      (fun rem (_, _, k, _) mk => mk = m ∧ k.toNat ≤ sz.toNat ∧ rem = sz.toNat - k.toNat ∧
        ∀ k' < k.toNat, (ar[w.toNat + 3 + k']?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ?_ ?_
    · rintro Js_4 rem ⟨ok_k, sat_k, k, ⟨⟩⟩ mk hLk ⟨hmk_eq, hk_le, rfl, hok_lits⟩
      rw [hmk_eq] at *; clear hmk_eq mk
      rw [Blocks.get_here]; dsimp only
      have hwk_mul4 := bv32_and_w3k_mul4 w k
      sym =>
        fsteps_nogrp
        · ftactic =>
          exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hwk_ar : w.toNat + 3 + k.toNat < ar.length := by omega
          have hwk_ar_c0 : (((w.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4) <
              ar.length := by rw [hwk_mul4]; exact hwk_ar
          let l := ar[w.toNat + 3 + k.toNat]'hwk_ar
          have hl_c0 : ar[((w.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'hwk_ar_c0 =
              l := by simp only [hwk_mul4]; rfl
          have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by
            have hidx_eq : (w.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                w.toNat + 3 + k.toNat := by grind
            dsimp only [l]
            simp only [hidx_eq] at *
            grind
          have hl_vals : ((ar[((w.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'
              hwk_ar_c0).setWidth 64).toNat < vals.length := by
            rw [hl_c0, bv32_setWidth64_toNat]; omega
          have hln_xor := bv32_xor1_lt l hl_lt
          have hln_lm : (((ar[((w.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'
              hwk_ar_c0) ^^^ 1#32).setWidth 64).toNat < lm.length := by
            rw [hl_c0, bv32_setWidth64_toNat]; omega
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
          refine wp_join_group (ts := [.bool, .bool]) (fun _ mk => mk = m) ?_ ?_
          · rintro _ ⟨ok', sat', ⟨⟩⟩ mk hmk_eq
            rw [hmk_eq, Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
            exact hLk (sz.toNat - (k + 1#32).toNat) (ok', sat', k + 1#32, ()) m (by grind)
              ⟨rfl, by grind, rfl, fun k' hk' => by
                rw [hk1] at hk'
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
                · exact hok_lits k' hlt
                · rw [getElem?_getD_eq ar hwk_ar 0#32]; exact hl_lt⟩
          · intro Js_step hJs_step
            sym =>
              fsteps_nogrp
              · ftactic =>
                refine wp_join_group (ts := [.bool, .bool]) (fun _ mk => mk = m) ?_ ?_
                · rintro _ ⟨ok', sat', ⟨⟩⟩ mk hmk_eq
                  rw [hmk_eq, Blocks.get_here]; exact hJs_step (ok', sat', ()) m rfl
                · intro Js_val hJs_val
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic =>
                      refine wp_join_group (ts := [.bool]) (fun _ mk => mk = m) ?_ ?_
                      · rintro _ ⟨ok', ⟨⟩⟩ mk hmk_eq
                        rw [hmk_eq, Blocks.get_here]; exact hJs_val (ok', sat_k, ()) m rfl
                      · intro Js_ok hJs_ok
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact rfl
                          · ftactic => exact rfl
                          · ftactic => exact rfl
                          · ftactic => exact rfl
              · ftactic => exact rfl
        · ftactic =>
          have hk_eq : k.toNat = sz.toNat := by omega
          exact ⟨rfl, fun _ k' hk' => hok_lits k' (hk_eq ▸ hk'),
            fun _ k' hk' => hok_lits k' (hk_eq ▸ hk')⟩
    · intro Js_4 hJs_4
      simp only [wp_jump]
      exact hJs_4 sz.toNat (true, false, 0#32, ()) m
        ⟨rfl, Nat.zero_le _, rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩

private structure AndSearchInv (h : FullHdr) (hp : BitVec 64) (litOff litN : BitVec 32)
    (vs : ArrVals) (lm1 : List (BitVec 8)) (R : Mem 64 → Prop) (i : BitVec 32)
    (hi : FullHdr) (vsi : ArrVals) (mi : Mem 64) : Prop where
  i_le : i.toNat ≤ litN.toNat
  hdr_rel : GatesBveHdrRel h hi
  lens : ArrLensOk hi bveGateM8Arrs vsi
  vals_eq : vsi.values = vs.values
  wv_eq : vsi.watch_vec = vs.watch_vec
  ws_eq : vsi.watch_stk = vs.watch_stk
  qs_eq : vsi.q_stamp = vs.q_stamp
  sc_eq : vsi.score = vs.score
  fl_rel : BveFlagsRel vs.values vs.flags vsi.flags
  garb : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
    vs.arena vsi.arena
  scr_fr : ScrFrame vs.scratch_buf vsi.scratch_buf 4133 4134
  hidx_le : (vsi.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  mem_ok : (Eq (hi.At hp) ⋆ array (t := i8) hi.lit_mark lm1 ⋆
    array (t := i32) hi.arena vsi.arena ⋆ array (t := i8) hi.values vs.values ⋆
    array (t := i32) hi.scratch_buf vsi.scratch_buf ⋆ ArrSet hi andRestArrs vsi ⋆ R) mi

private def andSearchCandExpr (hp pAr pLm pVals : BitVec 64) (w sz lit acap cv i : BitVec 32)
    (B2 : Cont [i32, i32]) (Js_2 : Cont [i32]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun _Js =>
    Blocks.cons (fun p => Expr.jump Js_2 (Arg.var p.fst, ())) Blocks.nil) fun Js_3 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var w, ())⟩ fun p_38 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_38.fst, Arg.imm 3, ())⟩ fun p_39 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var sz, ())⟩ fun p_40 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p_39.fst, Arg.var p_40.fst, ())⟩ fun p_41 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var acap, ())⟩ fun p_42 =>
  Expr.let_ ⟨OpCode.ule i64, (Arg.var p_41.fst, Arg.var p_42.fst, ())⟩ fun p_43 =>
  Expr.jnz (Arg.var p_43.fst)
    (andClauseLoopExpr pAr pLm pVals w lit sz cv (fun p_44 =>
      Expr.group (sig := [[]]) (fun _Js_5 =>
        Blocks.cons (fun _ =>
          Expr.jnz (Arg.var p_44.fst)
            (Expr.jump B2 (Arg.var i, Arg.var i, ()))
            (Expr.jump Js_3.1 (Arg.imm 4294967295, ()))) Blocks.nil) fun Js =>
      Expr.jnz (Arg.var p_44.snd.fst)
        (Expr.call (as := [i64, i32, i32]) (bs := [])
          "kissat_bve_elim_clause"
          (Arg.var hp, Arg.var w, Arg.imm 4294967295, ())
          fun _ => Expr.jump Js.1 ())
        (Expr.jump Js.1 ())))
    (Expr.jump Js_3.1 (Arg.imm 4294967295, ()))

private theorem and_search_cand_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    (h hi : FullHdr) (hp : BitVec 64) (vs vsi : ArrVals) (lm1 : List (BitVec 8))
    (R : Mem 64 → Prop) (litOff litN lit i w sz : BitVec 32) (mi : Mem 64)
    (Q : Post [.bool]) (X : XPost) (B2 : Cont [i32, i32]) (Js_2 : Cont [i32])
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlen : ArrLensOk h bveGateM8Arrs vs) (hlm1 : lm1.length = 2 * h.max_vars.toNat)
    (hlo_bd : litOff.toNat + litN.toNat ≤ 4002)
    (hi_le : i.toNat ≤ litN.toNat) (hi_lt : i.toNat < litN.toNat)
    (hrel_i : GatesBveHdrRel h hi) (hlen_i : ArrLensOk hi bveGateM8Arrs vsi)
    (hv_i : vsi.values = vs.values) (hwv_i : vsi.watch_vec = vs.watch_vec)
    (hws_i : vsi.watch_stk = vs.watch_stk) (hqs_i : vsi.q_stamp = vs.q_stamp)
    (hsc_i : vsi.score = vs.score) (hfl_i : BveFlagsRel vs.values vs.flags vsi.flags)
    (hgarb_i : GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
      vs.arena vsi.arena)
    (hfr_i : ScrFrame vs.scratch_buf vsi.scratch_buf 4133 4134)
    (hhidx_i : (vsi.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hw_nb : (w &&& 0x80000000#32) = 0#32)
    (hw2_lt : w.toNat + 2 < vsi.arena.length)
    (hsz_val : sz = vsi.arena[w.toNat + 2]'hw2_lt)
    (hw_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w)
    (hw_cur : vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w)
    (hmi : (Eq (hi.At hp) ⋆ array (t := i8) hi.lit_mark lm1 ⋆
      array (t := i32) hi.arena vsi.arena ⋆ array (t := i8) hi.values vs.values ⋆
      array (t := i32) hi.scratch_buf vsi.scratch_buf ⋆ ArrSet hi andRestArrs vsi ⋆ R) mi)
    (hB2 : ∀ (fi io : BitVec 32) (mf : Mem 64),
      (∃ (hf : FullHdr) (vsf : ArrVals),
        AndSearchInv h hp litOff litN vs lm1 R 0#32 hf vsf mf ∧
        (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
          GateClauseOk vsf.arena h.cur_vars.toNat
            (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat)) →
      B2 (fi, io, ()) mf)
    (hJs_2 : ∀ (r : BitVec 32) (m_next : Mem 64),
      (∃ (hj : FullHdr) (vsj : ArrVals),
        AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj m_next) →
      Js_2 (r, ()) m_next) :
    wp Γ Q X (andSearchCandExpr hp h.arena h.lit_mark h.values w sz lit
      (BitVec.setWidth 32 h.arena_cap) (BitVec.setWidth 32 h.cur_vars) i B2 Js_2) mi := by
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hsc
  have hcv := hb.cur_vars_le
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  obtain ⟨hcv_i, _hmv, hac_i, _hsc, hwl_i, har_i, hv_f_i, hlm_f_i, _hscr_f_i⟩ :=
    gatesBveHdrRel_fields hrel_i
  have hb_i : GatesBveBounds hi := gatesBveHdrRel_bounds hb hrel_i
  have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
    (hlen_i .arena (by decide)).trans (by rw [expectedArrLen, hac_i])
  have hscr_i_len : vsi.scratch_buf.length = h.scratch_cap.toNat :=
    (hlen_i .scratch_buf (by decide)).trans (by rw [expectedArrLen, _hsc])
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlo_sc : litOff.toNat + i.toNat < vsi.scratch_buf.length := by omega
  have hi1 : (i + 1#32).toNat = i.toNat + 1 := by grind
  have hinv_next : AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hi vsi mi :=
    ⟨by omega, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
      hgarb_i, hfr_i, hhidx_i, hmi⟩
  unfold andSearchCandExpr
  refine wp_join_group (ts := [i32]) (fun _ m_next =>
    ∃ (hj : FullHdr) (vsj : ArrVals),
      AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj m_next) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m_next hinv_next'
    rw [Blocks.get_here]; exact hJs_2 r m_next hinv_next'
  · intro Js_3 hJs_3
    have hsz_lt_opt : w.toNat + 3 + sz.toNat ≤ vsi.arena.length →
        wp Γ Q X (andClauseLoopExpr h.arena h.lit_mark h.values w lit sz
          (BitVec.setWidth 32 h.cur_vars) (fun p_44 =>
            Expr.group (sig := [[]]) (fun _Js_5 =>
              Blocks.cons (fun _ =>
                Expr.jnz (Arg.var p_44.fst)
                  (Expr.jump B2 (Arg.var i, Arg.var i, ()))
                  (Expr.jump Js_3 (Arg.imm 4294967295, ()))) Blocks.nil) fun Js =>
            Expr.jnz (Arg.var p_44.snd.fst)
              (Expr.call (as := [i64, i32, i32]) (bs := [])
                "kissat_bve_elim_clause"
                (Arg.var hp, Arg.var w, Arg.imm 4294967295, ())
                fun _ => Expr.jump Js.1 ())
              (Expr.jump Js.1 ()))) mi := by
      intro hsz_lt
      have hmi_loop : (Eq (hi.At hp) ⋆ array (t := i32) hi.arena vsi.arena ⋆
          array (t := i8) hi.values vs.values ⋆ array (t := i8) hi.lit_mark lm1 ⋆
          (array (t := i32) hi.scratch_buf vsi.scratch_buf ⋆
            ArrSet hi andRestArrs vsi ⋆ R)) mi := by framecalc
      rw [← har_i, ← hv_f_i, ← hlm_f_i, ← hcv_i]
      refine and_clause_loop_wp Γ hi hp vsi.arena vs.values lm1 _ w lit sz mi Q X _
        (by rw [hcv_i]; omega) (by rw [hcv_i]; omega) (by rw [hcv_i]; omega) hsz_lt hmi_loop ?_
      intro ok_f sat_f _kf hok_c hsat_c
      rw [hcv_i] at hok_c hsat_c
      have hw_mask : ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat w.toNat :=
        ⟨i.toNat, hi_lt, by rw [hw_orig]; exact hw_nb, congrArg BitVec.toNat hw_orig.symm⟩
      refine wp_join0 (fun mj => ∃ (hj : FullHdr) (vsj : ArrVals),
        AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj mj ∧
        (ok_f = true →
          vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w ∧
          GateClauseOk vsj.arena h.cur_vars.toNat w.toNat)) ?_ ?_
      · rintro _ mj ⟨hj, vsj, inv_j, hok_w⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
            obtain ⟨hw_j_eq, hcl_j⟩ := hok_w (by assumption)
            have inv_j0 : AndSearchInv h hp litOff litN vs lm1 R 0#32 hj vsj mj :=
              ⟨Nat.zero_le _, inv_j.hdr_rel, inv_j.lens, inv_j.vals_eq,
                inv_j.wv_eq, inv_j.ws_eq, inv_j.qs_eq, inv_j.sc_eq,
                inv_j.fl_rel, inv_j.garb, inv_j.scr_fr, inv_j.hidx_le, inv_j.mem_ok⟩
            have hlo_orig : litOff.toNat + i.toNat < vs.scratch_buf.length :=
              hfr_i.1 ▸ hlo_sc
            have hw_jf_eq : vsj.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
              have h1 := hfr_i.2 (litOff.toNat + i.toNat) hlo_orig (Or.inl (by omega))
              have h2 := inv_j.scr_fr.2 (litOff.toNat + i.toNat) hlo_orig (Or.inl (by omega))
              rw [h2, ← h1, hw_j_eq]
            exact ⟨hj, vsj, inv_j0, fun _ =>
              ⟨hi_lt, by rw [hw_jf_eq]; exact hw_nb, by rw [hw_jf_eq]; exact hcl_j⟩⟩
          · ftactic => exact ⟨hj, vsj, inv_j⟩
      · intro Jsat hJsat
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hw_ok_i : GateClauseOk vsi.arena hi.cur_vars.toNat w.toNat := by
              rw [hcv_i]
              refine ⟨by rw [getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val]; exact hsz_lt,
                fun k' hk' => by
                  rw [getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val] at hk'
                  exact hsat_c (by assumption) k' hk'⟩
            have hlay_i : WatchStackLayout hi.cur_vars.toNat hi.wlen.toNat
                vsi.watch_vec vsi.watch_stk := by
              rw [hcv_i, hwl_i, hwv_i, hws_i]; exact hlay
            have hhidx_ii : (vsi.scratch_buf[bveHeapIdx hi]?.getD 0#32).toNat ≤
                hi.cur_vars.toNat := by
              rw [bveHeapIdx_eq_of_hdrRel hrel_i, hcv_i]; exact hhidx_i
            have hlen_ie : ArrLensOk hi bveElimClauseArrs vsi :=
              fun a ha => hlen_i a (by simp [bveGateM8Arrs, ha])
            refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
            dsimp only [bveElimClauseSpec, vals, Arg.val]
            refine ⟨hi, vsi, array (t := i8) hi.lit_mark lm1 ⋆ R,
              hb_i, hlen_ie, hw_ok_i, hlay_i, hhidx_ii, ?_,
              fun h' vs' m' hrel' hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb'
                hfr' hhidx' hm' => ?_⟩
            · rw [arrSet_bveElim_split]; framecalc using hmi
            · have hfr_f := scrFrame_4133_trans hfr_i hfr'.1 (fun k' hk' hne =>
                hfr'.2 k' hk' (by
                  rw [bveHeapIdx_eq_of_hdrRel hrel_i, hhidx_eq]
                  exact if hlt : k' < 4133 then Or.inl hlt else Or.inr (by omega)))
              have hgarb_f : GateClausesMarkedGarb
                  (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
                  vs.arena vs'.arena :=
                gateClausesMarkedGarb_trans hgarb_i
                  (gateClausesMarkedGarb_mono hgarb' fun _ heq => heq ▸ hw_mask)
              have hhidx_f : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                  h.cur_vars.toNat := by
                rw [← bveHeapIdx_eq_of_hdrRel hrel_i, ← hcv_i]; exact hhidx'
              have hv'_orig : vs'.values = vs.values := hv'.trans hv_i
              have hfl'_i : BveFlagsRel vs.values vsi.flags vs'.flags := by
                simpa only [hv_i] using hfl'
              let vs'_m8 := vs'.set .lit_mark lm1
              have hlen_m8 : ArrLensOk h' bveGateM8Arrs vs'_m8 :=
                arrLensOk_gateM8_of_elim (gatesBveHdrRel_trans hrel_i hrel') hlen' hlm1
              have hcl_j : GateClauseOk vs'_m8.arena h.cur_vars.toNat w.toNat := by
                dsimp only [vs'_m8, ArrVals.set]
                have h2_eq : vs'.arena[w.toNat + 2]? = vsi.arena[w.toNat + 2]? := by
                  rcases hgarb'.2 (w.toNat + 2) (by omega) with heq | ⟨heq, _⟩
                  · exact heq
                  · omega
                refine ⟨?_, fun k' hk' => ?_⟩
                · rw [hgarb'.1, h2_eq, getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val]
                  exact hsz_lt
                · rw [h2_eq, getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val] at hk'
                  have hk_ar : w.toNat + 3 + k' < vsi.arena.length := by omega
                  have hk_eq : vs'.arena[w.toNat + 3 + k']? = vsi.arena[w.toNat + 3 + k']? := by
                    rcases hgarb'.2 (w.toNat + 3 + k') hk_ar with heq | ⟨heq, _⟩
                    · exact heq
                    · omega
                  rw [hk_eq]
                  exact Nat.lt_of_lt_of_le (hw_ok_i.2 k' (by
                    have hsz' : (vsi.arena[w.toNat + 2]?.getD 0#32).toNat = sz.toNat := by
                      rw [getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val]
                    rw [hsz']; exact hk')) (by rw [hcv_i]; exact Nat.le_refl _)
              obtain ⟨_, _, _, _, _, _, _, hlm_f_j, _⟩ :=
                gatesBveHdrRel_fields (gatesBveHdrRel_trans hrel_i hrel')
              have hrest_m8 : ArrSet h' andRestArrs vs'_m8 = ArrSet h' andRestArrs vs' :=
                ArrSet.congr_vals fun a ha => by
                  have hne : a ≠ .lit_mark := fun heq => by
                    subst heq; simp [andRestArrs] at ha
                  exact ArrVals.get_set_ne vs' hne lm1
              rw [arrSet_bveElim_split] at hm'
              refine hJsat m' ⟨h', vs'_m8, ⟨by omega,
                gatesBveHdrRel_trans hrel_i hrel', hlen_m8,
                hv'_orig, hwv'.trans hwv_i, hws'.trans hws_i, hqs'.trans hqs_i,
                hsc'.trans hsc_i, bveFlagsRel_trans hfl_i hfl'_i,
                hgarb_f, hfr_f, hhidx_f, ?_⟩, fun _ => ⟨hw_cur, hcl_j⟩⟩
              rw [hrest_m8, hlm_f_j, ← hlm_f_i]
              dsimp only [vs'_m8, ArrVals.set]
              framecalc
          · ftactic =>
            refine ⟨hi, vsi, hinv_next, fun hok_t => ⟨hw_cur,
              ⟨by rw [getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val]; exact hsz_lt,
               fun k' hk' => by
                 rw [getElem?_getD_eq vsi.arena hw2_lt 0#32, ← hsz_val] at hk'
                 exact hok_c hok_t k' hk'⟩⟩⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hsz_lt : w.toNat + 3 + sz.toNat ≤ vsi.arena.length := by
          have : w.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat := by grind
          omega
        exact hsz_lt_opt hsz_lt
      · ftactic => exact ⟨hi, vsi, hinv_next⟩

private def andSearchExpr (hp pAr pScr pLm pVals : BitVec 64)
    (litOff litN lit acap cv : BitVec 32)
    (after : Tup Val [i32, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons after Blocks.nil) fun B2 =>
  Expr.group (sig := [[i32]]) (fun Js_1 =>
    Blocks.cons (fun p_17 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_17.fst, Arg.var litN, ())⟩ fun p_18 =>
      Expr.jnz (Arg.var p_18.fst)
        (Expr.let_ ⟨OpCode.add i32, (Arg.var litOff, Arg.var p_17.fst, ())⟩ fun p_19 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_19.fst, ())⟩ fun p_20 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_20.fst, Arg.imm 4, ())⟩ fun p_21 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_21.fst, ())⟩ fun p_22 =>
         Expr.load i32 (Arg.var p_22.fst) fun ld_6 =>
         Expr.group (sig := [[i32]]) (fun _Js =>
           Blocks.cons (fun _p =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_17.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump Js_1.1 (Arg.var p.fst, ())) Blocks.nil) fun Js_2 =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.imm 2147483648, ())⟩ fun p_23 =>
         Expr.let_ ⟨OpCode.eq i32, (Arg.var p_23.fst, Arg.imm 0, ())⟩ fun p_24 =>
         Expr.jnz (Arg.var p_24.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_25 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p_25.fst, Arg.imm 2, ())⟩ fun p_26 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var acap, ())⟩ fun p_27 =>
            Expr.let_ ⟨OpCode.ult i64, (Arg.var p_26.fst, Arg.var p_27.fst, ())⟩ fun p_28 =>
            Expr.jnz (Arg.var p_28.fst)
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_29 =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_30.fst, ())⟩ fun p_31 =>
               Expr.load i32 (Arg.var p_31.fst) fun ld_7 =>
               Expr.let_ ⟨OpCode.and i32, (Arg.var ld_7, Arg.imm 524288, ())⟩ fun p_32 =>
               Expr.let_ ⟨OpCode.eq i32, (Arg.var p_32.fst, Arg.imm 0, ())⟩ fun p_33 =>
               Expr.jnz (Arg.var p_33.fst)
                 (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_34 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var p_34.fst, Arg.imm 2, ())⟩ fun p_35 =>
                  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_35.fst, Arg.imm 4, ())⟩ fun p_36 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_36.fst, ())⟩ fun p_37 =>
                  Expr.load i32 (Arg.var p_37.fst) fun ld_8 =>
                  andSearchCandExpr hp pAr pLm pVals ld_6 ld_8 lit acap cv p_17.fst B2.1 Js_2.1)
                 (Expr.jump Js_2.1 (Arg.imm 4294967295, ())))
              (Expr.jump Js_2.1 (Arg.imm 4294967295, ())))
           (Expr.jump Js_2.1 (Arg.imm 4294967295, ())))
        (Expr.jump B2.1 (Arg.imm 4294967295, Arg.var p_17.fst, ())))
    Blocks.nil) fun Js_1 => Expr.jump Js_1.1 (Arg.imm 0, ())

private theorem and_search_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec)
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (lm1 : List (BitVec 8))
    (R : Mem 64 → Prop) (litOff litN lit : BitVec 32) (m1 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (after : Tup Val [i32, i32] → Expr Val Cont [.bool])
    (hb : GatesBveBounds h) (hcap16 : 16384 ≤ h.scratch_cap.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlen : ArrLensOk h bveGateM8Arrs vs)
    (hlm1 : lm1.length = 2 * h.max_vars.toNat)
    (hln : litN.toNat ≤ 2001) (hlo_cases : litOff = 0#32 ∨ litOff = 2001#32)
    (hhidx : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm1 ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h andRestArrs vs ⋆ R) m1)
    (hAfter : ∀ (fi io : BitVec 32) (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      GatesBveHdrRel h hf → ArrLensOk hf bveGateM8Arrs vsf →
      vsf.values = vs.values →
      vsf.watch_vec = vs.watch_vec → vsf.watch_stk = vs.watch_stk →
      vsf.q_stamp = vs.q_stamp → vsf.score = vs.score →
      BveFlagsRel vs.values vs.flags vsf.flags →
      GateClausesMarkedGarb (ScrMaskNonBinAt vs.scratch_buf litOff.toNat litN.toNat)
        vs.arena vsf.arena →
      ScrFrame vs.scratch_buf vsf.scratch_buf 4133 4134 →
      (vsf.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
        (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
        GateClauseOk vsf.arena h.cur_vars.toNat
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat) →
      (Eq (hf.At hp) ⋆ array (t := i8) hf.lit_mark lm1 ⋆
        array (t := i32) hf.arena vsf.arena ⋆ array (t := i8) hf.values vs.values ⋆
        array (t := i32) hf.scratch_buf vsf.scratch_buf ⋆ ArrSet hf andRestArrs vsf ⋆ R) mf →
      wp Γ Q X (after (fi, io, ())) mf) :
    wp Γ Q X (andSearchExpr hp h.arena h.scratch_buf h.lit_mark h.values
      litOff litN lit (BitVec.setWidth 32 h.arena_cap)
      (BitVec.setWidth 32 h.cur_vars) after) m1 := by
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hsc
  have hcv := hb.cur_vars_le
  have hlo_bd : litOff.toNat + litN.toNat ≤ 4002 := by
    rcases hlo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  unfold andSearchExpr
  refine wp_join_group (ts := [i32, i32]) (fun (fi, _) mf =>
    ∃ (hf : FullHdr) (vsf : ArrVals),
      AndSearchInv h hp litOff litN vs lm1 R 0#32 hf vsf mf ∧
      (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
        (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
        GateClauseOk vsf.arena h.cur_vars.toNat
          (vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32).toNat)) ?_ ?_
  · rintro _ ⟨fi, io, ⟨⟩⟩ mf ⟨hf, vsf, hinv, hfi_ok⟩
    rw [Blocks.get_here]
    exact hAfter fi io hf vsf mf hinv.hdr_rel hinv.lens hinv.vals_eq
      hinv.wv_eq hinv.ws_eq hinv.qs_eq hinv.sc_eq hinv.fl_rel hinv.garb
      hinv.scr_fr hinv.hidx_le hfi_ok hinv.mem_ok
  · intro B2 hB2
    refine wp_loop_group (ts := [i32]) (fun rem (i, _) mi =>
      ∃ (hi : FullHdr) (vsi : ArrVals), rem = litN.toNat - i.toNat ∧
        AndSearchInv h hp litOff litN vs lm1 R i hi vsi mi) ?_ ?_
    · rintro L2 rem ⟨i, ⟨⟩⟩ mi hL2 ⟨hi, vsi, rfl, inv⟩
      rcases inv with ⟨hi_le, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i,
        hfl_i, hgarb_i, hfr_i, hhidx_i, hmi⟩
      have hflds_i := gatesBveHdrRel_fields hrel_i
      have har_i_len : vsi.arena.length = h.arena_cap.toNat :=
        (hlen_i .arena (by decide)).trans (by rw [expectedArrLen, hflds_i.2.2.1])
      have hscr_i_len : vsi.scratch_buf.length = h.scratch_cap.toNat :=
        (hlen_i .scratch_buf (by decide)).trans (by rw [expectedArrLen, hflds_i.2.2.2.1])
      have hinv0 : AndSearchInv h hp litOff litN vs lm1 R 0#32 hi vsi mi :=
        ⟨Nat.zero_le _, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
          hgarb_i, hfr_i, hhidx_i, hmi⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hi_lt : i.toNat < litN.toNat := by assumption
          have hlo_add := bv32_and_add_toNat litOff i (by omega)
          have hlo_mul4 := bv32_and_idx_mul4 litOff i (by omega)
          have hlo_sc : litOff.toNat + i.toNat < vsi.scratch_buf.length := by omega
          let w := vsi.scratch_buf[litOff.toNat + i.toNat]'hlo_sc
          have hw_cur : vsi.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w :=
            getElem?_getD_eq vsi.scratch_buf hlo_sc 0#32
          have hw_eq_orig : vs.scratch_buf[litOff.toNat + i.toNat]?.getD 0#32 = w := by
            have := hfr_i.2 (litOff.toNat + i.toNat) (by omega) (Or.inl (by omega))
            rw [← this, hw_cur]
          have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
          refine wp_join_group (ts := [i32]) (fun _ m_next =>
            ∃ (hj : FullHdr) (vsj : ArrVals),
              AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hj vsj m_next) ?_ ?_
          · rintro _ ⟨_r, ⟨⟩⟩ m_next ⟨hj, vsj, inv_j⟩
            rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic =>
            exact hL2 (litN.toNat - (i + 1#32).toNat) (i + 1#32, ()) m_next (by omega)
              ⟨hj, vsj, rfl, inv_j⟩
          · intro Js_2 hJs_2
            have hinv_next : AndSearchInv h hp litOff litN vs lm1 R (i + 1#32) hi vsi mi :=
              ⟨by omega, hrel_i, hlen_i, hv_i, hwv_i, hws_i, hqs_i, hsc_i, hfl_i,
                hgarb_i, hfr_i, hhidx_i, hmi⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hw_c0 : vsi.scratch_buf[(litOff + i).toNat]'(by rw [hlo_add]; exact hlo_sc) =
                    w := by
                  simp only [hlo_add]; rfl
                have hw_nb : (w &&& 0x80000000#32) = 0#32 := by rw [← hw_c0]; assumption
                have hw2_lt : w.toNat + 2 < vsi.arena.length := by grind
                have hw_mul4 : ((w.setWidth 64) * 4#64).toNat / 4 = w.toNat := by grind
                have hw_bd : ((w.setWidth 64) * 4#64).toNat / 4 < vsi.arena.length := by
                  rw [hw_mul4]; omega
                have hw2_mul4 := bv32_and_w2_mul4 w
                have hw2_c0 : (((vsi.scratch_buf[(litOff + i).toNat]'(
                    by rw [hlo_add]; exact hlo_sc)).setWidth 64 + 2#64) * 4#64).toNat / 4 <
                    vsi.arena.length := by
                  rw [hw_c0, hw2_mul4]; exact hw2_lt
                sym => fsteps_nogrp; ftactic =>
                let sz := vsi.arena[w.toNat + 2]'hw2_lt
                simp only [hw_c0, hw2_mul4]
                exact and_search_cand_wp Γ hElim h hi hp vs vsi lm1 R litOff litN lit i w sz mi
                  Q X B2 Js_2 hb hcap16 hlay hlen hlm1 hlo_bd hi_le hi_lt hrel_i hlen_i
                  hv_i hwv_i hws_i hqs_i hsc_i hfl_i hgarb_i hfr_i hhidx_i hw_nb hw2_lt rfl
                  hw_eq_orig hw_cur hmi
                  (fun fi io mf hex => hB2 (fi, io, ()) mf hex)
                  (fun r m_next hex => hJs_2 (r, ()) m_next hex)
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
              · ftactic => exact ⟨hi, vsi, hinv_next⟩
        · ftactic => exact ⟨hi, vsi, hinv0, fun hbad => absurd rfl hbad⟩
    · intro L2 hL2
      simp only [wp_jump]
      exact hL2 litN.toNat (0#32, ()) m1
        ⟨h, vs, rfl, ⟨Nat.zero_le _, gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
          bveFlagsRel_refl vs.values vs.flags, gateClausesMarkedGarb_refl _ vs.arena,
          scrFrame_refl vs.scratch_buf _ _, hhidx, hm1⟩⟩

/-- Canonical FrameCalc WP proof for `kissat_find_and_gate`. -/
public theorem kissat_find_and_gate_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, findAndGateSpec a m Q X →
      Func.wp Γ kissat_find_and_gate_body a m Q X := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap16, hlen, hlm_clr, hlay, hln, hon, _hl_ok, ho_ok, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  have hwc := hb.wcap_lt
  have hsc := hb.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv := hb.cur_vars_le
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_ge : 16384 ≤ vs.scratch_buf.length := by
    dsimp only [gatesM8] at hcap16; omega
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap16
  let litOff_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 0#32 else 2001#32
  let oppOff_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 2001#32 else 0#32
  let litMask_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 4002#32 else 4066#32
  let oppMask_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 4066#32 else 4002#32
  have hln_le : lit_n.toNat ≤ 2001 := hln
  have hon_le : opp_n.toNat ≤ 2001 := hon
  rw [arrSet_bveGateM8_split] at hm0
  unfold Func.wp kissat_find_and_gate_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = litOff_spec) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp only [litOff_spec, hp1] <;>
    first | rfl | exact absurd hp1 (by assumption) | exact absurd (by assumption) hp1) }
  rintro _ litOff hlo; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = oppOff_spec) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp only [oppOff_spec, hp1] <;>
    first | rfl | exact absurd hp1 (by assumption) | exact absurd (by assumption) hp1) }
  rintro _ oppOff hoo; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = litMask_spec) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp only [litMask_spec, hp1] <;>
    first | rfl | exact absurd hp1 (by assumption) | exact absurd (by assumption) hp1) }
  rintro _ litMask hlmk; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = oppMask_spec) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp only [oppMask_spec, hp1] <;>
    first | rfl | exact absurd hp1 (by assumption) | exact absurd (by assumption) hp1) }
  rintro _ oppMask homk; rw [Blocks.get_here]
  have hlo_cases : litOff = 0#32 ∨ litOff = 2001#32 := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litOff_spec, hp1]
  have hoo_cases : oppOff = 0#32 ∨ oppOff = 2001#32 := by
    rw [hoo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [oppOff_spec, hp1]
  have hlo_bd : litOff.toNat + lit_n.toNat ≤ 4002 := by
    rcases hlo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  have hoo_bd : oppOff.toNat + opp_n.toNat ≤ 4002 := by
    rcases hoo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  have hlm_k : litMask = 4002#32 ∨ litMask = 4066#32 := by
    rw [hlmk]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litMask_spec, hp1]
  have hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32 := by
    rw [homk]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [oppMask_spec, hp1]
  have ho_ok' : ∀ j < opp_n.toNat,
      GateBinEntryOk h.cur_vars.toNat (vs.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
    intro j hj hbin; rw [hoo] at hbin ⊢; by_cases hp1 : (lit &&& 1#32) = 0#32
    · have := ho_ok j hj
      simp [oppOff_spec, hp1, gatesM8] at this hbin ⊢
      exact gateEntry_bin_lt this hbin
    · have := ho_ok j hj
      simp [oppOff_spec, hp1] at this hbin ⊢
      exact gateEntry_bin_lt this hbin
  have hlo_iff : (if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0) = litOff.toNat := by
    rw [hlo]; by_cases hp1 : (lit &&& 1#32) = 0#32 <;> simp [litOff_spec, hp1, gatesM8]
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 8))
    (fun st => (st.1, st.2.1, ())) (fun st => opp_n.toNat - st.2.1.toNat)
    (fun (marked, j, lm1) m1 =>
      lm1.length = vs.lit_mark.length ∧ j.toNat ≤ opp_n.toNat ∧
      (∀ x < vs.lit_mark.length, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ t < opp_n.toNat,
          (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          x = (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h andRestArrs vs ⋆ R) m1) ?_ ?_
  · intro L1 hL1
    sym => fsteps_nogrp; ftactic =>
    exact hL1 (0#32, 0#32, vs.lit_mark) m0
      ⟨rfl, Nat.zero_le _, fun x hx hnz => absurd (hlm_clr x hx) hnz, by framecalc⟩
  · rintro L1 ⟨marked, j, lm1⟩ m1 ⟨hlm1, hj_le, hmk1, hm1⟩ hRec1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < opp_n.toNat := by assumption
          have hoj_mul4 := bv32_and_idx_mul4 oppOff j (by omega)
          have hoj_add := bv32_and_add_toNat oppOff j (by omega)
          have hoj_sc : oppOff.toNat + j.toNat < vs.scratch_buf.length := by omega
          let w1 := vs.scratch_buf[oppOff.toNat + j.toNat]'hoj_sc
          have hw1_eq : vs.scratch_buf[oppOff.toNat + j.toNat]?.getD 0#32 = w1 :=
            getElem?_getD_eq vs.scratch_buf hoj_sc 0#32
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
            (fun x => (x.1, ()))
            (fun (mk', lm1') mj =>
              lm1'.length = vs.lit_mark.length ∧
              (∀ x < vs.lit_mark.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
                ∃ t < opp_n.toNat,
                  (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                  x = (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm1' ⋆
                array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                ArrSet h andRestArrs vs ⋆ R) mj) ?_ ?_
          · rintro J1 ⟨mk', lm1'⟩ mj ⟨hlm1', hmk1', hmj⟩
            rw [Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
            exact hRec1 (mk', j + 1#32, lm1') mj (by dsimp only; rw [hj1]; omega)
              ⟨hlm1', by omega, hmk1', hmj⟩
          · intro J1 hJ1
            have hstay1 : ∀ m', (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm1 ⋆
                array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                ArrSet h andRestArrs vs ⋆ R) m' → J1 (marked, ()) m' :=
              fun m' hm' => hJ1 (marked, lm1) m' ⟨hlm1, hmk1, hm'⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw1_c0 : vs.scratch_buf[(oppOff + j).toNat]'(
                      by rw [hoj_add]; exact hoj_sc) = w1 := by
                    simp only [hoj_add]; rfl
                  have hw1_bin : (w1 &&& 0x80000000#32) ≠ 0#32 := by rw [← hw1_c0]; assumption
                  have hot_lt : (w1 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
                    have h1 := ho_ok' j.toNat hj_lt; rw [hw1_eq] at h1; exact h1 hw1_bin
                  have hot_vals : (((vs.scratch_buf[(oppOff + j).toNat]'(by
                      rw [hoj_add]; exact hoj_sc)) &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                      vs.values.length := by
                    rw [hw1_c0, bv32_setWidth64_toNat]; omega
                  have hot_lm : (((vs.scratch_buf[(oppOff + j).toNat]'(by
                      rw [hoj_add]; exact hoj_sc)) &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                      lm1.length := by
                    rw [hw1_c0, bv32_setWidth64_toNat, hlm1]; omega
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                    (fun x => (x.1, ()))
                    (fun (mk', lm1') mj =>
                      lm1'.length = vs.lit_mark.length ∧
                      (∀ x < vs.lit_mark.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
                        ∃ t < opp_n.toNat,
                          (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠
                            0#32 ∧
                          x = (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&&
                            0x7FFFFFFF#32).toNat) ∧
                      (Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm1' ⋆
                        array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
                        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                        ArrSet h andRestArrs vs ⋆ R) mj) ?_ ?_
                  · rintro _ ⟨mk', lm1'⟩ mj hinv
                    rw [Blocks.get_here]; dsimp only
                    exact hJ1 (mk', lm1') mj hinv
                  · intro _ hJ1'
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_st pk_st hpk_st _ hm_st
                          have hpk_eq : pk_st = lm1.set (w1 &&& 0x7FFFFFFF#32).toNat 1#8 := by
                            rw [hpk_st, hw1_c0]
                          have hmk_st : ∀ x < vs.lit_mark.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                              ∃ t < opp_n.toNat,
                                (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&&
                                  0x80000000#32) ≠ 0#32 ∧
                                x = (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&&
                                  0x7FFFFFFF#32).toNat := by
                            rw [hpk_eq]
                            have hset := lm_set_at (lm := lm1)
                              (l := (w1 &&& 0x7FFFFFFF#32).toNat) (v := 1#8)
                              (P := fun x => ∃ t < opp_n.toNat,
                                (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&&
                                  0x80000000#32) ≠ 0#32 ∧
                                x = (vs.scratch_buf[oppOff.toNat + t]?.getD 0#32 &&&
                                  0x7FFFFFFF#32).toNat)
                              (fun y hy => hmk1 y (hlm1 ▸ hy))
                              ⟨j.toNat, hj_lt, hw1_eq ▸ hw1_bin,
                                congrArg BitVec.toNat (by rw [hw1_eq])⟩
                            intro x hx; simpa only [List.length_set, hlm1] using
                              hset x (by rw [List.length_set, hlm1]; exact hx)
                          exact hJ1' (marked + 1#32, pk_st) m_st
                            ⟨by rw [hpk_eq, List.length_set, hlm1], hmk_st, by framecalc⟩
                      · ftactic => exact hJ1' (marked, lm1) m1 ⟨hlm1, hmk1, hm1⟩
                      · ftactic => exact hJ1' (marked, lm1) m1 ⟨hlm1, hmk1, hm1⟩
              · ftactic => exact hstay1 m1 hm1
      · ftactic =>
          have hm1_r : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
              array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark lm1 ⋆
              array (t := i32) h.scratch_buf vs.scratch_buf ⋆
              (ArrSet h andRestArrs vs ⋆ R)) m1 := by framecalc
          exact and_clear_opp_wp Γ h hp vs.arena vs.scratch_buf vs.values lm1 h.cur_vars.toNat
            (ArrSet h andRestArrs vs ⋆ R) oppOff opp_n m1 Q X (Expr.ret (Arg.imm false, ()))
            (by omega) hscr_ge hoo_bd hon_le ho_ok' (fun x hx => hmk1 x (hlm1 ▸ hx)) hm1_r
            (fun lm' m' hlen' hclr' hm' => by
              sym => fsteps_nogrp; ftactic =>
              let vs' := vs.set .lit_mark lm'
              have hlen' : ArrLensOk h bveGateM8Arrs vs' :=
                arrLensOk_set hlen .lit_mark lm' ((hlen'.trans hlm1).trans hlm_len)
              have hrest' : ArrSet h andRestArrs vs' = ArrSet h andRestArrs vs :=
                ArrSet.congr_vals fun a ha => by
                  have hne : a ≠ .lit_mark := fun heq => by subst heq; simp [andRestArrs] at ha
                  exact ArrVals.get_set_ne vs hne lm'
              refine hQ false h vs' m' (gatesBveHdrRel_refl h) hlen'
                rfl rfl rfl rfl rfl hclr' (bveFlagsRel_refl _ _)
                (gateClausesMarkedGarb_refl _ _) rfl (fun _ _ _ => rfl) hhidx ?_
              rw [arrSet_bveGateM8_split, hrest']
              dsimp only [vs', ArrVals.set]; framecalc)
      · ftactic =>
          refine and_search_wp Γ hElim h hp vs lm1 R litOff lit_n lit m1 Q X _
            hb hcap16 hlay hlen (hlm1.trans hlm_len) hln_le hlo_cases hhidx hm1 ?_
          intro fi _ hf vsf mf hrel_f hlen_f hv_f hwv_f hws_f hqs_f hsc_f
            hfl_f hgarb_f hfr_f hhidx_f hfi_ok hmf
          obtain ⟨_hcv_f, hmv_f, _hac_f, hsc_cap_f, _hwl_f, har_f, hv_ptr_f, hlm_ptr_f,
            hscr_f⟩ := gatesBveHdrRel_fields hrel_f
          have hscr_f_len : vsf.scratch_buf.length = vs.scratch_buf.length := hfr_f.1
          have har_f_len : vsf.arena.length = vs.arena.length := by
            rw [← hgarb_f.1]
          have hmf_r : (Eq (hf.At hp) ⋆ array (t := i32) hf.arena vsf.arena ⋆
              array (t := i8) hf.values vs.values ⋆ array (t := i8) hf.lit_mark lm1 ⋆
              array (t := i32) hf.scratch_buf vsf.scratch_buf ⋆
              (ArrSet hf andRestArrs vsf ⋆ R)) mf := by
            framecalc
          clear hmf
          have ho_ok_f : ∀ j < opp_n.toNat,
              GateBinEntryOk h.cur_vars.toNat (vsf.scratch_buf[oppOff.toNat + j]?.getD 0#32) := by
            intro j hj
            rw [hfr_f.2 (oppOff.toNat + j) (by omega) (Or.inl (by omega))]
            exact ho_ok' j hj
          have hmk1_f : ∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
              ∃ u < opp_n.toNat,
                let w := vsf.scratch_buf[oppOff.toNat + u]?.getD 0#32
                (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat := by
            intro x hx hnz
            obtain ⟨t, ht, hbin, hxt⟩ := hmk1 x (hlm1 ▸ hx) hnz
            refine ⟨t, ht, ?_, ?_⟩ <;>
              rw [hfr_f.2 (oppOff.toNat + t) (by omega) (Or.inl (by omega))] <;> assumption
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [← hlm_ptr_f, ← hscr_f]
                exact and_clear_opp_wp Γ hf hp vsf.arena vsf.scratch_buf vs.values lm1
                  h.cur_vars.toNat (ArrSet hf andRestArrs vsf ⋆ R) oppOff opp_n mf Q X
                  (Expr.ret (Arg.imm false, ())) (by omega) (by omega) hoo_bd hon_le ho_ok_f
                  hmk1_f hmf_r (fun lm' m' hlen' hclr' hm' => by
                    sym => fsteps_nogrp; ftactic =>
                    let vs' := vsf.set .lit_mark lm'
                    have hlen' : ArrLensOk hf bveGateM8Arrs vs' :=
                      arrLensOk_set hlen_f .lit_mark lm'
                        ((hlen'.trans hlm1).trans (by rw [expectedArrLen, hmv_f, hlm_len]))
                    have hrest' : ArrSet hf andRestArrs vs' = ArrSet hf andRestArrs vsf :=
                      ArrSet.congr_vals fun a ha => by
                        have hne : a ≠ .lit_mark := fun heq => by
                          subst heq; simp [andRestArrs] at ha
                        exact ArrVals.get_set_ne vsf hne lm'
                    refine hQ false hf vs' m' hrel_f hlen'
                      hv_f hwv_f hws_f hqs_f hsc_f hclr' hfl_f
                      (by rw [hlo_iff]; exact hgarb_f)
                      hscr_f_len
                      (fun i hi hor => hfr_f.2 i hi (by
                        dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor
                        by_cases hlt : i < 4133
                        · exact Or.inl hlt
                        · exact Or.inr (by omega)))
                      hhidx_f ?_
                    rw [arrSet_bveGateM8_split, hrest']
                    dsimp only [vs', ArrVals.set]; framecalc)
            · ftactic =>
                have hfi_ne : fi ≠ 0xFFFFFFFF#32 := by
                  intro hbad; exact (by assumption : ¬fi = 0xFFFFFFFF#32) hbad
                obtain ⟨hfi_lt, hfi_nb, hcr_ok⟩ := hfi_ok hfi_ne
                have hlo_add := bv32_and_add_toNat litOff fi (by omega)
                have hlo_mul4 := bv32_and_idx_mul4 litOff fi (by omega)
                have hlo_sc : litOff.toNat + fi.toNat < vsf.scratch_buf.length := by omega
                have hlo_sc_c0 : (((litOff + fi).setWidth 64) * 4#64).toNat / 4 <
                    vsf.scratch_buf.length := by
                  rw [hlo_mul4]; exact hlo_sc
                let cr := vsf.scratch_buf[litOff.toNat + fi.toNat]'hlo_sc
                have hcr_eq : vsf.scratch_buf[litOff.toNat + fi.toNat]?.getD 0#32 = cr :=
                  getElem?_getD_eq vsf.scratch_buf hlo_sc 0#32
                have hcr_ok' : GateClauseOk vsf.arena h.cur_vars.toNat cr.toNat := by
                  rwa [hcr_eq] at hcr_ok
                have hcr_c0 : vsf.scratch_buf[(litOff + fi).toNat]'(by rw [hlo_add]; exact hlo_sc) =
                    cr := by
                  simp only [hlo_add]; rfl
                have hcr2_mul4 := bv32_and_w2_mul4 cr
                have hcr_ar2 : cr.toNat + 2 < vsf.arena.length := by have := hcr_ok'.1; omega
                have hcr2_c0 : (((vsf.scratch_buf[(litOff + fi).toNat]'(
                    by rw [hlo_add]; exact hlo_sc)).setWidth 64 + 2#64) * 4#64).toNat / 4 <
                    vsf.arena.length := by
                  rw [hcr_c0, hcr2_mul4]; exact hcr_ar2
                rw [← har_f, ← hv_ptr_f, ← hlm_ptr_f, ← hscr_f]
                sym => fsteps_nogrp; ftactic =>
                simp only [hcr_c0, hcr2_mul4]
                refine and_unmark_clause_wp Γ hf hp vsf.arena vsf.scratch_buf vs.values lm1
                  h.cur_vars.toNat (ArrSet hf andRestArrs vsf ⋆ R) oppOff opp_n cr lit
                  (vsf.arena[cr.toNat + 2]'hcr_ar2) mf Q X _
                  (by omega) (by omega) hcr_ok'
                  (by rw [getElem?_getD_eq vsf.arena hcr_ar2 0#32])
                  hmk1_f hmf_r ?_
                intro lm2 m2 hlen2 hmk2 hm2
                refine and_finish_opp_wp Γ hf hp vsf.arena vsf.scratch_buf vs.values lm2
                  h.cur_vars.toNat (ArrSet hf andRestArrs vsf ⋆ R) oppOff opp_n
                  litMask oppMask fi m2 Q X (by omega) (by omega) hoo_bd hon_le hlm_k hom_k
                  (Nat.lt_of_lt_of_le hfi_lt hln_le) ho_ok_f (hlen2 ▸ hmk2) hm2 ?_
                intro lm' scr' m' hlen' hclr' hfr' hm'
                let vs' := (vsf.set .lit_mark lm').set .scratch_buf scr'
                have hlen'_1 : ArrLensOk hf bveGateM8Arrs (vsf.set .lit_mark lm') :=
                  arrLensOk_set hlen_f .lit_mark lm'
                    ((hlen'.trans (hlen2.trans hlm1)).trans
                      (by rw [expectedArrLen, hmv_f, hlm_len]))
                have hlen'_2 : ArrLensOk hf bveGateM8Arrs vs' :=
                  arrLensOk_set hlen'_1 .scratch_buf scr'
                    ((hfr'.1.trans (hfr_f.1.trans hscr_len)).trans
                      (by rw [expectedArrLen, hsc_cap_f]))
                have hwin_elim := scrFrame_win_elim hfr_f hfr'
                have hhidx' : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                    h.cur_vars.toNat := by
                  change (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
                  rw [hfr'.2 (bveHeapIdx h) (by rw [hscr_f_len, hscr_len]; omega)
                    (Or.inr (by rw [hhidx_eq]; decide))]
                  exact hhidx_f
                have hrest' : ArrSet hf andRestArrs vs' = ArrSet hf andRestArrs vsf :=
                  ArrSet.congr_vals fun a ha => by
                    have hne1 : a ≠ .scratch_buf := fun heq => by
                      subst heq; simp [andRestArrs] at ha
                    have hne2 : a ≠ .lit_mark := fun heq => by
                      subst heq; simp [andRestArrs] at ha
                    rw [ArrVals.get_set_ne _ hne1 scr', ArrVals.get_set_ne _ hne2 lm']
                refine hQ true hf vs' m' hrel_f hlen'_2 hv_f hwv_f hws_f hqs_f hsc_f
                  hclr' hfl_f (hlo_iff ▸ hgarb_f) hwin_elim.1
                  (fun i hi hor => hwin_elim.2 i hi (by
                    dsimp only [gatesM8] at hor; rw [hhidx_eq] at hor; exact hor))
                  hhidx' ?_
                rw [arrSet_bveGateM8_split, hrest']
                dsimp only [vs', ArrVals.set]; framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Gates
