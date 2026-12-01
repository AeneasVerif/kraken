/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_and_gate`
(`Proofs.Gates.kissat_find_and_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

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
      base.toNat + idx.toNat / 32 := by
  have hbd := m8_mask_idx_lo base idx hb hi
  have hba : (base + (idx >>> (5 : Nat))).toNat = base.toNat + idx.toNat / 32 := hbd.1
  have hlt : base.toNat + idx.toNat / 32 < 2 ^ 32 := by
    have := hbd.2.2; omega
  bv_omega

private theorem bv32_and_w2_mul4 (w : BitVec 32) :
    (((w.setWidth 64) + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  bv_omega

private theorem bv32_and_w3k_mul4 (w k : BitVec 32) :
    (((w.setWidth 64) + 3#64 + k.setWidth 64) * 4#64).toNat / 4 = w.toNat + 3 + k.toNat := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hk : k.toNat < 2 ^ 32 := k.isLt
  bv_omega

private theorem bv32_and_imm_mul4 (k : BitVec 32) (hk : k.toNat < 16384) :
    ((k.setWidth 64) * 4#64).toNat / 4 = k.toNat := by
  bv_omega

private theorem nat_eq_xor1_of_xor1_eq {a b : Nat} (h : a ^^^ 1 = b) : a = b ^^^ 1 := by
  rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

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

private theorem gateEntry_clause_ok {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hent : GateEntryOk ar nv w) (hnb : (w &&& 0x80000000#32) = 0#32) :
    GateClauseOk ar nv w.toNat := by
  unfold GateEntryOk at hent; rwa [ite_eq_right (fun h => h hnb)] at hent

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
    (hn_ok : ∀ j < oppN.toNat, GateEntryOk ar nv (scr[oppOff.toNat + j]?.getD 0#32))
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
                exact gateEntry_bin_lt h1 hwc_bin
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

private def andUnmarkTailExpr (pAr pScr pLm : BitVec 64)
    (litMask oppMask foundI wf fsz lit matched uniqNeed : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun p_29 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_29.fst, Arg.var fsz, ())⟩ fun p_30 =>
      Expr.jnz (Arg.var p_30.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var wf, ())⟩ fun p_31 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_31.fst, Arg.imm 3, ())⟩ fun p_32 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_29.fst, ())⟩ fun p_33 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_32.fst, Arg.var p_33.fst, ())⟩ fun p_34 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_34.fst, Arg.imm 4, ())⟩ fun p_35 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_35.fst, ())⟩ fun p_36 =>
         Expr.load i32 (Arg.var p_36.fst) fun ld =>
         Expr.group (sig := [[]]) (fun _Js_1 =>
           Blocks.cons (fun _p =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_29.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var lit, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_37 =>
            Expr.store (Arg.var p_37.fst) (Arg.var p.fst) (Expr.jump Js.1 ()))
           (Expr.jump Js.1 ()))
        (Expr.group (sig := [[]]) (fun _Js =>
           Blocks.cons (fun _ =>
             Expr.group (sig := [[i32]]) (fun Js =>
               Blocks.cons (fun p =>
                 Expr.let_ ⟨OpCode.ult i32, (Arg.var p.fst, Arg.imm 64, ())⟩ fun p_31 =>
                 Expr.jnz (Arg.var p_31.fst)
                   (Expr.let_ ⟨OpCode.add i32, (Arg.var oppMask, Arg.var p.fst, ())⟩ fun p_32 =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_32.fst, ())⟩ fun p_33 =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_33.fst, Arg.imm 4, ())⟩ fun p_34 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_34.fst, ())⟩ fun p_35 =>
                    Expr.store (Arg.imm (t := i32) 0) (Arg.var p_35.fst)
                      (Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
                       Expr.jump Js.1 (Arg.var p.fst, ())))
                   (Expr.ret (Arg.imm false, ()))) Blocks.nil) fun Js =>
               Expr.jump Js.1 (Arg.imm 0, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.eq i32, (Arg.var matched, Arg.var uniqNeed, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.uge i32, (Arg.var uniqNeed, Arg.imm 2, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.lshr i32, (Arg.var foundI, Arg.imm 5, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i32, (Arg.var litMask, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.and i32, (Arg.var foundI, Arg.imm 31, ())⟩ fun p_31 =>
               Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_31.fst, ())⟩ fun p_32 =>
               Expr.store (Arg.var p_32.fst) (Arg.var p.fst)
                 (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4130, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                  Expr.store (Arg.imm (t := i32) 1) (Arg.var p.fst)
                    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4131, ())⟩ fun p =>
                     Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                     Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                     Expr.store (Arg.imm (t := i32) 0) (Arg.var p.fst)
                       (Expr.ret (Arg.imm true, ())))))
              (Expr.jump Js.1 ()))
           (Expr.jump Js.1 ())))
    Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.imm 0, ())

private theorem and_unmark_tail_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr scr4 : List (BitVec 32)) (vals lm4 : List (BitVec 8)) (nv : Nat)
    (R : Mem 64 → Prop) (litMask oppMask foundI wf fsz lit matched uniqNeed : BitVec 32)
    (m4 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hlm_len : 2 * nv ≤ lm4.length) (hscr16 : 16384 ≤ scr.length)
    (hfi_lt : foundI.toNat < 2001)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hwf_ok : GateClauseOk ar nv wf.toNat)
    (hfsz_eq : fsz.toNat = (ar[wf.toNat + 2]?.getD 0#32).toNat)
    (hfr4 : ScrFrame scr scr4 4002 4130)
    (hmk4 : ∀ x < lm4.length, lm4[x]?.getD 0#8 ≠ 0#8 →
      ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
        (x ^^^ 1) ≠ lit.toNat)
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm4 ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm4.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (andUnmarkTailExpr h.arena h.scratch_buf h.lit_mark
      litMask oppMask foundI wf fsz lit matched uniqNeed) m4 := by
  have hwf_bd : wf.toNat + 3 + fsz.toNat ≤ ar.length := by rw [hfsz_eq]; exact hwf_ok.1
  have hwf_lt : ∀ t < fsz.toNat, (ar[wf.toNat + 3 + t]?.getD 0#32).toNat < 2 * nv := by
    intro t ht; rw [hfsz_eq] at ht; exact hwf_ok.2 t ht
  unfold andUnmarkTailExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => fsz.toNat - st.1.toNat)
    (fun (ku, lm5) m5 =>
      lm5.length = lm4.length ∧ ku.toNat ≤ fsz.toNat ∧
      (∀ x < lm4.length, lm5[x]?.getD 0#8 ≠ 0#8 →
        ∃ t, ku.toNat ≤ t ∧ t < fsz.toNat ∧
          (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧ (x ^^^ 1) ≠ lit.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm5 ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m5) ?_ ?_
  · intro L5 hL5
    sym => fsteps_nogrp; ftactic =>
    exact hL5 (0#32, lm4) m4 ⟨rfl, Nat.zero_le _, fun x hx hnz => by
      obtain ⟨t, ht, hxt, hne⟩ := hmk4 x hx hnz; exact ⟨t, Nat.zero_le _, ht, hxt, hne⟩, hm4⟩
  · rintro L5 ⟨ku, lm5⟩ m5 ⟨hlm5, hku_le, hrem5, hm5⟩ hRec5
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hku_lt : ku.toNat < fsz.toNat := by assumption
        have hwk_mul4 := bv32_and_w3k_mul4 wf ku
        have hwk_ar : wf.toNat + 3 + ku.toNat < ar.length := by omega
        let lu := ar[wf.toNat + 3 + ku.toNat]'hwk_ar
        have hlu_get : ar[wf.toNat + 3 + ku.toNat]?.getD 0#32 = lu :=
          getElem?_getD_eq ar hwk_ar 0#32
        have hlu_lt : lu.toNat < 2 * nv := by
          have := hwf_lt ku.toNat hku_lt; rwa [hlu_get] at this
        have hlun_xor := bv32_xor1_lt lu hlu_lt
        have hlun_lm : ((lu ^^^ 1#32).setWidth 64).toNat < lm5.length := by
          rw [bv32_setWidth64_toNat, hlm5]; omega
        have hku1 : (ku + 1#32).toNat = ku.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have : fsz.toNat < 2 ^ 32 := fsz.isLt; omega)]
        sym => fsteps_nogrp; ftactic =>
        refine wp_join0 (fun m5' => ∃ lm5' : List (BitVec 8),
          lm5'.length = lm4.length ∧
          (∀ x < lm4.length, lm5'[x]?.getD 0#8 ≠ 0#8 →
            ∃ t, ku.toNat + 1 ≤ t ∧ t < fsz.toNat ∧
              (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧ (x ^^^ 1) ≠ lit.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lm5' ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m5')
          ?_ ?_
        · rintro J5 m5' ⟨lm5', hlm5', hrem5', hm5'⟩
          rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
          exact hRec5 (ku + 1#32, lm5') m5' (by dsimp only; rw [hku1]; omega)
            ⟨hlm5', by omega, by simpa only [hku1] using hrem5', hm5'⟩
        · intro J5 hJ5
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hwk_c0 : (wf.toNat + 3 + ku.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                  wf.toNat + 3 + ku.toNat := by
                have := wf.isLt; have := ku.isLt; bv_omega
              have hlu_hc : ar[(wf.toNat + 3 + ku.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                  by rw [hwk_c0]; exact hwk_ar) = lu := by
                simp only [hwk_c0]; rfl
              have hlu_st : ar[((wf.setWidth 64 + 3#64 + ku.setWidth 64) * 4#64).toNat / 4]'(
                  by rw [hwk_mul4]; exact hwk_ar) = lu := by
                simp only [hwk_mul4]; rfl
              have hne : lu ≠ lit := by rw [← hlu_hc]; assumption
              sym => fsteps_nogrp; ftactic =>
              rename_i m_st pk_st hpk_st _ hm_st
              have hpk_eq : pk_st = lm5.set (lu ^^^ 1#32).toNat 0#8 := by
                rw [hpk_st, hlu_st]
              have hlen_st : pk_st.length = lm4.length := by rw [hpk_eq, List.length_set, hlm5]
              have hm_st' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                  array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark pk_st ⋆
                  array (t := i32) h.scratch_buf scr4 ⋆ R) m_st := by
                framecalc
              refine ⟨pk_st, hlen_st, ?_, hm_st'⟩
              rw [hpk_eq, ← bv32_setWidth64_toNat (lu ^^^ 1#32)]
              have hclr := lm_clear_step hlun_lm (P := fun y =>
                ∃ t, ku.toNat + 1 ≤ t ∧ t < fsz.toNat ∧
                  (y ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧ (y ^^^ 1) ≠ lit.toNat)
                (fun y hy hnz => by
                  obtain ⟨t, ht1, ht2, hyt, hne_y⟩ := hrem5 y (hlm5 ▸ hy) hnz
                  rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
                  · left; rw [hlu_get] at hyt; rw [bv32_setWidth64_toNat, hlun_xor.1]
                    exact nat_eq_xor1_of_xor1_eq hyt
                  · right; exact ⟨t, by omega, ht2, hyt, hne_y⟩)
              intro y hy; exact hclr y (by rw [List.length_set, hlm5]; exact hy)
            · ftactic =>
              have hwk_c0 : (wf.toNat + 3 + ku.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                  wf.toNat + 3 + ku.toNat := by
                have := wf.isLt; have := ku.isLt; bv_omega
              have hlu_hc : ar[(wf.toNat + 3 + ku.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                  by rw [hwk_c0]; exact hwk_ar) = lu := by
                simp only [hwk_c0]; rfl
              have heq : lu = lit := by rw [← hlu_hc]; assumption
              refine ⟨lm5, hlm5, fun y hy hnz => ?_, hm5⟩
              obtain ⟨t, ht1, ht2, hyt, hne_y⟩ := hrem5 y hy hnz
              rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
              · rw [hlu_get, heq] at hyt; exact absurd hyt hne_y
              · exact ⟨t, by omega, ht2, hyt, hne_y⟩
      · ftactic =>
        have hclr5 : LitMarkClear lm5 := fun x hx =>
          Classical.byContradiction fun hnz => by
            obtain ⟨t, ht1, ht2, _⟩ := hrem5 x (hlm5 ▸ hx) hnz; omega
        refine wp_join0 (fun mf => mf = m5) ?_ ?_
        · rintro _ mf rfl
          rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
          refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
            (fun st => (st.1, ())) (fun st => 64 - st.1.toNat)
            (fun (kz, scr6) m6 =>
              kz.toNat ≤ 64 ∧ ScrFrame scr scr6 4002 4130 ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                array (t := i8) h.lit_mark lm5 ⋆ array (t := i32) h.scratch_buf scr6 ⋆ R) m6)
            ?_ ?_
          · intro L6 hL6
            sym => fsteps_nogrp; ftactic => exact hL6 (0#32, scr4) mf ⟨Nat.zero_le _, hfr4, hm5⟩
          · rintro L6 ⟨kz, scr6⟩ m6 ⟨hkz_le, hfr6, hm6⟩ hRec6
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hkz_lt : kz.toNat < 64 := by assumption
                have hm6_mul4 := bv32_and_idx_mul4 oppMask kz (by
                  rcases hom_k with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega))
                have hm6_add := bv32_and_add_toNat oppMask kz (by
                  rcases hom_k with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega))
                have hm6_lo : 4002 ≤ (oppMask + kz).toNat := by
                  rw [hm6_add]
                  rcases hom_k with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
                have hm6_hi : (oppMask + kz).toNat < 4130 := by
                  rw [hm6_add]
                  rcases hom_k with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
                have hlen6 : scr6.length = scr.length := hfr6.1
                have hm6_sc : (oppMask + kz).toNat < scr6.length := by omega
                have hkz1 : (kz + 1#32).toNat = kz.toNat + 1 := by bv_omega
                sym => fsteps_nogrp; ftactic =>
                rename_i m_st pk_st hpk_st _ hm_st
                have hfr_st : ScrFrame scr pk_st 4002 4130 := by
                  rw [hpk_st]; exact scrFrame_trans hfr6 (scrFrame_set hm6_lo hm6_hi)
                exact hRec6 (kz + 1#32, pk_st) m_st (by dsimp only; rw [hkz1]; omega)
                  ⟨by omega, hfr_st, by framecalc⟩
              · ftactic =>
                exact hQ false lm5 scr6 m6 hlm5 hclr5
                  (scrFrame_trans_sub (scrFrame_refl scr 4002 4132) hfr6
                    (by decide) (by decide)) hm6
        · intro Jfin hJfin
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hfm_mul4 := bv32_and_mask_mul4 litMask foundI hlm_k hfi_lt
              have hfm_bd := m8_mask_idx_lo litMask foundI hlm_k hfi_lt
              have hlen4 : scr4.length = scr.length := hfr4.1
              have hfm_sc : (litMask + (foundI >>> (5 : Nat))).toNat < scr4.length := by
                have := hfm_bd.2.2; omega
              have h4130_m := bv32_and_imm_mul4 4130#32 (by decide)
              have h4131_m := bv32_and_imm_mul4 4131#32 (by decide)
              have h4130_lt : 4130 < scr4.length := by omega
              have h4131_lt : 4131 < scr4.length := by omega
              sym => fsteps_nogrp; ftactic =>
              rename_i m_1 pk_1 hpk_1 _ _ m_2 pk_2 hpk_2 _ _ m_f pk_f hpk_f _ hm_f
              have hfr_f : ScrFrame scr pk_f 4002 4132 := by
                rw [hpk_f, hpk_2, hpk_1]
                exact scrFrame_trans (scrFrame_trans (scrFrame_trans
                  (scrFrame_trans_sub (scrFrame_refl scr 4002 4132) hfr4 (by decide) (by decide))
                  (scrFrame_set hfm_bd.2.1 (by have := hfm_bd.2.2; omega)))
                  (scrFrame_set (lo := 4002) (hi := 4132) (idx := 16520 / 4)
                    (by decide) (by decide)))
                  (scrFrame_set (lo := 4002) (hi := 4132) (idx := 16524 / 4)
                    (by decide) (by decide))
              exact hQ true lm5 pk_f m_f hlm5 hclr5 hfr_f (by framecalc)
            · ftactic => rfl
            · ftactic => rfl

private def andCandExpr (pAr pScr pLm pVals : BitVec 64)
    (oppOff oppN litMask oppMask foundI wf fsz lit : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun Js =>
    Blocks.cons (fun p_25 =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_25.snd.fst, Arg.var fsz, ())⟩ fun p_26 =>
      Expr.jnz (Arg.var p_26.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var wf, ())⟩ fun p_27 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_27.fst, Arg.imm 3, ())⟩ fun p_28 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_25.snd.fst, ())⟩ fun p_29 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_28.fst, Arg.var p_29.fst, ())⟩ fun p_30 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_30.fst, Arg.imm 4, ())⟩ fun p_31 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_31.fst, ())⟩ fun p_32 =>
         Expr.load i32 (Arg.var p_32.fst) fun ld =>
         Expr.group (sig := [[i32]]) (fun _Js_1 =>
           Blocks.cons (fun p =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p_25.snd.fst, Arg.imm 1, ())⟩ fun p_33 =>
             Expr.jump Js.1 (Arg.var p.fst, Arg.var p_33.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var lit, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p.fst, ())⟩ fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld_6 =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_6, ())⟩ fun p_33 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.eq i32, (Arg.var p_33.fst, Arg.var p.fst, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
               Expr.load i8 (Arg.var p.fst) fun ld_7 =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld_7, ())⟩ fun p_34 =>
               Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.eq i32, (Arg.var p_34.fst, Arg.var p.fst, ())⟩ fun p =>
               Expr.jnz (Arg.var p.fst)
                 (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 1, ())⟩ fun p_35 =>
                  Expr.store (Arg.var p_35.fst) (Arg.var p.fst)
                    (Expr.let_ ⟨OpCode.add i32, (Arg.var p_25.fst, Arg.imm 1, ())⟩ fun p =>
                     Expr.jump Js.1 (Arg.var p.fst, ())))
                 (Expr.jump Js.1 (Arg.var p_25.fst, ())))
              (Expr.jump Js.1 (Arg.var p_25.fst, ())))
           (Expr.jump Js.1 (Arg.var p_25.fst, ())))
        (Expr.group (sig := [[i32, i32]]) (fun Js =>
           Blocks.cons (fun p_27 =>
             Expr.let_ ⟨OpCode.ult i32, (Arg.var p_27.fst, Arg.var oppN, ())⟩ fun p_28 =>
             Expr.jnz (Arg.var p_28.fst)
               (Expr.let_ ⟨OpCode.add i32, (Arg.var oppOff, Arg.var p_27.fst, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                Expr.load i32 (Arg.var p.fst) fun ld =>
                Expr.group (sig := [[i32]]) (fun _Js_1 =>
                  Blocks.cons (fun p =>
                    Expr.let_ ⟨OpCode.add i32, (Arg.var p_27.fst, Arg.imm 1, ())⟩ fun p_29 =>
                    Expr.jump Js.1 (Arg.var p_29.fst, Arg.var p.fst, ())) Blocks.nil) fun Js =>
                Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p =>
                Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p =>
                   Expr.group (sig := [[i32]]) (fun _Js_1 =>
                     Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                   Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_29 =>
                   Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p_29.fst, ())⟩ fun p_30 =>
                   Expr.load i8 (Arg.var p_30.fst) fun ld =>
                   Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 1, ())⟩ fun p_31 =>
                   Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld, ())⟩ fun p_32 =>
                   Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p_31.fst, ())⟩ fun p_33 =>
                   Expr.let_ ⟨OpCode.eq i32, (Arg.var p_32.fst, Arg.var p_33.fst, ())⟩ fun p_34 =>
                   Expr.jnz (Arg.var p_34.fst)
                     (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p.fst, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_35 =>
                      Expr.store (Arg.var p_35.fst) (Arg.var p.fst)
                        (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_27.fst, Arg.imm 5, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.add i32, (Arg.var oppMask, Arg.var p.fst, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_36 =>
                         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_36.fst, Arg.imm 4, ())⟩ fun p_37 =>
                         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_37.fst, ())⟩
                           fun p_38 =>
                         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                         Expr.load i32 (Arg.var p.fst) fun ld =>
                         Expr.let_ ⟨OpCode.and i32, (Arg.var p_27.fst, Arg.imm 31, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p.fst, ())⟩ fun p =>
                         Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.var p.fst, ())⟩ fun p =>
                         Expr.store (Arg.var p.fst) (Arg.var p_38.fst)
                           (Expr.let_ ⟨OpCode.add i32, (Arg.var p_27.snd.fst, Arg.imm 1, ())⟩
                              fun p => Expr.jump Js.1 (Arg.var p.fst, ()))))
                     (Expr.jump Js.1 (Arg.var p_27.snd.fst, ())))
                  (Expr.jump Js.1 (Arg.var p_27.snd.fst, ())))
               (andUnmarkTailExpr pAr pScr pLm litMask oppMask foundI wf fsz lit
                  p_27.snd.fst p_25.fst)) Blocks.nil) fun Js =>
           Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private theorem and_cand_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm2 : List (BitVec 8)) (nv : Nat) (R : Mem 64 → Prop)
    (oppOff oppN litMask oppMask foundI wf fsz lit : BitVec 32)
    (m2 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm2.length) (hscr16 : 16384 ≤ scr.length)
    (hoo : oppOff.toNat + oppN.toNat ≤ 4002) (hon : oppN.toNat ≤ 2001)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hfi_lt : foundI.toNat < 2001) (hwf_ok : GateClauseOk ar nv wf.toNat)
    (hfsz_eq : fsz.toNat = (ar[wf.toNat + 2]?.getD 0#32).toNat)
    (ho_ok : ∀ j < oppN.toNat, GateEntryOk ar nv (scr[oppOff.toNat + j]?.getD 0#32))
    (hclr2 : LitMarkClear lm2)
    (hm2 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm2 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m2)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm2.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (andCandExpr h.arena h.scratch_buf h.lit_mark h.values
      oppOff oppN litMask oppMask foundI wf fsz lit) m2 := by
  have hwf_bd : wf.toNat + 3 + fsz.toNat ≤ ar.length := by rw [hfsz_eq]; exact hwf_ok.1
  have hwf_lt : ∀ t < fsz.toNat, (ar[wf.toNat + 3 + t]?.getD 0#32).toNat < 2 * nv := by
    intro t ht; rw [hfsz_eq] at ht; exact hwf_ok.2 t ht
  unfold andCandExpr
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 8))
    (fun st => (st.1, st.2.1, ())) (fun st => fsz.toNat - st.2.1.toNat)
    (fun (uniq_need, k, lm3) m3 =>
      lm3.length = lm2.length ∧ k.toNat ≤ fsz.toNat ∧
      (∀ x < lm2.length, lm3[x]?.getD 0#8 ≠ 0#8 →
        ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
          (x ^^^ 1) ≠ lit.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm3 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m3) ?_ ?_
  · intro L3 hL3
    sym => fsteps_nogrp; ftactic =>
    exact hL3 (0#32, 0#32, lm2) m2
      ⟨rfl, Nat.zero_le _, fun x hx hnz => absurd (hclr2 x hx) hnz, hm2⟩
  · rintro L3 ⟨uniq_need, k, lm3⟩ m3 ⟨hlm3, hk_le, hmk3, hm3⟩ hRec3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hk_lt : k.toNat < fsz.toNat := by assumption
        have hwk_mul4 := bv32_and_w3k_mul4 wf k
        have hwk_ar : wf.toNat + 3 + k.toNat < ar.length := by omega
        let lf := ar[wf.toNat + 3 + k.toNat]'hwk_ar
        have hlf_get : ar[wf.toNat + 3 + k.toNat]?.getD 0#32 = lf :=
          getElem?_getD_eq ar hwk_ar 0#32
        have hlf_lt : lf.toNat < 2 * nv := by
          have := hwf_lt k.toNat hk_lt; rwa [hlf_get] at this
        have hlf_vals : lf.toNat < vals.length := by omega
        have hlfn_xor := bv32_xor1_lt lf hlf_lt
        have hlfn_lm : (lf ^^^ 1#32).toNat < lm3.length := by rw [hlm3]; omega
        have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have : fsz.toNat < 2 ^ 32 := fsz.isLt; omega)]
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8)) (fun x => (x.1, ()))
          (fun (un', lm3') mj =>
            lm3'.length = lm2.length ∧
            (∀ x < lm2.length, lm3'[x]?.getD 0#8 ≠ 0#8 →
              ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                (x ^^^ 1) ≠ lit.toNat) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
              array (t := i8) h.lit_mark lm3' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) mj)
          ?_ ?_
        · rintro J3 ⟨un', lm3'⟩ mj ⟨hlm3', hmk3', hmj⟩
          rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic =>
          exact hRec3 (un', k + 1#32, lm3') mj (by dsimp only; rw [hk1]; omega)
            ⟨hlm3', by omega, hmk3', hmj⟩
        · intro J3 hJ3
          have hstay : ∀ m', (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
              array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm3 ⋆
              array (t := i32) h.scratch_buf scr ⋆ R) m' → J3 (uniq_need, ()) m' :=
            fun m' hm' => hJ3 (uniq_need, lm3) m' ⟨hlm3, hmk3, hm'⟩
          have hwk_c0 : (wf.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              wf.toNat + 3 + k.toNat := by
            have := wf.isLt; have := k.isLt; bv_omega
          have hlf_hc : ar[(wf.toNat + 3 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
              by rw [hwk_c0]; exact hwk_ar) = lf := by
            simp only [hwk_c0]; rfl
          have hlf_st : ar[((wf.setWidth 64 + 3#64 + k.setWidth 64) * 4#64).toNat / 4]'(
              by rw [hwk_mul4]; exact hwk_ar) = lf := by
            simp only [hwk_mul4]; rfl
          have hlf_vals_c0 : ((ar[(wf.toNat + 3 + k.toNat) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hwk_c0]; exact hwk_ar)).setWidth 64).toNat <
              vals.length := by
            rw [hlf_hc, bv32_setWidth64_toNat]; exact hlf_vals
          have hlf_vals_st : ((ar[((wf.setWidth 64 + 3#64 + k.setWidth 64) *
              4#64).toNat / 4]'(by rw [hwk_mul4]; exact hwk_ar)).setWidth 64).toNat <
              vals.length := by
            rw [hlf_st, bv32_setWidth64_toNat]; exact hlf_vals
          have hlfn_lm_c0 : (((ar[(wf.toNat + 3 + k.toNat) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hwk_c0]; exact hwk_ar)) ^^^
              1#32).setWidth 64).toNat < lm3.length := by
            rw [hlf_hc, bv32_setWidth64_toNat]; exact hlfn_lm
          have hlfn_lm_st : (((ar[((wf.setWidth 64 + 3#64 + k.setWidth 64) *
              4#64).toNat / 4]'(by rw [hwk_mul4]; exact hwk_ar)) ^^^
              1#32).setWidth 64).toNat < lm3.length := by
            rw [hlf_st, bv32_setWidth64_toNat]; exact hlfn_lm
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hlf_ne : lf ≠ lit := by rw [← hlf_hc]; assumption
              rename_i m_st pk_st hpk_st _ hm_st
              have hpk_eq : pk_st = lm3.set (lf ^^^ 1#32).toNat 1#8 := by
                rw [hpk_st, hlf_st]
              have hmk_st : ∀ x < lm2.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                  ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                    (x ^^^ 1) ≠ lit.toNat := by
                rw [hpk_eq]
                have hset := lm_set_at (lm := lm3) (l := (lf ^^^ 1#32).toNat) (v := 1#8)
                  (P := fun x => ∃ t < fsz.toNat,
                    (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                    (x ^^^ 1) ≠ lit.toNat)
                  (fun y hy => hmk3 y (hlm3 ▸ hy))
                  ⟨k.toNat, hk_lt,
                   by rw [hlfn_xor.1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hlf_get],
                   by rw [hlfn_xor.1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                      intro heq; apply hlf_ne; exact BitVec.eq_of_toNat_eq heq⟩
                intro x hx; simpa only [List.length_set, hlm3] using
                  hset x (by rw [List.length_set, hlm3]; exact hx)
              exact hJ3 (uniq_need + 1#32, pk_st) m_st
                ⟨by rw [hpk_eq, List.length_set, hlm3], hmk_st, by framecalc⟩
            · ftactic => exact hstay m3 hm3
            · ftactic => exact hstay m3 hm3
            · ftactic => exact hstay m3 hm3
      · ftactic =>
        refine wp_while_state (ts := [i32, i32])
          (α := BitVec 32 × BitVec 32 × List (BitVec 8) × List (BitVec 32))
          (fun st => (st.1, st.2.1, ())) (fun st => oppN.toNat - st.1.toNat)
          (fun (j4, matched, lm4, scr4) m4 =>
            lm4.length = lm2.length ∧ j4.toNat ≤ oppN.toNat ∧
            (∀ x < lm2.length, lm4[x]?.getD 0#8 ≠ 0#8 →
              ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                (x ^^^ 1) ≠ lit.toNat) ∧
            ScrFrame scr scr4 4002 4130 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
              array (t := i8) h.lit_mark lm4 ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
          ?_ ?_
        · intro L4 hL4
          sym => fsteps_nogrp; ftactic =>
          exact hL4 (0#32, 0#32, lm3, scr) m3
            ⟨hlm3, Nat.zero_le _, hmk3, scrFrame_refl scr 4002 4130, hm3⟩
        · rintro L4 ⟨j4, matched, lm4, scr4⟩ m4 ⟨hlm4, hj4_le, hmk4, hfr4, hm4⟩ hRec4
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hj4_lt : j4.toNat < oppN.toNat := by assumption
              have hoj4_mul4 := bv32_and_idx_mul4 oppOff j4 (by omega)
              have hoj4_add := bv32_and_add_toNat oppOff j4 (by omega)
              have hlen4 : scr4.length = scr.length := hfr4.1
              have hoj4_sc : oppOff.toNat + j4.toNat < scr4.length := by omega
              let w4 := scr4[oppOff.toNat + j4.toNat]'hoj4_sc
              have hw4_eq : scr[oppOff.toNat + j4.toNat]?.getD 0#32 = w4 := by
                rw [← hfr4.2 (oppOff.toNat + j4.toNat) (by omega) (Or.inl (by omega)),
                  getElem?_getD_eq scr4 hoj4_sc 0#32]
              have hj4_1 : (j4 + 1#32).toNat = j4.toNat + 1 := by bv_omega
              sym => fsteps_nogrp; ftactic =>
              refine wp_join_state (ts := [i32])
                (α := BitVec 32 × List (BitVec 8) × List (BitVec 32)) (fun x => (x.1, ()))
                (fun (ma', lm4', scr4') mj =>
                  lm4'.length = lm2.length ∧
                  (∀ x < lm2.length, lm4'[x]?.getD 0#8 ≠ 0#8 →
                    ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                      (x ^^^ 1) ≠ lit.toNat) ∧
                  ScrFrame scr scr4' 4002 4130 ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                    array (t := i8) h.lit_mark lm4' ⋆ array (t := i32) h.scratch_buf scr4' ⋆ R) mj)
                ?_ ?_
              · rintro J4 ⟨ma', lm4', scr4'⟩ mj ⟨hlm4', hmk4', hfr4', hmj⟩
                rw [Blocks.get_here]; dsimp only
                sym => fsteps_nogrp; ftactic =>
                exact hRec4 (j4 + 1#32, ma', lm4', scr4') mj (by dsimp only; rw [hj4_1]; omega)
                  ⟨hlm4', by omega, hmk4', hfr4', hmj⟩
              · intro J4 hJ4
                have hstay4 : ∀ m', (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm4 ⋆
                    array (t := i32) h.scratch_buf scr4 ⋆ R) m' → J4 (matched, ()) m' :=
                  fun m' hm' => hJ4 (matched, lm4, scr4) m' ⟨hlm4, hmk4, hfr4, hm'⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hw4_c0 : scr4[(oppOff + j4).toNat]'(by rw [hoj4_add]; exact hoj4_sc) =
                        w4 := by
                      simp only [hoj4_add]; rfl
                    have hw4_bin : (w4 &&& 0x80000000#32) ≠ 0#32 := by rw [← hw4_c0]; assumption
                    have hot_lt : (w4 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                      have h1 := ho_ok j4.toNat hj4_lt; rw [hw4_eq] at h1
                      exact gateEntry_bin_lt h1 hw4_bin
                    have hot_lm : (w4 &&& 0x7FFFFFFF#32).toNat < lm4.length := by rw [hlm4]; omega
                    have hot_z64 : ((w4 &&& 0x7FFFFFFF#32).setWidth 64).toNat =
                        (w4 &&& 0x7FFFFFFF#32).toNat := bv32_setWidth64_toNat _
                    have hot_lm' : ((w4 &&& 0x7FFFFFFF#32).setWidth 64).toNat < lm4.length := by
                      rw [hot_z64]; exact hot_lm
                    have hm4_bd := m8_mask_idx_lo oppMask j4 hom_k (by omega)
                    have hm4_mul4 := bv32_and_mask_mul4 oppMask j4 hom_k (by omega)
                    have hm4_sc : (oppMask + (j4 >>> (5 : Nat))).toNat < scr4.length := by
                      have := hm4_bd.2.2; omega
                    sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state (ts := [i32])
                      (α := BitVec 32 × List (BitVec 8) × List (BitVec 32)) (fun x => (x.1, ()))
                      (fun (ma', lm4', scr4') mj =>
                        lm4'.length = lm2.length ∧
                        (∀ x < lm2.length, lm4'[x]?.getD 0#8 ≠ 0#8 →
                          ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                            (x ^^^ 1) ≠ lit.toNat) ∧
                        ScrFrame scr scr4' 4002 4130 ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm4' ⋆
                          array (t := i32) h.scratch_buf scr4' ⋆ R) mj)
                      ?_ ?_
                    · rintro _ ⟨ma', lm4', scr4'⟩ mj hinv
                      rw [Blocks.get_here]; dsimp only
                      exact hJ4 (ma', lm4', scr4') mj hinv
                    · intro _ hJ4'
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          sym => fsteps_nogrp; ftactic =>
                          rename_i m_lm lm_st hlm_st _ _ m_st scr_st hscr_st _ hm_st
                          have hmk_st : ∀ x < lm2.length, lm_st[x]?.getD 0#8 ≠ 0#8 →
                              ∃ t < fsz.toNat, (x ^^^ 1) = (ar[wf.toNat + 3 + t]?.getD 0#32).toNat ∧
                                (x ^^^ 1) ≠ lit.toNat := by
                            intro x hx
                            rw [hlm_st]
                            exact lm_set0_preserve (fun y hy => hmk4 y (hlm4 ▸ hy)) x
                              (by rw [List.length_set, hlm4]; exact hx)
                          have hfr_st : ScrFrame scr scr_st 4002 4130 := by
                            rw [hscr_st]
                            exact scrFrame_trans hfr4 (scrFrame_set hm4_bd.2.1 hm4_bd.2.2)
                          exact hJ4' (matched + 1#32, lm_st, scr_st) m_st
                            ⟨by rw [hlm_st, List.length_set, hlm4], hmk_st, hfr_st, by framecalc⟩
                        · ftactic => exact hJ4' (matched, lm4, scr4) m4 ⟨hlm4, hmk4, hfr4, hm4⟩
                  · ftactic => exact hstay4 m4 hm4
            · ftactic =>
              exact and_unmark_tail_wp Γ h hp ar scr scr4 vals lm4 nv R litMask oppMask foundI
                wf fsz lit matched uniq_need m4 Q X (hlm4 ▸ hlm) hscr16 hfi_lt hlm_k hom_k
                hwf_ok hfsz_eq hfr4 (hlm4 ▸ hmk4) hm4 (fun ok lm' scr' m' hlen' hclr' hfr' hm' =>
                  hQ ok lm' scr' m' (hlen'.trans hlm4) hclr' hfr' hm')

private def andCheckClauseExpr (pAr pLm pVals : BitVec 64)
    (w lit sz : BitVec 32)
    (after : Tup Val [.bool, i32, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[.bool, i32, i32]]) (fun _Js => Blocks.cons after Blocks.nil) fun B3 =>
  Expr.group (sig := [[i32, i32]]) (fun L3 =>
    Blocks.cons (fun p =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p.snd.fst, Arg.var sz, ())⟩ fun p_12 =>
      Expr.jnz (Arg.var p_12.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var w, ())⟩ fun p_13 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_13.fst, Arg.imm 3, ())⟩ fun p_14 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.snd.fst, ())⟩ fun p_15 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_14.fst, Arg.var p_15.fst, ())⟩ fun p_16 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_16.fst, Arg.imm 4, ())⟩ fun p_17 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_17.fst, ())⟩ fun p_18 =>
         Expr.load i32 (Arg.var p_18.fst) fun ld =>
         Expr.group (sig := [[.bool, i32]]) (fun _Js_4 =>
           Blocks.cons (fun p_8 =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p_9 =>
             Expr.jump L3.1 (Arg.var p_8.snd.fst, Arg.var p_9.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var lit, ())⟩ fun p_8 =>
         Expr.jnz (Arg.var p_8.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_9 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p_9.fst, ())⟩ fun p_10 =>
            Expr.load i8 (Arg.var p_10.fst) fun ld_1 =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_11 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_1, ())⟩ fun p_12 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_11.fst, ())⟩ fun p_13 =>
            Expr.let_ ⟨OpCode.sgt i32, (Arg.var p_12.fst, Arg.var p_13.fst, ())⟩ fun p_14 =>
            Expr.jnz (Arg.var p_14.fst)
              (Expr.jump B3.1 (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))
              (Expr.group (sig := [[.bool, i32]]) (fun _Js_4 =>
                 Blocks.cons (fun p =>
                   Expr.jump Js.1 (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                 fun Js =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_15 =>
               Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_1, ())⟩ fun p_16 =>
               Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_15.fst, ())⟩ fun p_17 =>
               Expr.let_ ⟨OpCode.eq i32, (Arg.var p_16.fst, Arg.var p_17.fst, ())⟩ fun p_18 =>
               Expr.jnz (Arg.var p_18.fst)
                 (Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p_19 =>
                  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_19.fst, ())⟩ fun p_20 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var p_20.fst, ())⟩ fun p_21 =>
                  Expr.load i8 (Arg.var p_21.fst) fun ld_2 =>
                  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_22 =>
                  Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld_2, ())⟩ fun p_23 =>
                  Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p_22.fst, ())⟩ fun p_24 =>
                  Expr.let_ ⟨OpCode.eq i32, (Arg.var p_23.fst, Arg.var p_24.fst, ())⟩ fun p_25 =>
                  Expr.jnz (Arg.var p_25.fst)
                    (Expr.jump B3.1 (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))
                    (Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_26 =>
                     Expr.jump Js.1 (Arg.imm true, Arg.var p_26.fst, ())))
                 (Expr.jump Js.1 (Arg.imm true, Arg.var p.fst, ()))))
           (Expr.jump Js.1 (Arg.imm true, Arg.var p.fst, ())))
        (Expr.jump B3.1 (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, ())))
    Blocks.nil) fun L3 => Expr.jump L3.1 (Arg.imm 0, Arg.imm 0, ())

private theorem and_check_clause_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm1 : List (BitVec 8)) (nv : Nat) (R : Mem 64 → Prop)
    (w lit sz : BitVec 32) (m1 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (after : Tup Val [.bool, i32, i32] → Expr Val Cont [.bool])
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm1.length)
    (hw_ok : GateClauseOk ar nv w.toNat) (hsz : sz.toNat = (ar[w.toNat + 2]?.getD 0#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (hAfter : ∀ (ok : Bool) (nd ko : BitVec 32), wp Γ Q X (after (ok, nd, ko, ())) m1) :
    wp Γ Q X (andCheckClauseExpr h.arena h.lit_mark h.values w lit sz after) m1 := by
  have hw_bd : w.toNat + 3 + sz.toNat ≤ ar.length := by rw [hsz]; exact hw_ok.1
  have hw_lt : ∀ t < sz.toNat, (ar[w.toNat + 3 + t]?.getD 0#32).toNat < 2 * nv := by
    intro t ht; rw [hsz] at ht; exact hw_ok.2 t ht
  unfold andCheckClauseExpr
  refine wp_while_break_state (rs := [.bool]) (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
    (β := Bool × BitVec 32 × BitVec 32) (α := BitVec 32 × BitVec 32)
    (fun (ok, nd, ko) => (ok, nd, ko, ())) (fun _ m2 => m2 = m1)
    (fun (nd, k) => (nd, k, ())) (fun (_, k) => sz.toNat - k.toNat)
    (fun (_, k) m2 => m2 = m1 ∧ k.toNat ≤ sz.toNat)
    ?_ ?_ ?_
  · rintro B3 ⟨ok, nd, ko⟩ m2 hm2_eq; cases hm2_eq
    rw [Blocks.get_here]; exact hAfter ok nd ko
  · intro B3 L3 ⟨nd, k⟩ m2 hB3 hRec3 ⟨hm2_eq, hk_le⟩; cases hm2_eq
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hwk_mul4 := bv32_and_w3k_mul4 w k
          have hwk_ar : w.toNat + 3 + k.toNat < ar.length := by omega
          let lf := ar[w.toNat + 3 + k.toNat]'hwk_ar
          have hlf_get : ar[w.toNat + 3 + k.toNat]?.getD 0#32 = lf :=
            getElem?_getD_eq ar hwk_ar 0#32
          have hlf_lt : lf.toNat < 2 * nv := by have := hw_lt k.toNat hk_lt; rwa [hlf_get] at this
          have hlf_vals : lf.toNat < vals.length := by omega
          have hlfn_xor := bv32_xor1_lt lf hlf_lt
          have hlfn_lm : (lf ^^^ 1#32).toNat < lm1.length := by omega
          have hlf_c0 : ar[((BitVec.setWidth 64 w + 3#64 +
              BitVec.setWidth 64 k) * 4#64).toNat / 4]'(by rw [hwk_mul4]; exact hwk_ar) = lf := by
            simp only [hwk_mul4]; rfl
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have : sz.toNat < 2 ^ 32 := sz.isLt; omega)]
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state_pure (ts := [.bool, i32]) (α := Bool × BitVec 32)
            (fun (ok', nd') => (ok', nd', ())) (fun _ => True) ?_ ?_
          · rintro _ ⟨ok', nd'⟩ _
            rw [Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
            exact hRec3 (nd', k + 1#32) m1 (by dsimp only; rw [hk1]; omega) ⟨rfl, by omega⟩
          · intro J3 hJ3
            have hlf_vals_c0 : ((ar[((BitVec.setWidth 64 w + 3#64 +
                BitVec.setWidth 64 k) * 4#64).toNat / 4]'(
                by rw [hwk_mul4]; exact hwk_ar)).setWidth 64).toNat < vals.length := by
              rw [hlf_c0, bv32_setWidth64_toNat]; exact hlf_vals
            have hlf_lm_c0 : (((ar[((BitVec.setWidth 64 w + 3#64 +
                BitVec.setWidth 64 k) * 4#64).toNat / 4]'(
                by rw [hwk_mul4]; exact hwk_ar)) ^^^ 1#32).setWidth 64).toNat < lm1.length := by
              rw [hlf_c0, bv32_setWidth64_toNat]; exact hlfn_lm
            sym =>
              fsteps_nogrp
              · ftactic => exact hB3 (false, nd, k) m1 rfl
              · ftactic =>
                  refine wp_join_state_pure (ts := [.bool, i32]) (α := Bool × BitVec 32)
                    (fun (ok', nd') => (ok', nd', ())) (fun _ => True) ?_ ?_
                  · rintro _ ⟨ok', nd'⟩ _; rw [Blocks.get_here]; exact hJ3 (ok', nd') trivial
                  · intro _ hJ3b
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hB3 (false, nd, k) m1 rfl
                      · ftactic => exact hJ3b (true, nd + 1#32) trivial
                      · ftactic => exact hJ3b (true, nd) trivial
              · ftactic => exact hJ3 (true, nd) trivial
      · ftactic => exact hB3 (true, nd, k) m1 rfl
  · intro B3 L3 hB3 hL3
    sym => fsteps_nogrp; ftactic => exact hL3 (0#32, 0#32) m1 ⟨rfl, Nat.zero_le _⟩

private def andSearchExpr (pAr pScr pLm pVals : BitVec 64)
    (litOff litN lit : BitVec 32)
    (after : Tup Val [i32, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons after Blocks.nil) fun B2 =>
  Expr.group (sig := [[i32]]) (fun L2 =>
    Blocks.cons (fun p =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p.fst, Arg.var litN, ())⟩ fun p_6 =>
      Expr.jnz (Arg.var p_6.fst)
        (Expr.let_ ⟨OpCode.add i32, (Arg.var litOff, Arg.var p.fst, ())⟩ fun p_7 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_7.fst, ())⟩ fun p_8 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_8.fst, Arg.imm 4, ())⟩ fun p_9 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_9.fst, ())⟩ fun p_10 =>
         Expr.load i32 (Arg.var p_10.fst) fun ld =>
         Expr.group (sig := [[i32]]) (fun _Js_2 =>
           Blocks.cons (fun _p_6 =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
             Expr.jump L2.1 (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p_6 =>
         Expr.let_ ⟨OpCode.eq i32, (Arg.var p_6.fst, Arg.imm 0, ())⟩ fun p_7 =>
         Expr.jnz (Arg.var p_7.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_8 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p_8.fst, Arg.imm 2, ())⟩ fun p_9 =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_9.fst, Arg.imm 4, ())⟩ fun p_10 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var p_10.fst, ())⟩ fun p_11 =>
            Expr.load i32 (Arg.var p_11.fst) fun ld_1 =>
            andCheckClauseExpr pAr pLm pVals ld lit ld_1 (fun p_12 =>
              Expr.jnz (Arg.var p_12.fst)
                (Expr.let_ ⟨OpCode.uge i32, (Arg.var p_12.snd.fst, Arg.imm 2, ())⟩ fun p_13 =>
                 Expr.jnz (Arg.var p_13.fst)
                   (Expr.jump B2.1 (Arg.var p.fst, Arg.var p.fst, ()))
                   (Expr.jump Js.1 (Arg.imm 4294967295, ())))
                (Expr.jump Js.1 (Arg.imm 4294967295, ()))))
           (Expr.jump Js.1 (Arg.imm 4294967295, ())))
        (Expr.jump B2.1 (Arg.imm 4294967295, Arg.var p.fst, ())))
    Blocks.nil) fun L2 => Expr.jump L2.1 (Arg.imm 0, ())

private theorem and_search_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar scr : List (BitVec 32)) (vals lm1 : List (BitVec 8)) (nv : Nat) (R : Mem 64 → Prop)
    (litOff litN lit : BitVec 32) (m1 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (after : Tup Val [i32, i32] → Expr Val Cont [.bool])
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm1.length) (hscr16 : 16384 ≤ scr.length)
    (hln : litN.toNat ≤ 2001) (hlo_cases : litOff = 0#32 ∨ litOff = 2001#32)
    (hl_ok : ∀ i < litN.toNat, GateEntryOk ar nv (scr[litOff.toNat + i]?.getD 0#32))
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    (hAfter : ∀ (fi io : BitVec 32),
      (fi ≠ 0xFFFFFFFF#32 → fi.toNat < litN.toNat ∧
        (scr[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32) →
      wp Γ Q X (after (fi, io, ())) m1) :
    wp Γ Q X
      (andSearchExpr h.arena h.scratch_buf h.lit_mark h.values litOff litN lit after) m1 := by
  have hlo_bd : litOff.toNat + litN.toNat ≤ 4002 := by
    rcases hlo_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
  unfold andSearchExpr
  refine wp_while_break_state (rs := [.bool]) (brkTs := [i32, i32]) (lpTs := [i32])
    (β := BitVec 32 × BitVec 32) (α := BitVec 32)
    (fun (fi, io) => (fi, io, ()))
    (fun (fi, _) m2 => m2 = m1 ∧ (fi ≠ 0xFFFFFFFF#32 →
      fi.toNat < litN.toNat ∧
      (scr[litOff.toNat + fi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32))
    (fun i => (i, ())) (fun i => litN.toNat - i.toNat)
    (fun i m2 => m2 = m1 ∧ i.toNat ≤ litN.toNat)
    ?_ ?_ ?_
  · rintro B2 ⟨fi, io⟩ m2 ⟨hm2_eq, hfi_ok⟩; cases hm2_eq
    rw [Blocks.get_here]; exact hAfter fi io hfi_ok
  · intro B2 L2 i m2 hB2 hRec2 ⟨hm2_eq, hi_le⟩; cases hm2_eq
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < litN.toNat := by assumption
          have hi_add := bv32_and_add_toNat litOff i (by omega)
          have hi_mul4 := bv32_and_idx_mul4 litOff i (by omega)
          have hi_sc : litOff.toNat + i.toNat < scr.length := by omega
          let w := scr[litOff.toNat + i.toNat]'hi_sc
          have hw_eq : scr[litOff.toNat + i.toNat]?.getD 0#32 = w :=
            getElem?_getD_eq scr hi_sc 0#32
          have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
            (fun _ => True) ?_ ?_
          · rintro _ _ _
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => rw [show (i + 1 : BitVec 32).toNat = i.toNat + 1 from hi1]; omega
              · ftactic =>
                  exact ⟨rfl, by rw [show (i + 1 : BitVec 32).toNat = i.toNat + 1 from hi1]; omega⟩
          · intro J2 hJ2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw_c0 : scr[(litOff + i).toNat]'(by rw [hi_add]; exact hi_sc) = w := by
                    simp only [hi_add]; rfl
                  have hw_nb : (w &&& 0x80000000#32) = 0#32 := by rw [← hw_c0]; assumption
                  have hw_ok : GateClauseOk ar nv w.toNat :=
                    gateEntry_clause_ok (hw_eq ▸ hl_ok i.toNat hi_lt) hw_nb
                  have hw2_mul4 := bv32_and_w2_mul4 w
                  have hw_ar2 : w.toNat + 2 < ar.length := by have := hw_ok.1; omega
                  have hw2_c0 : (((scr[(litOff + i).toNat]'(
                      by rw [hi_add]; exact hi_sc)).setWidth 64 + 2#64) * 4#64).toNat / 4 <
                      ar.length := by
                    rw [hw_c0, hw2_mul4]; exact hw_ar2
                  sym => fsteps_nogrp; ftactic =>
                  refine and_check_clause_wp Γ h hp ar scr vals lm1 nv R
                    (scr[(litOff + i).toNat]'(by rw [hi_add]; exact hi_sc)) lit _ m1 Q X _
                    hvals hlm (by rw [hw_c0]; exact hw_ok)
                    (by simp only [hw_c0, hw2_mul4, getElem?_getD_eq ar hw_ar2 0#32]) hm1 ?_
                  intro ok nd ko
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hB2 (i, i) m1 ⟨rfl, fun _ => ⟨hi_lt, hw_eq ▸ hw_nb⟩⟩
                    · ftactic => exact trivial
                    · ftactic => exact trivial
              · ftactic => exact trivial
      · ftactic => exact hB2 (0xFFFFFFFF#32, i) m1 ⟨rfl, fun hbad => absurd rfl hbad⟩
  · intro B2 L2 hB2 hL2
    sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩

/-- Canonical FrameCalc WP proof for `kissat_find_and_gate`. -/
public theorem kissat_find_and_gate_wp (Γ : Env) :
    ∀ a m Q X, findAndGateSpec a m Q X →
      Func.wp Γ kissat_find_and_gate_body a m Q X := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, ar, scr, vals, lm, nv, R, hvals, hlm, hlm_clr, hscr16, hln, hon, hl_ok, ho_ok, hm0, hQ⟩
  let litOff_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 0#32 else 2001#32
  let oppOff_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 2001#32 else 0#32
  let litMask_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 4002#32 else 4066#32
  let oppMask_spec : BitVec 32 := if (lit &&& 1#32) = 0#32 then 4066#32 else 4002#32
  have hln_le : lit_n.toNat ≤ 2001 := hln
  have hon_le : opp_n.toNat ≤ 2001 := hon
  have hscr_ge : 16384 ≤ scr.length := hscr16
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
  have hl_ok' : ∀ i < lit_n.toNat, GateEntryOk ar nv (scr[litOff.toNat + i]?.getD 0#32) := by
    intro i hi; rw [hlo]; by_cases hp1 : (lit &&& 1#32) = 0#32
    · have := hl_ok i hi; simp [litOff_spec, hp1] at this ⊢; exact this
    · have := hl_ok i hi; simp [litOff_spec, hp1, gatesM8] at this ⊢; exact this
  have ho_ok' : ∀ j < opp_n.toNat, GateEntryOk ar nv (scr[oppOff.toNat + j]?.getD 0#32) := by
    intro j hj; rw [hoo]; by_cases hp1 : (lit &&& 1#32) = 0#32
    · have := ho_ok j hj; simp [oppOff_spec, hp1, gatesM8] at this ⊢; exact this
    · have := ho_ok j hj; simp [oppOff_spec, hp1] at this ⊢; exact this
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 8))
    (fun st => (st.1, st.2.1, ())) (fun st => opp_n.toNat - st.2.1.toNat)
    (fun (marked, j, lm1) m1 =>
      lm1.length = lm.length ∧ j.toNat ≤ opp_n.toNat ∧
      (∀ x < lm.length, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ t < opp_n.toNat, (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m1)
    ?_ ?_
  · intro L1 hL1
    sym => fsteps_nogrp; ftactic =>
    exact hL1 (0#32, 0#32, lm) m0 ⟨rfl, Nat.zero_le _,
      fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩
  · rintro L1 ⟨marked, j, lm1⟩ m1 ⟨hlm1, hj_le, hmk1, hm1⟩ hRec1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < opp_n.toNat := by assumption
          have hoj_mul4 := bv32_and_idx_mul4 oppOff j (by omega)
          have hoj_add := bv32_and_add_toNat oppOff j (by omega)
          have hoj_sc : oppOff.toNat + j.toNat < scr.length := by omega
          let w1 := scr[oppOff.toNat + j.toNat]'hoj_sc
          have hw1_eq : scr[oppOff.toNat + j.toNat]?.getD 0#32 = w1 :=
            getElem?_getD_eq scr hoj_sc 0#32
          have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
            (fun x => (x.1, ()))
            (fun (mk', lm1') mj =>
              lm1'.length = lm.length ∧
              (∀ x < lm.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
                ∃ t < opp_n.toNat, (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                  x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                array (t := i8) h.lit_mark lm1' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) mj)
            ?_ ?_
          · rintro J1 ⟨mk', lm1'⟩ mj ⟨hlm1', hmk1', hmj⟩
            rw [Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
            exact hRec1 (mk', j + 1#32, lm1') mj (by dsimp only; rw [hj1]; omega)
              ⟨hlm1', by omega, hmk1', hmj⟩
          · intro J1 hJ1
            have hstay1 : ∀ m', (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm1 ⋆
                array (t := i32) h.scratch_buf scr ⋆ R) m' → J1 (marked, ()) m' :=
              fun m' hm' => hJ1 (marked, lm1) m' ⟨hlm1, hmk1, hm'⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw1_c0 : scr[(oppOff + j).toNat]'(by rw [hoj_add]; exact hoj_sc) = w1 := by
                    simp only [hoj_add]; rfl
                  have hw1_bin : (w1 &&& 0x80000000#32) ≠ 0#32 := by rw [← hw1_c0]; assumption
                  have hot_lt : (w1 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                    have h1 := ho_ok' j.toNat hj_lt; rw [hw1_eq] at h1
                    exact gateEntry_bin_lt h1 hw1_bin
                  have hot_vals : (((scr[(oppOff + j).toNat]'(by
                      rw [hoj_add]; exact hoj_sc)) &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                      vals.length := by
                    rw [hw1_c0, bv32_setWidth64_toNat]; omega
                  have hot_lm : (((scr[(oppOff + j).toNat]'(by
                      rw [hoj_add]; exact hoj_sc)) &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                      lm1.length := by
                    rw [hw1_c0, bv32_setWidth64_toNat, hlm1]; omega
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                    (fun x => (x.1, ()))
                    (fun (mk', lm1') mj =>
                      lm1'.length = lm.length ∧
                      (∀ x < lm.length, lm1'[x]?.getD 0#8 ≠ 0#8 →
                        ∃ t < opp_n.toNat,
                          (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                          x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                        array (t := i8) h.lit_mark lm1' ⋆
                        array (t := i32) h.scratch_buf scr ⋆ R) mj)
                    ?_ ?_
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
                          have hmk_st : ∀ x < lm.length, pk_st[x]?.getD 0#8 ≠ 0#8 →
                              ∃ t < opp_n.toNat,
                                (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat := by
                            rw [hpk_eq]
                            have hset := lm_set_at (lm := lm1)
                              (l := (w1 &&& 0x7FFFFFFF#32).toNat) (v := 1#8)
                              (P := fun x => ∃ t < opp_n.toNat,
                                (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                x = (scr[oppOff.toNat + t]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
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
          exact and_clear_opp_wp Γ h hp ar scr vals lm1 nv R oppOff opp_n m1 Q X
            (Expr.ret (Arg.imm false, ())) (hlm1 ▸ hlm) hscr_ge hoo_bd hon_le ho_ok'
            (fun x hx => hmk1 x (hlm1 ▸ hx)) hm1
            (fun lm' m' hlen' hclr' hm' => by
              sym => fsteps_nogrp; ftactic =>
              exact hQ false lm' scr m' (hlen'.trans hlm1) hclr' (scrFrame_refl scr _ _) hm')
      · ftactic =>
          refine and_search_wp Γ h hp ar scr vals lm1 nv R litOff lit_n lit m1 Q X _
            hvals (hlm1 ▸ hlm) hscr_ge hln_le hlo_cases hl_ok' hm1 ?_
          intro fi _ hfi_ok
          refine and_clear_opp_wp Γ h hp ar scr vals lm1 nv R oppOff opp_n m1 Q X _
            (hlm1 ▸ hlm) hscr_ge hoo_bd hon_le ho_ok' (fun x hx => hmk1 x (hlm1 ▸ hx)) hm1 ?_
          intro lm2 m2 hlen2 hclr2 hm2
          sym =>
            fsteps_nogrp
            · ftactic =>
                sym => fsteps_nogrp; ftactic =>
                exact hQ false lm2 scr m2 (hlen2.trans hlm1) hclr2 (scrFrame_refl scr _ _) hm2
            · ftactic =>
                have hfi_ne : fi ≠ 0xFFFFFFFF#32 := by
                  intro hbad; exact (by assumption : ¬fi = 0xFFFFFFFF#32) hbad
                obtain ⟨hfi_lt, hfi_nb⟩ := hfi_ok hfi_ne
                have hlo_add := bv32_and_add_toNat litOff fi (by omega)
                have hlo_mul4 := bv32_and_idx_mul4 litOff fi (by omega)
                have hlo_sc : litOff.toNat + fi.toNat < scr.length := by omega
                let wf := scr[litOff.toNat + fi.toNat]'hlo_sc
                have hwf_eq : scr[litOff.toNat + fi.toNat]?.getD 0#32 = wf :=
                  getElem?_getD_eq scr hlo_sc 0#32
                have hwf_ok : GateClauseOk ar nv wf.toNat :=
                  gateEntry_clause_ok (hwf_eq ▸ hl_ok' fi.toNat hfi_lt) (hwf_eq ▸ hfi_nb)
                have hw2_mul4 := bv32_and_w2_mul4 wf
                have hwf_ar2 : wf.toNat + 2 < ar.length := by have := hwf_ok.1; omega
                have hwf_c0 : scr[(litOff + fi).toNat]'(by rw [hlo_add]; exact hlo_sc) = wf := by
                  simp only [hlo_add]; rfl
                have hw2_c0 : (((scr[(litOff + fi).toNat]'(
                    by rw [hlo_add]; exact hlo_sc)).setWidth 64 + 2#64) * 4#64).toNat / 4 <
                    ar.length := by
                  rw [hwf_c0, hw2_mul4]; exact hwf_ar2
                sym => fsteps_nogrp; ftactic =>
                refine and_cand_wp Γ h hp ar scr vals lm2 nv R oppOff opp_n litMask oppMask
                  fi (scr[(litOff + fi).toNat]'(by rw [hlo_add]; exact hlo_sc))
                  (ar[(((scr[(litOff + fi).toNat]'(
                    by rw [hlo_add]; exact hlo_sc)).setWidth 64 + 2#64) * 4#64).toNat / 4]'hw2_c0)
                  lit m2 Q X hvals (by rw [hlen2, hlm1]; exact hlm) hscr16 hoo_bd hon_le
                  hlm_k hom_k (Nat.lt_of_lt_of_le hfi_lt hln_le)
                  (by rw [hwf_c0]; exact hwf_ok)
                  (by simp only [hwf_c0, hw2_mul4, getElem?_getD_eq ar hwf_ar2 0#32])
                  ho_ok' hclr2 hm2
                  (fun ok lm' scr' m' hlen' hclr' hfr' hm' =>
                    hQ ok lm' scr' m' (hlen'.trans (hlen2.trans hlm1)) hclr' hfr' hm')

end LeanQbe.T.Examples.Kissat.Proofs.Gates
