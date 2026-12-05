/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_equivalence_gate_dir`
(`Proofs.Gates.kissat_find_equivalence_gate_dir`)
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

private theorem bv32_off_idx_mul4 (off idx : BitVec 32)
    (hsum : off.toNat + idx.toNat ≤ 4002) :
    (((off + idx).setWidth 64) * 4#64).toNat / 4 = off.toNat + idx.toNat := by
  bv_omega

private theorem bv32_off_add_toNat (off idx : BitVec 32)
    (hsum : off.toNat + idx.toNat ≤ 4002) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  bv_omega

private theorem bv32_mask_dir_mul4 (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by grind

private theorem bv64_dir_imm_mul4 (k : Nat) (hk : k < 16384) :
    (BitVec.ofNat 64 k * 4#64).toNat / 4 = k := by
  bv_omega

private theorem equiv_dir_hit_scrFrame (scr : List (BitVec 32)) (m0b m1b im mj_b : BitVec 32)
    (him : 4002 ≤ (m0b + im >>> 5).toNat ∧ (m0b + im >>> 5).toNat < 4130)
    (hmj : 4002 ≤ (m1b + mj_b >>> 5).toNat ∧ (m1b + mj_b >>> 5).toNat < 4130) :
    let s1 := scr.set (m0b + im >>> 5).toNat (1#32 <<< ((im &&& 31#32).toNat % 32))
    let s2 := s1.set (m1b + mj_b >>> 5).toNat (1#32 <<< ((mj_b &&& 31#32).toNat % 32))
    let s3 := s2.set (16520 / 4) 1#32
    let s4 := s3.set (16524 / 4) 0#32
    ScrFrame scr s4 4002 4132 := by
  have h1 := scrFrame_set (scr := scr) (lo := 4002) (hi := 4132)
    (v := 1#32 <<< ((im &&& 31#32).toNat % 32)) him.1 (by omega)
  have h2 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := scr.set (m0b + im >>> 5).toNat (1#32 <<< ((im &&& 31#32).toNat % 32)))
    (v := 1#32 <<< ((mj_b &&& 31#32).toNat % 32)) hmj.1 (by omega)
  have h3 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := (scr.set (m0b + im >>> 5).toNat
      (1#32 <<< ((im &&& 31#32).toNat % 32))).set
        (m1b + mj_b >>> 5).toNat (1#32 <<< ((mj_b &&& 31#32).toNat % 32)))
    (idx := 16520 / 4) (v := 1#32) (by omega) (by omega)
  have h4 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := ((scr.set (m0b + im >>> 5).toNat
      (1#32 <<< ((im &&& 31#32).toNat % 32))).set
        (m1b + mj_b >>> 5).toNat
        (1#32 <<< ((mj_b &&& 31#32).toNat % 32))).set (16520 / 4) 1#32)
    (idx := 16524 / 4) (v := 0#32) (by omega) (by omega)
  exact scrFrame_trans (scrFrame_trans h1 h2) (scrFrame_trans h3 h4)

private theorem equiv_dir_clear_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (vals lm lm1 : List (BitVec 8)) (scr : List (BitVec 32)) (nv : Nat)
    (R : Mem 64 → Prop) (off0 n0 m0b m1b ml_b mj_b : BitVec 32)
    (n1 : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hhlm : 2 * nv ≤ lm.length) (hscr : 16384 ≤ scr.length)
    (hoff0 : off0 = 0#32 ∨ off0 = 2001#32) (hn0 : n0.toNat ≤ 2001) (hn1 : n1.toNat ≤ 2001)
    (hm0b : m0b = 4002#32 ∨ m0b = 4066#32) (hm1b : m1b = 4002#32 ∨ m1b = 4066#32)
    (hp_ok : ∀ i < n0.toNat, GateBinEntryOk nv (scr[off0.toNat + i]?.getD 0#32))
    (hlm1 : lm1.length = lm.length)
    (hmark1 : ∀ x < lm.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < n0.toNat, let wu := scr[off0.toNat + u]?.getD 0#32
        (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm1 ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hmb_ok : ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < n1.toNat)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js =>
        Blocks.cons (fun p =>
          Expr.let_ ⟨OpCode.ult i32, (Arg.var p.fst, Arg.var n0, ())⟩ fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ ⟨OpCode.add i32, (Arg.var off0, Arg.var p.fst, ())⟩ fun p_2 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_2.fst, ())⟩ fun p_3 =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_3.fst, Arg.imm 4, ())⟩ fun p_4 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_4.fst, ())⟩ fun p_5 =>
            Expr.load i32 (Arg.var p_5.fst) fun ld =>
            Expr.group (sig := [[]]) (fun _Js_1 =>
              Blocks.cons (fun _p =>
                Expr.let_ ⟨OpCode.add i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_6 =>
                Expr.jump Js.1 (Arg.var p_6.fst, ())) Blocks.nil) fun Js =>
            Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p_6 =>
            Expr.let_ ⟨OpCode.ne i32, (Arg.var p_6.fst, Arg.imm 0, ())⟩ fun p_7 =>
            Expr.jnz (Arg.var p_7.fst)
              (Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_8 =>
              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_8.fst, ())⟩ fun p_9 =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var h.lit_mark, Arg.var p_9.fst, ())⟩ fun p_10 =>
              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_11 =>
              Expr.store (Arg.var p_11.fst) (Arg.var p_10.fst) (Expr.jump Js.1 ()))
              (Expr.jump Js.1 ()))
            (Expr.let_ ⟨OpCode.eq i32, (Arg.var ml_b, Arg.imm 4294967295, ())⟩ fun p_2 =>
            Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.group (sig := [[i32]]) (fun Js_1 =>
                Blocks.cons (fun p_3 =>
                  Expr.let_ ⟨OpCode.ult i32, (Arg.var p_3.fst, Arg.var n0, ())⟩ fun p_4 =>
                  Expr.jnz (Arg.var p_4.fst)
                    (Expr.let_ ⟨OpCode.add i32, (Arg.var off0, Arg.var p_3.fst, ())⟩ fun p_5 =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_5.fst, ())⟩ fun p_6 =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_6.fst, Arg.imm 4, ())⟩ fun p_7 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_7.fst, ())⟩
                      fun p_8 =>
                    Expr.load i32 (Arg.var p_8.fst) fun ld =>
                    Expr.group (sig := [[]]) (fun _Js_2 =>
                      Blocks.cons (fun _p =>
                        Expr.let_ ⟨OpCode.add i32, (Arg.var p_3.fst, Arg.imm 1, ())⟩ fun p_9 =>
                        Expr.jump Js_1.1 (Arg.var p_9.fst, ())) Blocks.nil) fun Js_1 =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p_9 =>
                    Expr.let_ ⟨OpCode.ne i32, (Arg.var p_9.fst, Arg.imm 0, ())⟩ fun p_10 =>
                    Expr.jnz (Arg.var p_10.fst)
                      (Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_11 =>
                      Expr.let_ ⟨OpCode.eq i32, (Arg.var p_11.fst, Arg.var ml_b, ())⟩ fun p_12 =>
                      Expr.jnz (Arg.var p_12.fst)
                        (Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_3.fst, Arg.imm 5, ())⟩ fun p_13 =>
                        Expr.let_ ⟨OpCode.add i32, (Arg.var m0b, Arg.var p_13.fst, ())⟩ fun p_14 =>
                        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_14.fst, ())⟩ fun p_15 =>
                        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_15.fst, Arg.imm 4, ())⟩ fun p_16 =>
                        Expr.let_ ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_16.fst, ())⟩
                          fun p_17 =>
                        Expr.let_ ⟨OpCode.and i32, (Arg.var p_3.fst, Arg.imm 31, ())⟩ fun p_18 =>
                        Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_18.fst, ())⟩ fun p_19 =>
                        Expr.store (Arg.var p_19.fst) (Arg.var p_17.fst)
                          (Expr.let_ ⟨OpCode.lshr i32, (Arg.var mj_b, Arg.imm 5, ())⟩ fun p_20 =>
                          Expr.let_ ⟨OpCode.add i32, (Arg.var m1b, Arg.var p_20.fst, ())⟩
                            fun p_21 =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_21.fst, ())⟩ fun p_22 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_22.fst, Arg.imm 4, ())⟩ fun p_23 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_23.fst, ())⟩
                            fun p_24 =>
                          Expr.let_ ⟨OpCode.and i32, (Arg.var mj_b, Arg.imm 31, ())⟩ fun p_25 =>
                          Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_25.fst, ())⟩ fun p_26 =>
                          Expr.store (Arg.var p_26.fst) (Arg.var p_24.fst)
                            (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 4130, ())⟩ fun p_27 =>
                            Expr.let_
                              ⟨OpCode.mul i64, (Arg.var p_27.fst, Arg.imm 4, ())⟩ fun p_28 =>
                            Expr.let_
                              ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_28.fst, ())⟩
                              fun p_29 =>
                            Expr.store (Arg.imm (t := i32) 1) (Arg.var p_29.fst)
                              (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 4131, ())⟩ fun p_30 =>
                              Expr.let_ ⟨OpCode.mul i64, (Arg.var p_30.fst, Arg.imm 4, ())⟩
                                fun p_31 =>
                              Expr.let_
                                ⟨OpCode.add i64, (Arg.var h.scratch_buf, Arg.var p_31.fst, ())⟩
                                fun p_32 =>
                              Expr.store (Arg.imm (t := i32) 0) (Arg.var p_32.fst)
                                (Expr.ret (Arg.imm true, ()))))))
                        (Expr.jump Js_1.1 ()))
                      (Expr.jump Js_1.1 ()))
                    (Expr.ret (Arg.imm false, ())))
                Blocks.nil) fun Js_1 =>
                Expr.jump Js_1.1 (Arg.imm 0, ()))))
        Blocks.nil) fun Js =>
        Expr.jump Js.1 (Arg.imm 0, ())) m0 := by
  have hoo : off0.toNat + n0.toNat ≤ 4002 := by rcases hoff0 with rfl | rfl <;> grind
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => n0.toNat - st.1.toNat)
    (fun (ic, lm3) m3 =>
      lm3.length = lm.length ∧ ic.toNat ≤ n0.toNat ∧
      (∀ x < lm.length, lm3[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, ic.toNat ≤ u ∧ u < n0.toNat ∧
          let wu := scr[off0.toNat + u]?.getD 0#32
          (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm3 ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m3)
    ?_ ?_
  · intro L3 hL3
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hL3 (0#32, lm1) m0 ⟨hlm1, Nat.zero_le _, ?_, hm1⟩
        intro x hx hnz; obtain ⟨u, hu, hwu⟩ := hmark1 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hwu⟩
  · rintro L3 ⟨ic, lm3⟩ m3 ⟨hlm3, hic_le, hrem3, hm3⟩ hRec3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hic_lt : ic.toNat < n0.toNat := by assumption
          have hidx := bv32_off_idx_mul4 off0 ic (by omega)
          have hoff_eq := bv32_off_add_toNat off0 ic (by omega)
          have hic_mod : (off0.toNat + ic.toNat) % 2 ^ 32 = off0.toNat + ic.toNat :=
            Nat.mod_eq_of_lt (by omega)
          have hic_sc : off0.toNat + ic.toNat < scr.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun m3' => ∃ lm3' : List (BitVec 8),
                lm3'.length = lm.length ∧
                (∀ x < lm.length, lm3'[x]?.getD 0#8 ≠ 0#8 →
                  ∃ u, ic.toNat + 1 ≤ u ∧ u < n0.toNat ∧
                    let wu := scr[off0.toNat + u]?.getD 0#32
                    (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                  array (t := i8) h.lit_mark lm3' ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m3')
                ?_ ?_
              · rintro J3 m3' ⟨lm3', hlm3', hrem3', hm3'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hic1 : (ic + 1#32).toNat = ic.toNat + 1 := by bv_omega
                    refine hRec3 (ic + 1#32, lm3') m3' (by dsimp only; rw [hic1]; omega)
                      ⟨hlm3', by omega, ?_, hm3'⟩
                    simpa only [hic1] using hrem3'
              · intro J3 hJ3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let wc := scr[off0.toNat + ic.toNat]
                      have hwc_get : scr[off0.toNat + ic.toNat]?.getD 0#32 = wc :=
                        getElem?_getD_eq scr hic_sc 0#32
                      have hwc_mod : scr[(off0.toNat + ic.toNat) % 2 ^ 32]'(by
                          rw [hic_mod]; exact hic_sc) = wc :=
                        getElem_congr hic_mod _ hic_sc
                      have hwc_bv : scr[(off0 + ic).toNat]'(by
                          rw [hoff_eq]; exact hic_sc) = wc :=
                        getElem_congr hoff_eq _ hic_sc
                      have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by
                        rw [← hwc_mod]; assumption
                      have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                        have h1 := hp_ok ic.toNat hic_lt; rw [hwc_get] at h1; exact h1 hwc_bin
                      have hot_lm : ((wc &&& 0x7FFFFFFF#32).setWidth 64).toNat < lm3.length := by
                        rw [hlm3, bv32_setWidth64_toNat]; omega
                      have hot_lm_bv :
                          ((scr[(off0 + ic).toNat] &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                            lm3.length := by
                        rw [hwc_bv]; exact hot_lm
                      have hhot : (wc &&& 0x7FFFFFFF#32).toNat < lm3.length := by
                        rw [← bv32_setWidth64_toNat]; exact hot_lm
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨lm3.set (wc &&& 0x7FFFFFFF#32).toNat 0#8,
                            by simp [hlm3], ?_, by framecalc⟩
                          have hclr := lm_clear_step hhot
                            (P := fun x => ∃ u, ic.toNat + 1 ≤ u ∧ u < n0.toNat ∧
                              let wu := scr[off0.toNat + u]?.getD 0#32
                              (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat)
                            (fun x hx hnz => by
                              obtain ⟨u, hu1, hu2, hwu, hxe⟩ := hrem3 x (hlm3 ▸ hx) hnz
                              rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                              · left; rw [hxe, hwc_get]
                              · right; exact ⟨u, by omega, hu2, hwu, hxe⟩)
                          intro x hx hnz; exact hclr x (by simp [hlm3, hx]) hnz
                  · ftactic =>
                      refine ⟨lm3, hlm3, ?_, hm3⟩
                      intro y hy hnz
                      obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3 y hy hnz
                      rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                      · have hwc_c0 : (scr[(off0.toNat + ic.toNat) % 2 ^ 32]'(by
                            rw [hic_mod]; exact hic_sc) &&& 0x80000000#32) = 0#32 := by assumption
                        have hwc_c0' : (scr[off0.toNat + ic.toNat]'hic_sc &&& 0x80000000#32) =
                            0#32 := by
                          simpa only [getElem_congr hic_mod _ hic_sc] using hwc_c0
                        rw [getElem?_getD_eq scr hic_sc 0#32] at hwu; exact absurd hwc_c0' hwu
                      · exact ⟨u, by omega, hu2, hwu, hyeq⟩
      · ftactic =>
          exact hQ false lm3 scr m3 hlm3
            (fun x hx => Classical.byContradiction fun hnz => by
              obtain ⟨u, hu1, hu2, _⟩ := hrem3 x (hlm3 ▸ hx) hnz; omega)
            (scrFrame_refl scr _ _) hm3
      · ftactic =>
          have hic_eq : ic.toNat = n0.toNat := by omega
          have hclr3 : LitMarkClear lm3 := fun x hx => Classical.byContradiction fun hnz => by
            obtain ⟨u, hu1, hu2, _⟩ := hrem3 x (hlm3 ▸ hx) hnz; omega
          have hml_ne : ml_b ≠ 0xFFFFFFFF#32 := by assumption
          have hmj_lt : mj_b.toNat < n1.toNat := hmb_ok.resolve_left hml_ne
          refine wp_while_state (ts := [i32]) (α := BitVec 32)
            (fun im => (im, ())) (fun im => n0.toNat - im.toNat)
            (fun im m4 => m4 = m3 ∧ im.toNat ≤ n0.toNat) ?_ ?_
          · intro L4 hL4; sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩
          · rintro L4 im m4 ⟨hm4_eq, him_le⟩ hRec4
            rw [hm4_eq] at *; rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have him_lt : im.toNat < n0.toNat := by assumption
                  have hidx := bv32_off_idx_mul4 off0 im (by omega)
                  have him_sc : off0.toNat + im.toNat < scr.length := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join0 (fun m4' => m4' = m3) ?_ ?_
                      · rintro J4 m4' hm4'
                        rw [hm4'] at *; rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨rfl, by bv_omega⟩
                      · intro J4 hJ4
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i m4_f pk0 pk_h0 hpk0 hm0_f
                              have hm_im := bv32_mask_dir_mul4 m0b im hm0b (by omega)
                              have hbd_im := m8_mask_idx_lo m0b im hm0b (by omega)
                              have hm_mj := bv32_mask_dir_mul4 m1b mj_b hm1b (by omega)
                              have hbd_mj := m8_mask_idx_lo m1b mj_b hm1b (by omega)
                              have h4130 := bv64_dir_imm_mul4 4130 (by omega)
                              have h4131 := bv64_dir_imm_mul4 4131 (by omega)
                              have h4130_lt : 4130 < scr.length := by omega
                              have h4131_lt : 4131 < scr.length := by omega
                              have hret : ∀ p3 p2 p1 p0 : List (BitVec 32),
                                  p3 = scr.set (m0b + im >>> 5).toNat
                                    (1#32 <<< ((im &&& 31#32).toNat % 32)) →
                                  p2 = p3.set (m1b + mj_b >>> 5).toNat
                                    (1#32 <<< ((mj_b &&& 31#32).toNat % 32)) →
                                  p1 = p2.set (16520 / 4) 1#32 →
                                  p0 = p1.set (16524 / 4) 0#32 →
                                  ∀ m4' : Mem 64,
                                    (Eq (h.toBytes.At hp) ⋆ (array (t := i8) h.values vals ⋆
                                      (array (t := i8) h.lit_mark lm3 ⋆
                                        (array (t := i32) h.scratch_buf p0 ⋆ R)))) m4' →
                                    Q (true, ()) m4' := by
                                rintro p3 p2 p1 p0 rfl rfl rfl rfl m4' hm4'
                                exact hQ true lm3 _ m4' hlm3 hclr3
                                  (equiv_dir_hit_scrFrame scr m0b m1b im mj_b
                                    ⟨hbd_im.2.1, hbd_im.2.2⟩ ⟨hbd_mj.2.1, hbd_mj.2.2⟩)
                                  (by framecalc)
                              exact hret _ _ _ pk0 (by assumption) (by assumption)
                                (by assumption) pk_h0 m4_f hm0_f
                          · ftactic => rfl
                          · ftactic => rfl
              · ftactic =>
                  exact hQ false lm3 scr m3 hlm3 hclr3 (scrFrame_refl scr _ _) hm3

/-- Canonical FrameCalc WP proof for `kissat_find_equivalence_gate_dir`. -/
public theorem kissat_find_equivalence_gate_dir_wp (Γ : Env) :
    ∀ a m Q X, findEquivalenceGateDirSpec a m Q X →
      Func.wp Γ kissat_find_equivalence_gate_dir_body a m Q X := by
  rintro ⟨hp, np, nn, swap, ⟨⟩⟩ m0 Q X
    ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  have hscr_ge : 16384 ≤ scr.length := hscr
  dsimp only [gatesM8] at hp_ok hn_ok
  unfold Func.wp kissat_find_equivalence_gate_dir_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join_group (ts := [i32])
        (fun (off0, _) m' => m' = m0 ∧ off0 = if swap then 2001#32 else 0#32) ?_ ?_
      rotate_left 1
      · intro _ _; sym =>
          fsteps_nogrp <;> ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
      rintro _ ⟨off0, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic => (
          refine wp_join_group (ts := [i32])
            (fun (n0, _) m' => m' = m0 ∧ n0 = if swap then nn else np) ?_ ?_
          rotate_left 1
          · intro _ _; sym =>
          fsteps_nogrp <;> ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
          rintro _ ⟨n0, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => (
              refine wp_join_group (ts := [i32])
                (fun (m0b, _) m' => m' = m0 ∧ m0b = if swap then 4066#32 else 4002#32) ?_ ?_
              rotate_left 1
              · intro _ _; sym =>
                  fsteps_nogrp <;> ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
              rintro _ ⟨m0b, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic => (
                  refine wp_join_group (ts := [i32])
                    (fun (off1, _) m' => m' = m0 ∧ off1 = if swap then 0#32 else 2001#32) ?_ ?_
                  rotate_left 1
                  · intro _ _; sym =>
                      fsteps_nogrp <;> ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
                  rintro _ ⟨off1, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                      refine wp_join_group (ts := [i32])
                        (fun (n1, _) m' => m' = m0 ∧ n1 = if swap then np else nn) ?_ ?_
                      rotate_left 1
                      · intro _ _; sym =>
                          fsteps_nogrp <;> ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
                      rintro _ ⟨n1, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_group (ts := [i32])
                            (fun (m1b, _) m' => m' = m0 ∧ m1b = if swap then 4002#32 else 4066#32)
                            ?_ ?_
                          rotate_left 1
                          · intro _ _; sym =>
                              fsteps_nogrp <;>
                                ftactic => (refine ⟨rfl, ?_⟩; cases swap <;> simp_all)
                          rintro _ ⟨m1b, ⟨⟩⟩ m' ⟨hm', rfl⟩; subst m'; rw [Blocks.get_here]
                          dsimp only
                          generalize hoff0_eq : (if swap then 2001#32 else 0#32) = off0 at *
                          generalize hn0_eq : (if swap then nn else np) = n0 at *
                          generalize hm0b_eq : (if swap then 4066#32 else 4002#32) = m0b at *
                          generalize hoff1_eq : (if swap then 0#32 else 2001#32) = off1 at *
                          generalize hn1_eq : (if swap then np else nn) = n1 at *
                          generalize hm1b_eq : (if swap then 4002#32 else 4066#32) = m1b at *
                          have hoff0 : off0 = 0#32 ∨ off0 = 2001#32 := by cases swap <;> simp_all
                          have hoff1 : off1 = 0#32 ∨ off1 = 2001#32 := by cases swap <;> simp_all
                          have hm0b : m0b = 4002#32 ∨ m0b = 4066#32 := by cases swap <;> simp_all
                          have hm1b : m1b = 4002#32 ∨ m1b = 4066#32 := by cases swap <;> simp_all
                          have hn0' : n0.toNat ≤ 2001 := by cases swap <;> simp_all
                          have hn1' : n1.toNat ≤ 2001 := by cases swap <;> simp_all
                          have hp0' : ∀ i < n0.toNat,
                              GateBinEntryOk nv (scr[off0.toNat + i]?.getD 0#32) := by
                            intro k hk; cases swap
                            · simp only [Bool.false_eq_true, ↓reduceIte] at hoff0_eq hn0_eq
                              rw [← hoff0_eq, show (0#32).toNat = 0 from rfl, Nat.zero_add]
                              exact hp_ok k (hn0_eq ▸ hk)
                            · simp only [↓reduceIte] at hoff0_eq hn0_eq
                              rw [← hoff0_eq, show (2001#32).toNat = 2001 from rfl]
                              exact hn_ok k (hn0_eq ▸ hk)
                          have hn1_ok' : ∀ j < n1.toNat,
                              GateBinEntryOk nv (scr[off1.toNat + j]?.getD 0#32) := by
                            intro k hk; cases swap
                            · simp only [Bool.false_eq_true, ↓reduceIte] at hoff1_eq hn1_eq
                              rw [← hoff1_eq, show (2001#32).toNat = 2001 from rfl]
                              exact hn_ok k (hn1_eq ▸ hk)
                            · simp only [↓reduceIte] at hoff1_eq hn1_eq
                              rw [← hoff1_eq, show (0#32).toNat = 0 from rfl, Nat.zero_add]
                              exact hp_ok k (hn1_eq ▸ hk)
                          have hoo0 : off0.toNat + n0.toNat ≤ 4002 := by
                            rcases hoff0 with rfl | rfl <;> grind
                          have hoo1 : off1.toNat + n1.toNat ≤ 4002 := by
                            rcases hoff1 with rfl | rfl <;> grind
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_while_state (ts := [i32, i32])
                                (α := BitVec 32 × BitVec 32 × List (BitVec 8))
                                (fun st => (st.1, st.2.1, ()))
                                (fun st => n0.toNat - st.2.1.toNat)
                                (fun (bin_p, i, lm1) m1 =>
                                  lm1.length = lm.length ∧ i.toNat ≤ n0.toNat ∧
                                  bin_p.toNat ≤ i.toNat ∧ (bin_p = 0#32 → LitMarkClear lm1) ∧
                                  (∀ x < lm.length, lm1[x]?.getD 0#8 ≠ 0#8 →
                                    ∃ u < i.toNat, let wu := scr[off0.toNat + u]?.getD 0#32
                                      (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                      x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                    array (t := i8) h.lit_mark lm1 ⋆
                                    array (t := i32) h.scratch_buf scr ⋆ R) m1)
                                ?_ ?_
                              · intro L1 hL1
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hL1 (0#32, 0#32, lm) m0
                                      ⟨rfl, Nat.zero_le _, Nat.zero_le _,
                                      fun _ => hlm_clr, fun x hx hnz => absurd (hlm_clr x hx) hnz,
                                      hm0⟩
                              · rintro L1 ⟨bin_p, i, lm1⟩ m1
                                  ⟨hlm1, hi_le, hbp_le, hbp0, hmark1, hm1⟩ hRec1
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hi_lt : i.toNat < n0.toNat := by assumption
                                      have hidx := bv32_off_idx_mul4 off0 i (by omega)
                                      have hoff_eq := bv32_off_add_toNat off0 i (by omega)
                                      have hi_mod :
                                          (off0.toNat + i.toNat) % 2 ^ 32 = off0.toNat + i.toNat :=
                                        Nat.mod_eq_of_lt (by omega)
                                      have hi_sc : off0.toNat + i.toNat < scr.length := by omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_state (ts := [i32])
                                            (α := BitVec 32 × List (BitVec 8)) (fun x => (x.1, ()))
                                            (fun (bp', lm1') mj =>
                                              lm1'.length = lm.length ∧ bp'.toNat ≤ i.toNat + 1 ∧
                                              (bp' = 0#32 → LitMarkClear lm1') ∧
                                              (∀ y < lm.length, lm1'[y]?.getD 0#8 ≠ 0#8 →
                                                ∃ u < i.toNat + 1,
                                                  let wu := scr[off0.toNat + u]?.getD 0#32
                                                  (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                                  y = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                                              (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                                array (t := i8) h.lit_mark lm1' ⋆
                                                array (t := i32) h.scratch_buf scr ⋆ R) mj)
                                            ?_ ?_
                                          · rintro J1 ⟨bp', lm1'⟩ mj
                                              ⟨hlm1', hbp_le', hbp0', hmk1', hmj⟩
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
                                                  bv_omega
                                                refine hRec1 (bp', i + 1#32, lm1') mj
                                                  (by dsimp only; rw [hi1]; omega)
                                                  ⟨hlm1', by omega, by rw [hi1]; exact hbp_le',
                                                    hbp0', ?_, hmj⟩
                                                simpa only [hi1] using hmk1'
                                          · intro J1 hJ1
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  let wp0 := scr[off0.toNat + i.toNat]
                                                  have hwp_get :
                                                      scr[off0.toNat + i.toNat]?.getD 0#32 = wp0 :=
                                                    getElem?_getD_eq scr hi_sc 0#32
                                                  have hwp_mod :
                                                      scr[(off0.toNat + i.toNat) % 2 ^ 32]'(by
                                                        rw [hi_mod]; exact hi_sc) = wp0 :=
                                                    getElem_congr hi_mod _ hi_sc
                                                  have hwp_bv : scr[(off0 + i).toNat]'(by
                                                      rw [hoff_eq]; exact hi_sc) = wp0 :=
                                                    getElem_congr hoff_eq _ hi_sc
                                                  have hwp_bin :
                                                      (wp0 &&& 0x80000000#32) ≠ 0#32 := by
                                                    rw [← hwp_mod]; assumption
                                                  have hot_lt :
                                                      (wp0 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                                                    have h1 := hp0' i.toNat hi_lt
                                                    rw [hwp_get] at h1; exact h1 hwp_bin
                                                  have hot_vals :
                                                      ((scr[(off0 + i).toNat] &&&
                                                          0x7FFFFFFF#32).setWidth 64).toNat <
                                                        vals.length := by
                                                    rw [hwp_bv, bv32_setWidth64_toNat]; omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine wp_join_state (ts := [i32])
                                                        (α := BitVec 32 × List (BitVec 8))
                                                        (fun x => (x.1, ()))
                                                        (fun (bp', lm1') mj =>
                                                          lm1'.length = lm.length ∧
                                                          bp'.toNat ≤ i.toNat + 1 ∧
                                                          (bp' = 0#32 → LitMarkClear lm1') ∧
                                                          (∀ y < lm.length,
                                                            lm1'[y]?.getD 0#8 ≠ 0#8 →
                                                            ∃ u < i.toNat + 1,
                                                              let wu :=
                                                                scr[off0.toNat + u]?.getD 0#32
                                                              (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                                              y = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                                                          (Eq (h.At hp) ⋆
                                                            array (t := i8) h.values vals ⋆
                                                            array (t := i8) h.lit_mark lm1' ⋆
                                                            array (t := i32) h.scratch_buf scr ⋆
                                                            R) mj)
                                                        ?_ ?_
                                                      · rintro J_in ⟨bp', lm1'⟩ mj hst
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic => exact hJ1 (bp', lm1') mj hst
                                                      · intro J_in hJ_in
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hot_lm :
                                                                  ((scr[(off0 + i).toNat] &&&
                                                                      0x7FFFFFFF#32).setWidth
                                                                      64).toNat < lm1.length := by
                                                                rw [hwp_bv, hlm1,
                                                                  bv32_setWidth64_toNat]; omega
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  have hbp1 :
                                                                      (bin_p + 1#32).toNat =
                                                                        bin_p.toNat + 1 := by
                                                                    bv_omega
                                                                  refine hJ_in (bin_p + 1#32,
                                                                    lm1.set
                                                                      ((scr[(off0 + i).toNat] &&&
                                                                        0x7FFFFFFF#32).setWidth
                                                                          64).toNat 1#8)
                                                                    _ ⟨by simp [hlm1],
                                                                      by rw [hbp1]; omega,
                                                                      fun h0 => absurd
                                                                        (congrArg BitVec.toNat h0)
                                                                        (by rw [hbp1]; simp),
                                                                      ?_, by framecalc⟩
                                                                  rw [hwp_bv]
                                                                  have hset := lm_set_at
                                                                    (lm := lm1) (v := 1#8)
                                                                    (l :=
                                                                      ((wp0 &&&
                                                                        0x7FFFFFFF#32).setWidth
                                                                        64).toNat)
                                                                    (P := fun y =>
                                                                      ∃ u < i.toNat + 1,
                                                                      let wu :=
                                                                        scr[off0.toNat + u]?.getD
                                                                          0#32
                                                                      (wu &&& 0x80000000#32) ≠
                                                                        0#32 ∧
                                                                      y =
                                                                        (wu &&&
                                                                          0x7FFFFFFF#32).toNat)
                                                                    (fun y hy hnz => by
                                                                      obtain ⟨u, hu, hw⟩ :=
                                                                        hmark1 y (hlm1 ▸ hy) hnz
                                                                      exact ⟨u, by omega, hw⟩)
                                                                    ⟨i.toNat, Nat.lt_succ_self _,
                                                                      by rw [hwp_get]
                                                                         exact hwp_bin,
                                                                      by rw [bv32_setWidth64_toNat,
                                                                          hwp_get]⟩
                                                                  intro y hy hnz
                                                                  exact hset y (by simp [hlm1, hy])
                                                                    hnz
                                                          · ftactic =>
                                                              exact hJ_in (bin_p, lm1) m1
                                                                ⟨hlm1, by omega, hbp0,
                                                                  fun y hy hnz => by
                                                                  obtain ⟨u, hu, hw⟩ :=
                                                                    hmark1 y hy hnz
                                                                  exact ⟨u, by omega, hw⟩, hm1⟩
                                              · ftactic =>
                                                  exact hJ1 (bin_p, lm1) m1
                                                    ⟨hlm1, by omega, hbp0, fun y hy hnz => by
                                                      obtain ⟨u, hu, hw⟩ := hmark1 y hy hnz
                                                      exact ⟨u, by omega, hw⟩, hm1⟩
                                  · ftactic =>
                                      exact hQ false lm1 scr m1 hlm1 (hbp0 (by assumption))
                                        (scrFrame_refl scr _ _) hm1
                                  · ftactic =>
                                      have hi_eq : i.toNat = n0.toNat := by omega
                                      refine wp_while_break_state (brkTs := [i32, i32, i32])
                                        (lpTs := [i32])
                                        (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32)
                                        (fun st => (st.1, st.2.1, st.2.2, ()))
                                        (fun (ml_b, mj_b, _) mb => mb = m1 ∧
                                          (ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < n1.toNat))
                                        (fun j => (j, ())) (fun j => n1.toNat - j.toNat)
                                        (fun j m2 => m2 = m1 ∧ j.toNat ≤ n1.toNat) ?_ ?_ ?_
                                      · rintro B2 ⟨ml_b, mj_b, jb⟩ mb ⟨hmb, hmb_ok⟩
                                        rw [Blocks.get_here]; dsimp only
                                        exact equiv_dir_clear_wp Γ hp h vals lm lm1 scr nv R off0 n0
                                          m0b m1b ml_b mj_b n1 mb Q X hlm hscr hoff0 hn0' hn1' hm0b
                                          hm1b hp0' hlm1 (by simpa only [hi_eq] using hmark1)
                                          (hmb ▸ hm1) hmb_ok hQ
                                      · rintro B2 L2 j m2 hB2 hL2 ⟨hm2, hj_le⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hj_lt : j.toNat < n1.toNat := by assumption
                                              have hidx := bv32_off_idx_mul4 off1 j (by omega)
                                              have hoff1_eq := bv32_off_add_toNat off1 j (by omega)
                                              have hj_mod :
                                                  (off1.toNat + j.toNat) % 2 ^ 32 =
                                                    off1.toNat + j.toNat :=
                                                Nat.mod_eq_of_lt (by omega)
                                              have hj_sc : off1.toNat + j.toNat < scr.length := by
                                                omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_join_group (ts := [i32, i32])
                                                    (fun _ m2' => m2' = m2) ?_ ?_
                                                  · rintro J2 _ m2' hm2'
                                                    rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => bv_omega
                                                      · ftactic =>
                                                          exact ⟨hm2'.trans hm2, by bv_omega⟩
                                                  · intro J2 hJ2
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          let wn := scr[off1.toNat + j.toNat]
                                                          have hwn_get :
                                                              scr[off1.toNat + j.toNat]?.getD 0#32 =
                                                                wn :=
                                                            getElem?_getD_eq scr hj_sc 0#32
                                                          have hwn_mod :
                                                              scr[(off1.toNat + j.toNat) %
                                                                2 ^ 32]'(by
                                                                  rw [hj_mod]; exact hj_sc) = wn :=
                                                            getElem_congr hj_mod _ hj_sc
                                                          have hwn_bv : scr[(off1 + j).toNat]'(by
                                                              rw [hoff1_eq]; exact hj_sc) = wn :=
                                                            getElem_congr hoff1_eq _ hj_sc
                                                          have hwn_bin :
                                                              (wn &&& 0x80000000#32) ≠ 0#32 := by
                                                            rw [← hwn_mod]; assumption
                                                          have hot_lt :
                                                              (wn &&& 0x7FFFFFFF#32).toNat <
                                                                2 * nv := by
                                                            have h1 := hn1_ok' j.toNat hj_lt
                                                            change GateBinEntryOk nv
                                                              (scr[off1.toNat + j.toNat]?.getD 0#32)
                                                              at h1
                                                            rw [hwn_get] at h1; exact h1 hwn_bin
                                                          have hot_vals_nat :
                                                              (wn &&& 0x7FFFFFFF#32).toNat <
                                                                vals.length := by omega
                                                          have hot_vals :
                                                              ((wn &&& 0x7FFFFFFF#32).setWidth
                                                                  64).toNat < vals.length := by
                                                            rw [bv32_setWidth64_toNat]
                                                            exact hot_vals_nat
                                                          have hotn_lm :
                                                              ((wn &&& 0x7FFFFFFF#32) ^^^
                                                                  1#32).toNat < lm1.length := by
                                                            have := (bv32_xor1_lt
                                                              (wn &&& 0x7FFFFFFF#32) hot_lt).2
                                                            rw [hlm1]; omega
                                                          have hotn_lm64 :
                                                              (BitVec.setWidth 64
                                                                ((wn &&& 0x7FFFFFFF#32) ^^^
                                                                    1#32)).toNat < lm1.length := by
                                                            rw [bv32_setWidth64_toNat]
                                                            exact hotn_lm
                                                          subst hm2
                                                          rw [hwn_bv]
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                exact hB2
                                                                  (((wn &&& 0x7FFFFFFF#32) ^^^
                                                                    1#32), j, j) m2
                                                                  ⟨rfl, Or.inr hj_lt⟩
                                                            · ftactic => exact rfl
                                                            · ftactic => exact rfl
                                                      · ftactic => exact rfl
                                          · ftactic =>
                                              exact hB2 (0xFFFFFFFF#32, 0#32, j) m2
                                                ⟨hm2, Or.inl rfl⟩
                                      · intro B2 L2 hB2 hL2
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact ⟨rfl, Nat.zero_le _⟩))))))

end LeanQbe.T.Examples.Kissat.Proofs.Gates
