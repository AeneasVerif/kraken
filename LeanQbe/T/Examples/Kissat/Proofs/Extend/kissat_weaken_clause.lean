/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_weaken_clause
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_weaken_clause` (`Proofs.Extend.kissat_weaken_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem weaken_clause_lit_check
    {Γ : Env} {Q : Bool × PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {h : FullHdr} {vals : List (BitVec 8)} {lvl ar ext : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {hp : BitVec 64} {nlitsBv : BitVec 64}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvl : vals.length = 2 * h.max_vars.toNat) (hll : lvl.length = h.max_vars.toNat)
    (hnlits : nlitsBv.toNat = 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.extend_stk ext ⋆ R) m)
    {cref bl lit : BitVec 32} {idx : Nat}
    (hlit_ar : (ar[cref.toNat + 3 + idx]?.getD 0#32) &&& pwLitMask = lit)
    (hne_bl : lit ≠ bl)
    {Js : Cont []}
    (hJs : ∀ m', m' = m ∧
      extLitKeep ar vals lvl cref.toNat (2 * h.cur_vars.toNat) bl idx = true → Js () m')
    (kskip : Expr Val Cont [.bool])
    (hskip : extLitKeep ar vals lvl cref.toNat (2 * h.cur_vars.toNat) bl idx = false →
      wp Γ Q X kskip m) :
    wp Γ Q X
      (Expr.let_ (op1 (.zext 32 64) (.var lit)) fun p =>
      Expr.let_ (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p.fst) (.var nlitsBv)) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (op2 (.lshr i32) (.var lit) (.imm 1#32)) fun p =>
        Expr.let_ (op1 (.zext 32 64) (.var p.fst)) fun p =>
        Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 4#64)) fun p =>
        Expr.let_ (op2 (.add i64) (.var h.level) (.var p.fst)) fun p =>
        Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
        Expr.let_ (op2 (.cmp CmpOp.eq i32 .bool rfl) (.var ld) (.imm 0#32)) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (op1 (.zext 32 64) (.var lit)) fun p =>
          Expr.let_ (op2 (.add i64) (.var h.values) (.var p.fst)) fun p =>
          Expr.load (Ty.bits 8) (Arg.var p.fst) fun ld =>
          Expr.let_ (op1 (.trunc 32 8) (.imm 0#32)) fun p =>
          Expr.let_ (op1 (.sext 8 32) (.var ld)) fun p_1 =>
          Expr.let_ (op1 (.sext 8 32) (.var p.fst)) fun p =>
          Expr.let_ (op2 (.cmp CmpOp.slt i32 .bool rfl) (.var p_1.fst) (.var p.fst)) fun p =>
          Expr.jnz (Arg.var p.fst) kskip (Expr.jump Js ()))
          (Expr.jump Js ()))
        (Expr.jump Js ())) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hskip (extLitKeep_eq_false_skip (bl := bl) hlit_ar (by grind)
          (by rw [List.getElem?_eq_getElem (by grind), Option.getD_some]; grind)
          (by rw [List.getElem?_eq_getElem (by grind), Option.getD_some]; grind))
    · ftactic =>
        refine ⟨rfl, extLitKeep_eq_true hlit_ar hne_bl fun ⟨_, _, hv⟩ => ?_⟩
        rw [List.getElem?_eq_getElem (by grind), Option.getD_some] at hv; grind
    · ftactic => exact ⟨rfl, by grind [extLitKeep_eq_true, List.getElem?_eq_getElem]⟩
    · ftactic => exact ⟨rfl, by grind [extLitKeep_eq_true]⟩

public theorem kissat_weaken_clause_wp (Γ : Env) :
    ∀ xs m Q X, weakenClauseSpec xs m Q X →
      Func.wp Γ kissat_weaken_clause_body xs m Q X := by
  rintro ⟨hp, blkLit, cref, ⟨⟩⟩ m Q X ⟨h, vals, lvl, ar, ext, R, hok, hm, hQ⟩
  have hmv := hok.weaken.mv_bound
  have hec := hok.weaken.ec_bound
  have hcv := hok.weaken.cv_le
  have hel := hok.weaken.el_le
  have hvl := hok.weaken.vals_len
  have hll := hok.weaken.lvl_len
  have hex := hok.weaken.ext_len
  have har := hok.ar_len
  have hal := hok.al_le
  have hac := hok.ac_bound
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by omega)
  unfold Func.wp kissat_weaken_clause_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
    · ftactic =>
        exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
    · ftactic =>
        have hcr3 : cref.toNat + 3 ≤ h.arena_len.toNat := by grind
        have hcr2_lt : (cref.setWidth 64 + 2#64).toNat < ar.length := by grind
        let szBv : BitVec 32 := ar[(cref.setWidth 64 + 2#64).toNat]'hcr2_lt
        let sz : Nat := szBv.toNat
        have hc3sz : cref.toNat + 3 + sz ≤ h.arena_len.toNat := by grind
        let bl : BitVec 32 := blkLit &&& pwLitMask
        let cnt := extKeepCount ar vals lvl cref.toNat (2 * h.cur_vars.toNat) bl
        refine wp_loop_inv (ts := [i64, i32])
          (fun (keep, i, ()) m1 =>
            i.toNat ≤ sz ∧ keep.toNat = cnt i.toNat ∧ m1 = m)
          (fun (_, i, ()) _ => sz - i.toNat)
          ?_ ?_
        · intro J1 hLoop1
          sym =>
            fsteps
            ftactic => exact ⟨Nat.zero_le _, rfl, rfl⟩
        · intro J1 ⟨keep, i, ⟨⟩⟩ m1 ⟨hi_le, hkeep_eq, hm1⟩ hLoop1
          rcases hm1.symm with rfl
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < sz := by grind
                have hli_lt : cref.toNat + 3 + i.toNat < ar.length := by rw [har]; omega
                let lit : BitVec 32 := (ar[cref.toNat + 3 + i.toNat]'hli_lt) &&& pwLitMask
                have hlit_ar :
                    (ar[cref.toNat + 3 + i.toNat]?.getD 0#32) &&& pwLitMask = lit := by
                  rw [List.getElem?_eq_getElem hli_lt, Option.getD_some]
                have hkeep_ub : keep.toNat ≤ i.toNat := hkeep_eq ▸ extKeepCount_le ..
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                      (fun k => (k, ())) (fun k => k.toNat = cnt (i.toNat + 1)) ?_ ?_
                    · intro _ k hk
                      sym =>
                        fsteps
                        · ftactic => grind
                        · ftactic => exact ⟨by grind, by grind, rfl⟩
                    · intro Jk hJk
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hne_bl : lit ≠ bl := by grind [pwLitMask]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state0 (α := Unit)
                                  (fun _ m' => m' = m ∧
                                    extLitKeep ar vals lvl cref.toNat
                                      (2 * h.cur_vars.toNat) bl i.toNat = true) ?_ ?_
                                · rintro _ ⟨⟩ m' ⟨rfl, htk⟩
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      dsimp only [cnt] at *; grind [extKeepCount_succ]
                                · intro Js hJs
                                  have hli_eq4 : ((BitVec.setWidth 64 cref + 3#64 +
                                      BitVec.setWidth 64 i) * 4#64).toNat / 4 =
                                      cref.toNat + 3 + i.toNat := by grind
                                  exact weaken_clause_lit_check hcv hvl hll hnlits hm
                                    (cref := cref) (bl := bl) (idx := i.toNat)
                                    (lit := (ar[((BitVec.setWidth 64 cref + 3#64 +
                                        BitVec.setWidth 64 i) * 4#64).toNat / 4]'(by
                                          rw [hli_eq4]; exact hli_lt)) &&& 2147483647#32)
                                    (by simpa only [hli_eq4, lit, pwLitMask] using hlit_ar)
                                    (by simpa only [hli_eq4, lit, pwLitMask] using hne_bl)
                                    (fun m' hm' => hJs () m' hm') _ fun hfk => by
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          dsimp only [cnt] at *; grind [extKeepCount_succ]
                        · ftactic =>
                            have heq_bl : (ar[cref.toNat + 3 + i.toNat]?.getD 0#32) &&&
                                pwLitMask = bl := by rw [hlit_ar]; grind [pwLitMask]
                            have hfk := extLitKeep_eq_false_bl (vals := vals) (lvl := lvl)
                              (nlits := 2 * h.cur_vars.toNat) heq_bl
                            sym =>
                              fsteps
                              ftactic =>
                                dsimp only [cnt] at *; grind [extKeepCount_succ]
            · ftactic =>
                exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
            · ftactic =>
                have hi_eq : i.toNat = sz := by grind
                rw [hi_eq] at hkeep_eq
                have hkeep_ub : keep.toNat ≤ sz := hkeep_eq ▸ extKeepCount_le ..
                have hfit : h.extend_len.toNat + 1 + keep.toNat ≤ h.extend_cap.toNat := by grind
                have hi0 : h.extend_len.toNat < ext.length := by rw [hex]; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i32, i64])
                      (fun (i2, p, ()) m2 =>
                        i2.toNat ≤ sz ∧
                        p.toNat = h.extend_len.toNat + 1 + cnt i2.toNat ∧
                        ∃ ext2 : List (BitVec 32), ext2.length = ext.length ∧
                          (∀ k < h.extend_len.toNat, ext2[k]? = ext[k]?) ∧
                          (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                            array (t := i32) h.level lvl ⋆
                            array (t := i32) h.arena ar ⋆
                            array (t := i32) h.extend_stk ext2 ⋆ R) m2)
                      (fun (i2, _, ()) _ => sz - i2.toNat)
                      ?_ ?_
                    · intro J2 hLoop2
                      sym =>
                        fsteps
                        ftactic =>
                          refine ⟨Nat.zero_le _, ?_,
                            ext.set ((h.extend_len * 4#64).toNat / 4)
                              (blkLit &&& 2147483647#32 ||| 2147483648#32),
                            by simp [hex], ?_, ?_⟩
                          · dsimp only [cnt]; grind [extKeepCount_zero]
                          · intro k hk; rw [List.getElem?_set_ne (by grind)]
                          · framecalc
                    · intro J2 ⟨i2, p, ⟨⟩⟩ m2
                        ⟨hi2_le, hp_eq, ext2, hext2, hpres2, hm2⟩ hLoop2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hi2_lt : i2.toNat < sz := by grind
                            have hli2_eq3 : ((BitVec.setWidth 64 cref + 3#64 +
                                BitVec.setWidth 64 i2) * 4#64).toNat / 4 =
                                cref.toNat + 3 + i2.toNat := by grind
                            have hli2_lt : cref.toNat + 3 + i2.toNat < ar.length := by
                              rw [har]; omega
                            let lit2 : BitVec 32 :=
                              (ar[cref.toNat + 3 + i2.toNat]'hli2_lt) &&& pwLitMask
                            have hlit2_ar :
                                (ar[cref.toNat + 3 + i2.toNat]?.getD 0#32) &&&
                                  pwLitMask = lit2 := by
                              rw [List.getElem?_eq_getElem hli2_lt, Option.getD_some]
                            have hcnt_le_keep : cnt (i2.toNat + 1) ≤ keep.toNat :=
                              hkeep_eq ▸ extKeepCount_mono _ _ _ _ _ _ (by omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (t := i64)
                                  (α := BitVec 64 × List (BitVec 32)) Prod.fst
                                  (fun ⟨p', ext'⟩ m' =>
                                    p'.toNat =
                                      h.extend_len.toNat + 1 + cnt (i2.toNat + 1) ∧
                                    ext'.length = ext.length ∧
                                    (∀ k < h.extend_len.toNat, ext'[k]? = ext[k]?) ∧
                                    (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                      array (t := i32) h.level lvl ⋆
                                      array (t := i32) h.arena ar ⋆
                                      array (t := i32) h.extend_stk ext' ⋆ R) m')
                                  ?_ ?_
                                · rintro _ ⟨p', ext'⟩ m'
                                    ⟨hp'eq, hext', hpres', hm'⟩
                                  sym =>
                                    fsteps
                                    · ftactic => grind
                                    · ftactic =>
                                        exact ⟨by grind, by grind, ext', hext', hpres', hm'⟩
                                · intro Jw hJw
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hne_bl : lit2 ≠ bl := by grind [pwLitMask]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine wp_join_state0 (α := Unit)
                                              (fun _ m' => m' = m2 ∧
                                                extLitKeep ar vals lvl cref.toNat
                                                  (2 * h.cur_vars.toNat) bl i2.toNat =
                                                  true)
                                              ?_ ?_
                                            · rintro _ ⟨⟩ m' ⟨rfl, htk⟩
                                              have hstep : cnt (i2.toNat + 1) =
                                                  cnt i2.toNat + 1 := by
                                                dsimp only [cnt]
                                                rw [extKeepCount_succ, htk]; simp
                                              have hp_lt : p.toNat < ext2.length := by
                                                rw [hext2, hex]; omega
                                              have hp1 : (p + 1#64).toNat =
                                                  h.extend_len.toNat + 1 +
                                                    cnt (i2.toNat + 1) := by grind
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  refine hJw (p + 1#64,
                                                    ext2.set ((p * 4#64).toNat / 4)
                                                      (ar[((BitVec.setWidth 64 cref + 3#64 +
                                                          BitVec.setWidth 64 i2) *
                                                          4#64).toNat / 4]'(by
                                                            have : ((BitVec.setWidth 64 cref +
                                                                3#64 + BitVec.setWidth 64 i2) *
                                                                4#64).toNat / 4 =
                                                                cref.toNat + 3 + i2.toNat := by
                                                              grind
                                                            rw [this]; exact hli2_lt) &&&
                                                        2147483647#32))
                                                    _ ⟨hp1, by simp [hext2], ?_, ?_⟩
                                                  · intro k hk
                                                    rw [List.getElem?_set_ne (by grind)]
                                                    exact hpres2 k hk
                                                  · framecalc
                                            · intro Js hJs
                                              exact weaken_clause_lit_check hcv hvl hll hnlits hm2
                                                (cref := cref) (bl := bl) (idx := i2.toNat)
                                                (lit := (ar[((BitVec.setWidth 64 cref + 3#64 +
                                                    BitVec.setWidth 64 i2) * 4#64).toNat / 4]'(by
                                                      rw [hli2_eq3]; exact hli2_lt)) &&&
                                                    2147483647#32)
                                                (by simpa only [hli2_eq3, lit2, pwLitMask] using
                                                  hlit2_ar)
                                                (by simpa only [hli2_eq3, lit2, pwLitMask] using
                                                  hne_bl)
                                                (fun m' hm' => hJs () m' hm') _ fun hfk => by
                                                  exact hJw (p, ext2) m2
                                                    ⟨by
                                                      dsimp only [cnt]
                                                      rw [extKeepCount_succ, hfk]
                                                      simpa using hp_eq,
                                                     hext2, hpres2, hm2⟩
                                    · ftactic =>
                                        have heq_bl :
                                            (ar[cref.toNat + 3 + i2.toNat]?.getD
                                              0#32) &&& pwLitMask = bl := by
                                          rw [hlit2_ar]; grind [pwLitMask]
                                        have hfk := extLitKeep_eq_false_bl (vals := vals)
                                          (lvl := lvl) (nlits := 2 * h.cur_vars.toNat)
                                          heq_bl
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact hJw (p, ext2) m2
                                              ⟨by
                                                dsimp only [cnt]
                                                rw [extKeepCount_succ, hfk]
                                                simpa using hp_eq,
                                               hext2, hpres2, hm2⟩
                        · ftactic =>
                            have hi2_eq : i2.toNat = sz := by grind
                            rw [hi2_eq, ← hkeep_eq] at hp_eq
                            sym =>
                              fsteps
                              ftactic =>
                                refine hQ true p ext2 _ hext2 (by omega) hpres2 ?_
                                framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Extend
