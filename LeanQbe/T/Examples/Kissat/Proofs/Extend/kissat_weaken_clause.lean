/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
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

private theorem bv64_mul4_div4 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    (x * 4#64).toNat / 4 = x.toNat := by
  have hlt : x.toNat * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt,
    Nat.mul_div_cancel _ (by decide)]

private theorem bv32_zext_add3_toNat (cref : BitVec 32) :
    (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by
  rw [bv64_add_toNat (by
      rw [Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_right cref.isLt 3) (by decide)),
    Common.bv32_setWidth64_toNat]; rfl

private theorem bv32_zext_add2_toNat (cref : BitVec 32) :
    (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by
  rw [bv64_add_toNat (by
      rw [Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_right cref.isLt 2) (by decide)),
    Common.bv32_setWidth64_toNat]; rfl

private theorem bv32_zext_add3_add_toNat (cref i : BitVec 32) :
    (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat = cref.toNat + 3 + i.toNat := by
  rw [bv64_add_toNat (by
      rw [bv32_zext_add3_toNat, Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cref.isLt 3) i.isLt) (by decide)),
    bv32_zext_add3_toNat, Common.bv32_setWidth64_toNat]

private theorem nat_mod64_mul4_div4 {n : Nat} (hn : n < 2 ^ 30) :
    n % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)),
    idx_mul4_div4 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))]

private theorem bv32_zext_add3_add_mul4 {cref i : BitVec 32}
    (h : cref.toNat + 3 + i.toNat < 2 ^ 30) :
    ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 i) * 4#64).toNat / 4 =
      cref.toNat + 3 + i.toNat := by
  have h30 : (cref.setWidth 64 + 3#64 + i.setWidth 64).toNat < 2 ^ 30 := by
    rw [bv32_zext_add3_add_toNat]; exact h
  rw [bv64_mul4_div4 h30, bv32_zext_add3_add_toNat]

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
  have hl_mod : lit.toNat % 2 ^ 64 = lit.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans lit.isLt (by decide))
  have hl_shr : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := Common.bv32_shr1_toNat lit
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt_nl : lit.toNat < 2 * h.cur_vars.toNat := by
          have hc : lit.toNat % 2 ^ 64 < nlitsBv.toNat := by assumption
          rwa [hl_mod, hnlits] at hc
        have hlt_vl : lit.toNat < vals.length :=
          hvl ▸ Nat.lt_of_lt_of_le hlt_nl (Nat.mul_le_mul_left 2 hcv)
        have hlt_ll : lit.toNat / 2 < lvl.length :=
          hll ▸ Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt_nl (Nat.mul_le_mul_left 2 hcv))
        have hlvl : lvl[lit.toNat / 2]?.getD 0#32 = 0#32 := by
          rw [List.getElem?_eq_getElem hlt_ll, Option.getD_some]
          have hc : lvl[(lit >>> (1 : Nat)).toNat]'(hl_shr ▸ hlt_ll) = 0#32 := by assumption
          simpa only [hl_shr] using hc
        have hval : ((vals[lit.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true := by
          rw [List.getElem?_eq_getElem hlt_vl, Option.getD_some]
          assumption
        exact hskip (extLitKeep_eq_false_skip (bl := bl) hlit_ar hlt_nl hlvl hval)
    · ftactic =>
        refine ⟨rfl, extLitKeep_eq_true hlit_ar hne_bl fun ⟨hlt_nl, _, hv⟩ => ?_⟩
        have hlt_vl : lit.toNat < vals.length :=
          hvl ▸ Nat.lt_of_lt_of_le hlt_nl (Nat.mul_le_mul_left 2 hcv)
        rw [List.getElem?_eq_getElem hlt_vl, Option.getD_some] at hv
        have hc : (BitVec.signExtend 32 (vals[lit.toNat]'hlt_vl)).slt 0#32 = false := by assumption
        rw [hc] at hv; exact Bool.false_ne_true hv
    · ftactic =>
        refine ⟨rfl, extLitKeep_eq_true hlit_ar hne_bl fun ⟨hlt_nl, hlvl, _⟩ => ?_⟩
        have hlt_ll : lit.toNat / 2 < lvl.length :=
          hll ▸ Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt_nl (Nat.mul_le_mul_left 2 hcv))
        rw [List.getElem?_eq_getElem hlt_ll, Option.getD_some] at hlvl
        have hc : ¬ lvl[(lit >>> (1 : Nat)).toNat]'(hl_shr ▸ hlt_ll) = 0#32 := by assumption
        simp only [hl_shr] at hc
        exact hc hlvl
    · ftactic =>
        refine ⟨rfl, extLitKeep_eq_true hlit_ar hne_bl fun ⟨hlt_nl, _, _⟩ => ?_⟩
        have hc : ¬ lit.toNat % 2 ^ 64 < nlitsBv.toNat := by assumption
        rw [hl_mod, hnlits] at hc
        exact hc hlt_nl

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
    bv64_shl1_lt63_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hcv hmv) (by decide))
  dsimp only [Func.wp, kissat_weaken_clause_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
    · ftactic =>
        exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
    · ftactic =>
        have hcr3 : cref.toNat + 3 ≤ h.arena_len.toNat := by
          have hc : ¬ h.arena_len.toNat < (cref.setWidth 64 + 3#64).toNat := by assumption
          have hle := Nat.le_of_not_lt hc
          rwa [bv32_zext_add3_toNat] at hle
        have hcr2_lt : (cref.setWidth 64 + 2#64).toNat < ar.length := by
          rw [bv32_zext_add2_toNat, har]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref.toNat)
            (Nat.le_trans hcr3 hal)
        let szBv : BitVec 32 := ar[(cref.setWidth 64 + 2#64).toNat]'hcr2_lt
        let sz : Nat := szBv.toNat
        have hcr2_nat : (cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            (cref.setWidth 64 + 2#64).toNat := by
          rw [bv32_zext_add2_toNat]
          exact nat_mod64_mul4_div4
            (Nat.lt_trans (har ▸ (bv32_zext_add2_toNat cref ▸ hcr2_lt)) hac)
        have hc3sz : cref.toNat + 3 + sz ≤ h.arena_len.toNat := by
          have hc : ¬ h.arena_len.toNat <
              (cref.toNat + (3#64 : BitVec 64).toNat +
                (ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                  rw [hcr2_nat]; exact hcr2_lt)).toNat) % 2 ^ 64 := by assumption
          simp only [hcr2_nat] at hc
          have hle := Nat.le_of_not_lt hc
          have hlt64 : cref.toNat + 3 + sz < 2 ^ 64 :=
            Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cref.isLt 3) szBv.isLt) (by decide)
          rwa [show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt hlt64] at hle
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
                have hi_lt : i.toNat < sz := by
                  have hc : i.toNat <
                      (ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                        rw [hcr2_nat]; exact hcr2_lt)).toNat := by assumption
                  simpa only [hcr2_nat] using hc
                have hi1_toNat : (i + 1#32).toNat = i.toNat + 1 :=
                  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) szBv.isLt)
                have hli_lt : cref.toNat + 3 + i.toNat < ar.length :=
                  har ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) (Nat.le_trans hc3sz hal)
                have hli_eq4 : ((BitVec.setWidth 64 cref + 3#64 +
                    BitVec.setWidth 64 i) * 4#64).toNat / 4 = cref.toNat + 3 + i.toNat :=
                  bv32_zext_add3_add_mul4 (Nat.lt_trans (har ▸ hli_lt) hac)
                have hli_nat : (cref.toNat + 3 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                    cref.toNat + 3 + i.toNat :=
                  nat_mod64_mul4_div4 (Nat.lt_trans (har ▸ hli_lt) hac)
                let lit : BitVec 32 := (ar[cref.toNat + 3 + i.toNat]'hli_lt) &&& pwLitMask
                have hlit_ar :
                    (ar[cref.toNat + 3 + i.toNat]?.getD 0#32) &&& pwLitMask = lit := by
                  rw [List.getElem?_eq_getElem hli_lt, Option.getD_some]
                have hkeep_ub : keep.toNat ≤ i.toNat := hkeep_eq ▸ extKeepCount_le ..
                have hkeep1_toNat : (keep + 1#64).toNat = keep.toNat + 1 :=
                  bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right
                    (Nat.lt_of_le_of_lt hkeep_ub (Nat.lt_trans hi_lt szBv.isLt)) 1) (by decide))
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                      (fun k => (k, ())) (fun k => k.toNat = cnt (i.toNat + 1)) ?_ ?_
                    · intro _ k hk
                      sym =>
                        fsteps
                        · ftactic =>
                            change sz - (i + 1#32).toNat < sz - i.toNat
                            rw [hi1_toNat]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _)
                        · ftactic =>
                            refine ⟨by
                                change (i + 1#32).toNat ≤ sz
                                rw [hi1_toNat]; exact Nat.succ_le_of_lt hi_lt,
                              by change k.toNat = cnt (i + 1#32).toNat; rw [hi1_toNat]; exact hk,
                              rfl⟩
                    · intro Jk hJk
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hne_bl : lit ≠ bl := by
                              have hc : ¬ (ar[(cref.toNat + 3 + i.toNat) % 2 ^ 64 *
                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hli_nat]; exact hli_lt) &&&
                                  2147483647#32) = (blkLit &&& 2147483647#32) := by assumption
                              simpa only [hli_nat, lit, bl, pwLitMask] using hc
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
                                      change (keep + 1#64).toNat = cnt (i.toNat + 1)
                                      dsimp only [cnt] at hkeep_eq ⊢
                                      rw [hkeep1_toNat, hkeep_eq, extKeepCount_succ, htk]
                                      rfl
                                · intro Js hJs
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
                                          dsimp only [cnt] at hkeep_eq ⊢
                                          simp only [extKeepCount_succ, hfk, Bool.false_eq_true,
                                            ↓reduceIte, Nat.add_zero]
                                          exact hkeep_eq
                        · ftactic =>
                            have heq_bl : (ar[cref.toNat + 3 + i.toNat]?.getD 0#32) &&&
                                pwLitMask = bl := by
                              rw [hlit_ar]
                              have hc : (ar[(cref.toNat + 3 + i.toNat) % 2 ^ 64 *
                                  (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hli_nat]; exact hli_lt) &&&
                                  2147483647#32) = (blkLit &&& 2147483647#32) := by assumption
                              simpa only [hli_nat, lit, bl, pwLitMask] using hc
                            have hfk := extLitKeep_eq_false_bl (vals := vals) (lvl := lvl)
                              (nlits := 2 * h.cur_vars.toNat) heq_bl
                            sym =>
                              fsteps
                              ftactic =>
                                dsimp only [cnt] at hkeep_eq ⊢
                                simp only [extKeepCount_succ, hfk, Bool.false_eq_true, ↓reduceIte,
                                  Nat.add_zero]
                                exact hkeep_eq
            · ftactic =>
                exact hQ false h.extend_len ext m rfl hel (fun _ _ => rfl) (by framecalc)
            · ftactic =>
                have hi_eq : i.toNat = sz := by
                  have hnot : ¬ i.toNat <
                      (ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                        rw [hcr2_nat]; exact hcr2_lt)).toNat := by assumption
                  simp only [hcr2_nat] at hnot
                  exact Nat.le_antisymm hi_le (Nat.le_of_not_lt hnot)
                rw [hi_eq] at hkeep_eq
                have hkeep_ub : keep.toNat ≤ sz := hkeep_eq ▸ extKeepCount_le ..
                have h1keep_toNat : (1#64 + keep).toNat = 1 + keep.toNat :=
                  bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_left
                    (Nat.lt_of_le_of_lt hkeep_ub szBv.isLt) 1) (by decide))
                have hfit : h.extend_len.toNat + 1 + keep.toNat ≤ h.extend_cap.toNat := by
                  have hc : ¬ (h.extend_cap - h.extend_len).toNat < (1#64 + keep).toNat := by
                    assumption
                  have hle := Nat.le_of_not_lt hc
                  rw [bv64_sub_toNat hel, h1keep_toNat] at hle
                  have hsum := Nat.add_le_add_left hle h.extend_len.toNat
                  rw [Nat.add_sub_of_le hel, ← Nat.add_assoc] at hsum
                  exact hsum
                have hi0 : h.extend_len.toNat < ext.length :=
                  hex ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                    (Nat.le_trans (Nat.le_add_right _ _) hfit)
                have hel30 : h.extend_len.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hel hec
                have hel1_toNat : (h.extend_len + 1#64).toNat = h.extend_len.toNat + 1 :=
                  bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hel30 1) (by decide))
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
                          · change (h.extend_len + 1#64).toNat =
                              h.extend_len.toNat + 1 + cnt 0
                            dsimp only [cnt]
                            rw [extKeepCount_zero, Nat.add_zero]
                            exact hel1_toNat
                          · intro k hk
                            rw [List.getElem?_set_ne (by
                              rw [bv64_mul4_div4 hel30]; exact Nat.ne_of_gt hk)]
                          · framecalc
                    · intro J2 ⟨i2, p, ⟨⟩⟩ m2
                        ⟨hi2_le, hp_eq, ext2, hext2, hpres2, hm2⟩ hLoop2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hi2_lt : i2.toNat < sz := by
                              have hc : i2.toNat <
                                  (ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                    rw [hcr2_nat]; exact hcr2_lt)).toNat := by assumption
                              simpa only [hcr2_nat] using hc
                            have hi2_1 : (i2 + 1#32).toNat = i2.toNat + 1 :=
                              Common.bv32_add1_toNat
                                (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi2_lt) szBv.isLt)
                            have hli2_lt : cref.toNat + 3 + i2.toNat < ar.length :=
                              har ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi2_lt _)
                                (Nat.le_trans hc3sz hal)
                            have hli2_eq3 : ((BitVec.setWidth 64 cref + 3#64 +
                                BitVec.setWidth 64 i2) * 4#64).toNat / 4 =
                                cref.toNat + 3 + i2.toNat :=
                              bv32_zext_add3_add_mul4 (Nat.lt_trans (har ▸ hli2_lt) hac)
                            have hli2_nat : (cref.toNat + 3 + i2.toNat) % 2 ^ 64 *
                                (4 % 2 ^ 64) % 2 ^ 64 / 4 = cref.toNat + 3 + i2.toNat :=
                              nat_mod64_mul4_div4 (Nat.lt_trans (har ▸ hli2_lt) hac)
                            let lit2 : BitVec 32 :=
                              (ar[cref.toNat + 3 + i2.toNat]'hli2_lt) &&& pwLitMask
                            have hlit2_ar :
                                (ar[cref.toNat + 3 + i2.toNat]?.getD 0#32) &&&
                                  pwLitMask = lit2 := by
                              rw [List.getElem?_eq_getElem hli2_lt, Option.getD_some]
                            have hcnt_le_keep : cnt (i2.toNat + 1) ≤ keep.toNat :=
                              hkeep_eq ▸ extKeepCount_mono _ _ _ _ _ _ (Nat.succ_le_of_lt hi2_lt)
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
                                    · ftactic =>
                                        change sz - (i2 + 1#32).toNat < sz - i2.toNat
                                        rw [hi2_1]
                                        exact Nat.sub_lt_sub_left hi2_lt (Nat.lt_succ_self _)
                                    · ftactic =>
                                        refine ⟨by
                                            change (i2 + 1#32).toNat ≤ sz
                                            rw [hi2_1]; exact Nat.succ_le_of_lt hi2_lt,
                                          by
                                            change p'.toNat =
                                              h.extend_len.toNat + 1 + cnt (i2 + 1#32).toNat
                                            rw [hi2_1]; exact hp'eq,
                                          ext', hext', hpres', hm'⟩
                                · intro Jw hJw
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hne_bl : lit2 ≠ bl := by
                                          have hc : ¬ (ar[(cref.toNat + 3 + i2.toNat) % 2 ^ 64 *
                                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                rw [hli2_nat]; exact hli2_lt) &&& 2147483647#32) =
                                              (blkLit &&& 2147483647#32) := by assumption
                                          simpa only [hli2_nat, lit2, bl, pwLitMask] using hc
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
                                              have hp_lt_cap : p.toNat < h.extend_cap.toNat := by
                                                have hle1 : p.toNat + 1 ≤ h.extend_cap.toNat := by
                                                  rw [hp_eq, Nat.add_assoc, ← hstep]
                                                  exact Nat.le_trans
                                                    (Nat.add_le_add_left hcnt_le_keep _) hfit
                                                exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle1
                                              have hp_lt : p.toNat < ext2.length :=
                                                hext2 ▸ hex ▸ hp_lt_cap
                                              have hp30 : p.toNat < 2 ^ 30 :=
                                                Nat.lt_trans hp_lt_cap hec
                                              have hp1 : (p + 1#64).toNat =
                                                  h.extend_len.toNat + 1 +
                                                    cnt (i2.toNat + 1) := by
                                                rw [bv64_add1_toNat
                                                  (Nat.lt_trans (Nat.add_lt_add_right hp30 1)
                                                    (by decide)),
                                                  hp_eq, hstep, Nat.add_assoc]
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  refine hJw (p + 1#64,
                                                    ext2.set ((p * 4#64).toNat / 4)
                                                      (ar[((BitVec.setWidth 64 cref + 3#64 +
                                                          BitVec.setWidth 64 i2) *
                                                          4#64).toNat / 4]'(by
                                                            rw [hli2_eq3]; exact hli2_lt) &&&
                                                        2147483647#32))
                                                    _ ⟨hp1, by simp [hext2], ?_, ?_⟩
                                                  · intro k hk
                                                    rw [List.getElem?_set_ne (by
                                                      rw [bv64_mul4_div4 hp30, hp_eq]
                                                      exact Nat.ne_of_gt
                                                        (Nat.lt_of_lt_of_le
                                                          (Nat.lt_succ_of_lt hk)
                                                          (Nat.le_add_right _ _)))]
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
                                          rw [hlit2_ar]
                                          have hc : (ar[(cref.toNat + 3 + i2.toNat) % 2 ^ 64 *
                                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                rw [hli2_nat]; exact hli2_lt) &&& 2147483647#32) =
                                              (blkLit &&& 2147483647#32) := by assumption
                                          simpa only [hli2_nat, lit2, bl, pwLitMask] using hc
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
                            have hi2_eq : i2.toNat = sz := by
                              have hnot : ¬ i2.toNat <
                                  (ar[(cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                    rw [hcr2_nat]; exact hcr2_lt)).toNat := by assumption
                              simp only [hcr2_nat] at hnot
                              exact Nat.le_antisymm hi2_le (Nat.le_of_not_lt hnot)
                            rw [hi2_eq, ← hkeep_eq] at hp_eq
                            sym =>
                              fsteps
                              ftactic =>
                                refine hQ true p ext2 _ hext2 (hp_eq ▸ hfit) hpres2 ?_
                                framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Extend
