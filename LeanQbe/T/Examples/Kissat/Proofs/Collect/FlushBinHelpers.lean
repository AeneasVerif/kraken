/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure Helpers for `kissat_flush_binary_watches*`
(`Proofs.Collect.FlushBinHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect

/-! ## 1. Memory Predicate & Header / `ArrLensOk` Bridges -/

public abbrev FlushMem (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64)
    (vals : List (BitVec 8)) (lvl fl wvec wstk wsort : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (((h.set_wusable wu).set_num_binary nb).At hp) ⋆
    array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R

public theorem flushMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h collectFlushArrs vs ⋆ R) m) :
    FlushMem hp h h.wusable h.num_binary vs.values vs.level vs.flags vs.watch_vec vs.watch_stk
      vs.wsort R m := by
  have hs : (h.set_wusable h.wusable).set_num_binary h.num_binary = h := by
    cases h; simp [FullHdr.set_wusable, FullHdr.set_num_binary]
  rw [FlushMem, hs]
  simpa only [collectFlushArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

public theorem flushMem_to_arrSet_nodefrag {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu nb : BitVec 64} {fl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMem hp h wu nb vs.values vs.level fl wvec wstk wsort R m) :
    (Eq ((collectFlushHdr h h.wlen wu nb).At hp) ⋆
      ArrSet (collectFlushHdr h h.wlen wu nb) collectFlushArrs
        ((((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort) ⋆ R)
      m := by
  have h1 : (h.set_wusable wu).set_num_binary nb = collectFlushHdr h h.wlen wu nb := by
    cases h; simp [collectFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_num_binary]
  have harr : ArrSet (collectFlushHdr h h.wlen wu nb) collectFlushArrs
      ((((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort) =
      (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.level vs.level ⋆
          (array (t := i32) h.flags fl ⋆
            (array (t := i32) h.watch_vec wvec ⋆
              (array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort))))) := by
    simp only [collectFlushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
    rfl
  rw [harr]
  simpa only [FlushMem, h1, sep_assoc] using hm

public theorem flushMem_to_defrag_pre {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu nb : BitVec 64} {fl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMem hp h wu nb vs.values vs.level fl wvec wstk wsort R m) :
    let h0 := (h.set_wusable wu).set_num_binary nb
    let vs0 := (((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort
    (Eq (h0.At hp) ⋆ ArrSet h0 collectFlushArrs vs0 ⋆ R) m := by
  intro h0 vs0
  have harr : ArrSet h0 collectFlushArrs vs0 =
      (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.level vs.level ⋆
          (array (t := i32) h.flags fl ⋆
            (array (t := i32) h.watch_vec wvec ⋆
              (array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort))))) := by
    simp only [collectFlushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, h0, vs0]
    rfl
  rw [harr]
  simpa only [FlushMem, h0, sep_assoc] using hm

public theorem defragHdr_flushHdr_eq (h : FullHdr) (wu nb wlen' : BitVec 64) :
    defragHdr ((h.set_wusable wu).set_num_binary nb) wlen' =
      collectFlushHdr h wlen' 0#64 nb := by
  cases h; simp [defragHdr, collectFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable,
    FullHdr.set_num_binary]

public theorem flush_arrLensOk_upd {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectFlushArrs vs)
    {fl wvec wstk wsort : List (BitVec 32)} {wlen' wu' nb' : BitVec 64}
    (hfl : fl.length = h.max_vars.toNat)
    (hwv : wvec.length = 4 * h.max_vars.toNat) (hwl : wstk.length = h.wcap.toNat)
    (hws : wsort.length = 2 * h.max_vars.toNat) :
    ArrLensOk (collectFlushHdr h wlen' wu' nb') collectFlushArrs
      ((((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort) := by
  have hc : h.CfgEq (collectFlushHdr h wlen' wu' nb') := rfl
  have h1 := col_arrLensOk_congr_hdr hc hlen
  have h1f := col_arrLensOk_set h1 (a := .flags) (xs := fl)
    (by rw [expectedArrLen_congr_hdr hc]; exact hfl)
  have h2 := col_arrLensOk_set h1f (a := .watch_vec) (xs := wvec)
    (by rw [expectedArrLen_congr_hdr hc]; exact hwv)
  have h3 := col_arrLensOk_set h2 (a := .watch_stk) (xs := wstk)
    (by rw [expectedArrLen_congr_hdr hc]; exact hwl)
  exact col_arrLensOk_set h3 (a := .wsort) (xs := wsort)
    (by rw [expectedArrLen_congr_hdr hc]; exact hws)

public theorem flush_watchHdrBounds_upd {h : FullHdr} (hb : WatchHdrBounds h)
    {wlen' wu' nb' : BitVec 64} (hwl : wlen'.toNat ≤ h.wcap.toNat) :
    WatchHdrBounds (collectFlushHdr h wlen' wu' nb') :=
  { max_vars_lt := hb.max_vars_lt
    wcap_lt := hb.wcap_lt
    cur_vars_le := hb.cur_vars_le
    wlen_le := hwl }

public theorem flush_defrag_vs_eq (vs : ArrVals)
    (fl wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)) :
    let vs0 := (((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort
    ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      (((vs.set .flags fl).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' := by
  cases vs; rfl

/-! ## 1b. Shared Binary-Deletion + `FL_ELIM_C` Marking AST & WP Proof -/

public noncomputable abbrev fbOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public noncomputable abbrev fbOp2 {t u : Ty} (c : OpCode [t, t] [u])
    (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

/-- AST for `if ((l >> 1) < cv && (vals[l] == (i8)0 || lvl[l >> 1] != 0u))` marking `FL_ELIM_C`. -/
public noncomputable abbrev fbMarkUnfixedLAst
    (l p_vals p_fl p_lvl cv : Val i64) (J : Cont []) :
    Expr Val Cont [] :=
  Expr.let_ (fbOp1 (.sext 32 64) (Arg.imm 1)) fun p_s1 =>
  Expr.let_ (fbOp2 (.lshr i64) (Arg.var l) (Arg.var p_s1.1)) fun p_v1 =>
  Expr.let_ (fbOp2 (.cmp .ult i64 .bool rfl) (Arg.var p_v1.1) (Arg.var cv)) fun p_lt =>
  Expr.jnz (Arg.var p_lt.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (fbOp1 (.sext 32 64) (Arg.imm 1)) fun p_s2 =>
        Expr.let_ (fbOp2 (.lshr i64) (Arg.var l) (Arg.var p_s2.1)) fun p_v2 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v2.1) (Arg.imm 4)) fun p_o1 =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o1.1)) fun p_fp1 =>
        Expr.let_ (fbOp1 (.sext 32 64) (Arg.imm 1)) fun p_s3 =>
        Expr.let_ (fbOp2 (.lshr i64) (Arg.var l) (Arg.var p_s3.1)) fun p_v3 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v3.1) (Arg.imm 4)) fun p_o2 =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o2.1)) fun p_fp2 =>
        Expr.load i32 (Arg.var p_fp2.1) fun ld_f =>
        Expr.let_ (fbOp2 (.or i32) (Arg.var ld_f) (Arg.imm 16)) fun p_fn =>
        Expr.store (t := i32) (Arg.var p_fn.1) (Arg.var p_fp1.1) (Expr.jump J ())) Blocks.nil)
      fun Jb =>
      Expr.let_ (fbOp2 (.add i64) (Arg.var p_vals) (Arg.var l)) fun p_vp =>
      Expr.load i8 (Arg.var p_vp.1) fun ld_v =>
      Expr.let_ (fbOp1 (.trunc 32 8) (Arg.imm 0)) fun p_z8 =>
      Expr.let_ (fbOp1 (.sext 8 32) (Arg.var ld_v)) fun p_v32 =>
      Expr.let_ (fbOp1 (.sext 8 32) (Arg.var p_z8.1)) fun p_z32 =>
      Expr.let_ (fbOp2 (.cmp .eq i32 .bool rfl) (Arg.var p_v32.1) (Arg.var p_z32.1)) fun p_veq =>
      Expr.jnz (Arg.var p_veq.1) (Expr.jump Jb.1 ())
        (Expr.let_ (fbOp1 (.sext 32 64) (Arg.imm 1)) fun p_s4 =>
        Expr.let_ (fbOp2 (.lshr i64) (Arg.var l) (Arg.var p_s4.1)) fun p_v4 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v4.1) (Arg.imm 4)) fun p_lo =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_lvl) (Arg.var p_lo.1)) fun p_lp =>
        Expr.load i32 (Arg.var p_lp.1) fun ld_lv =>
        Expr.let_ (fbOp2 (.cmp .ne i32 .bool rfl) (Arg.var ld_lv) (Arg.imm 0)) fun p_lne =>
        Expr.jnz (Arg.var p_lne.1) (Expr.jump Jb.1 ()) (Expr.jump J ())))
    (Expr.jump J ())

/-- AST for `if (((u64)ot >> 1) < cv && (vals[ot] == (i8)0 || lvl[ot >> 1] != 0u))`
marking `FL_ELIM_C`. -/
public noncomputable abbrev fbMarkUnfixedOtAst
    (ot : Val i32) (p_vals p_fl p_lvl cv : Val i64) (J : Cont []) :
    Expr Val Cont [] :=
  Expr.let_ (fbOp1 (.zext 32 64) (Arg.var ot)) fun p_o64 =>
  Expr.let_ (fbOp1 (.sext 32 64) (Arg.imm 1)) fun p_s1 =>
  Expr.let_ (fbOp2 (.lshr i64) (Arg.var p_o64.1) (Arg.var p_s1.1)) fun p_v1 =>
  Expr.let_ (fbOp2 (.cmp .ult i64 .bool rfl) (Arg.var p_v1.1) (Arg.var cv)) fun p_lt =>
  Expr.jnz (Arg.var p_lt.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (fbOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v2 =>
        Expr.let_ (fbOp1 (.zext 32 64) (Arg.var p_v2.1)) fun p_v2_64 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v2_64.1) (Arg.imm 4)) fun p_o1 =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o1.1)) fun p_fp1 =>
        Expr.let_ (fbOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v3 =>
        Expr.let_ (fbOp1 (.zext 32 64) (Arg.var p_v3.1)) fun p_v3_64 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v3_64.1) (Arg.imm 4)) fun p_o2 =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o2.1)) fun p_fp2 =>
        Expr.load i32 (Arg.var p_fp2.1) fun ld_f =>
        Expr.let_ (fbOp2 (.or i32) (Arg.var ld_f) (Arg.imm 16)) fun p_fn =>
        Expr.store (t := i32) (Arg.var p_fn.1) (Arg.var p_fp1.1) (Expr.jump J ())) Blocks.nil)
      fun Jb =>
      Expr.let_ (fbOp1 (.zext 32 64) (Arg.var ot)) fun p_vo =>
      Expr.let_ (fbOp2 (.add i64) (Arg.var p_vals) (Arg.var p_vo.1)) fun p_vp =>
      Expr.load i8 (Arg.var p_vp.1) fun ld_v =>
      Expr.let_ (fbOp1 (.trunc 32 8) (Arg.imm 0)) fun p_z8 =>
      Expr.let_ (fbOp1 (.sext 8 32) (Arg.var ld_v)) fun p_v32 =>
      Expr.let_ (fbOp1 (.sext 8 32) (Arg.var p_z8.1)) fun p_z32 =>
      Expr.let_ (fbOp2 (.cmp .eq i32 .bool rfl) (Arg.var p_v32.1) (Arg.var p_z32.1)) fun p_veq =>
      Expr.jnz (Arg.var p_veq.1) (Expr.jump Jb.1 ())
        (Expr.let_ (fbOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v4 =>
        Expr.let_ (fbOp1 (.zext 32 64) (Arg.var p_v4.1)) fun p_v4_64 =>
        Expr.let_ (fbOp2 (.mul i64) (Arg.var p_v4_64.1) (Arg.imm 4)) fun p_lo =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var p_lvl) (Arg.var p_lo.1)) fun p_lp =>
        Expr.load i32 (Arg.var p_lp.1) fun ld_lv =>
        Expr.let_ (fbOp2 (.cmp .ne i32 .bool rfl) (Arg.var ld_lv) (Arg.imm 0)) fun p_lne =>
        Expr.jnz (Arg.var p_lne.1) (Expr.jump Jb.1 ()) (Expr.jump J ())))
    (Expr.jump J ())

/-- AST for the binary-deletion body `if (l < (u64)ot) { dec num_binary; mark l; mark ot; }`. -/
public noncomputable abbrev fbDelBinAst
    (hp l : Val i64) (ot : Val i32) (p_vals p_fl p_lvl cv : Val i64)
    (J : Cont []) : Expr Val Cont [] :=
  Expr.let_ (fbOp1 (.zext 32 64) (Arg.var ot)) fun p_o =>
  Expr.let_ (fbOp2 (.cmp .ult i64 .bool rfl) (Arg.var l) (Arg.var p_o.1)) fun p_lt =>
  Expr.jnz (Arg.var p_lt.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
              fun J2 => fbMarkUnfixedOtAst ot p_vals p_fl p_lvl cv J2.1) Blocks.nil)
          fun J1 => fbMarkUnfixedLAst l p_vals p_fl p_lvl cv J1.1) Blocks.nil)
      fun Jnb =>
      Expr.let_ (fbOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_nb1 =>
      Expr.load i64 (Arg.var p_nb1.1) fun ld_nb1 =>
      Expr.let_ (fbOp2 (.cmp .ugt i64 .bool rfl) (Arg.var ld_nb1) (Arg.imm 0)) fun p_gt =>
      Expr.jnz (Arg.var p_gt.1)
        (Expr.let_ (fbOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_nb2 =>
        Expr.load i64 (Arg.var p_nb2.1) fun ld_nb2 =>
        Expr.let_ (fbOp2 (.sub i64) (Arg.var ld_nb2) (Arg.imm 1)) fun p_dec =>
        Expr.let_ (fbOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_nb3 =>
        Expr.store (t := i64) (Arg.var p_dec.1) (Arg.var p_nb3.1) (Expr.jump Jnb.1 ()))
        (Expr.jump Jnb.1 ()))
    (Expr.jump J ())

/-- WP proof for `fbDelBinAst` over `FlushMem`. -/
public theorem fb_del_bin_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp l : BitVec 64} {ot : BitVec 32} {h : FullHdr} {wu nb : BitVec 64}
    {vals : List (BitVec 8)} {lvl fl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (_hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hval : vals.length = 2 * h.max_vars.toNat)
    (hlvl : lvl.length = h.max_vars.toNat)
    (hfl : fl.length = h.max_vars.toNat)
    (hm : FlushMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hJ : ∀ nb' fl' m', fl'.length = h.max_vars.toNat →
      FlushMem hp h wu nb' vals lvl fl' wvec wstk wsort R m' → J () m') :
    wp Γ Q X (fbDelBinAst hp l ot h.values h.flags h.level h.cur_vars J) m := by
  let Rest := array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
    array (t := i32) h.wsort wsort ⋆ R
  have hm_c : (Eq (((h.set_wusable wu).set_num_binary nb).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.flags fl ⋆ Rest) m := by
    unfold FlushMem at hm; dsimp only [Rest]; fperm hm
  clear hm
  have hclose : ∀ nb' fl' m',
      (Eq (((h.set_wusable wu).set_num_binary nb').At hp) ⋆
        array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.flags fl' ⋆ Rest) m' →
      FlushMem hp h wu nb' vals lvl fl' wvec wstk wsort R m' := by
    intro nb' fl' m' hm'
    unfold FlushMem; dsimp only [Rest] at hm'; fperm hm'
  unfold fbDelBinAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m_nb => ∃ nb',
          (Eq (((h.set_wusable wu).set_num_binary nb').At hp) ⋆
            array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.flags fl ⋆ Rest) m_nb) ?_ ?_
        · rintro _ m_nb ⟨nb', hm_nb⟩
          rw [Blocks.get_here]
          refine wp_join0 (fun m1 => ∃ fl1, fl1.length = h.max_vars.toNat ∧
            (Eq (((h.set_wusable wu).set_num_binary nb').At hp) ⋆
              array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
              array (t := i32) h.flags fl1 ⋆ Rest) m1) ?_ ?_
          · rintro _ m1 ⟨fl1, hfl1, hm1⟩
            rw [Blocks.get_here]
            refine wp_join0 (fun m2 => ∃ fl2, fl2.length = h.max_vars.toNat ∧
              (Eq (((h.set_wusable wu).set_num_binary nb').At hp) ⋆
                array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                array (t := i32) h.flags fl2 ⋆ Rest) m2) ?_ ?_
            · rintro _ m2 ⟨fl2, hfl2, hm2⟩
              rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic => exact hJ nb' fl2 m2 hfl2 (hclose nb' fl2 m2 hm2)
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join0 (fun m_b => m_b = m1) ?_ ?_
                    · rintro _ m_b rfl
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨_, ?_, by fperm⟩
                          exact Eq.trans (by assumption) hfl1
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                        · ftactic => exact ⟨fl1, hfl1, hm1⟩
                · ftactic => exact ⟨fl1, hfl1, hm1⟩
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join0 (fun m_b => m_b = m_nb) ?_ ?_
                  · rintro _ m_b rfl
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨_, ?_, by fperm⟩
                        exact Eq.trans (by assumption) hfl
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
                      · ftactic => exact ⟨fl, hfl, hm_nb⟩
              · ftactic => exact ⟨fl, hfl, hm_nb⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hm_s; dsimp only [FullHdr.set_num_binary] at hm_s ⊢
                exact ⟨nb - 1#64, by fperm hm_s⟩
            · ftactic => exact ⟨nb, hm_c⟩
    · ftactic => exact hJ nb fl m hfl (hclose nb fl m hm_c)

/-! ## 2. `watchOff`, `watchSize` & `WatchStackLayout` Helpers -/

public theorem fb_watchOff_set_size_other {wvec : List (BitVec 32)} {l j : Nat}
    (_hne : j ≠ l) (v : BitVec 32) :
    watchOff (wvec.set (2 * l + 1) v) j = watchOff wvec j := by
  unfold watchOff; rw [List.getElem?_set_ne (by omega)]

public theorem fb_watchSize_set_size_other {wvec : List (BitVec 32)} {l j : Nat}
    (hne : j ≠ l) (v : BitVec 32) :
    watchSize (wvec.set (2 * l + 1) v) j = watchSize wvec j := by
  unfold watchSize; rw [List.getElem?_set_ne (by omega)]

public theorem fb_watchOff_set_size_self {wvec : List (BitVec 32)} {l : Nat} (v : BitVec 32) :
    watchOff (wvec.set (2 * l + 1) v) l = watchOff wvec l := by
  unfold watchOff; rw [List.getElem?_set_ne (by omega)]

public theorem fb_watchSize_set_size_self {wvec : List (BitVec 32)} {l : Nat}
    (hl : 2 * l + 1 < wvec.length) (v : BitVec 32) :
    watchSize (wvec.set (2 * l + 1) v) l = v.toNat := by
  unfold watchSize; rw [List.getElem?_set_self hl, Option.getD_some]

private theorem fb_watchOff_set_off_self {wvec : List (BitVec 32)} {l : Nat}
    (hl : 2 * l < wvec.length) (v : BitVec 32) :
    watchOff (wvec.set (2 * l) v) l = v.toNat := by
  unfold watchOff; rw [List.getElem?_set_self hl, Option.getD_some]

private theorem fb_watchOff_set_off_other {wvec : List (BitVec 32)} {l j : Nat}
    (hne : j ≠ l) (v : BitVec 32) :
    watchOff (wvec.set (2 * l) v) j = watchOff wvec j := by
  unfold watchOff; rw [List.getElem?_set_ne (by omega)]

private theorem fb_watchSize_set_off {wvec : List (BitVec 32)} {l j : Nat} (v : BitVec 32) :
    watchSize (wvec.set (2 * l) v) j = watchSize wvec j := by
  unfold watchSize; rw [List.getElem?_set_ne (by omega)]

private theorem fb_watchStackLayout_shrink_slice {cv wlen l nsz : Nat}
    {wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hns : ∀ idx < nsz, wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    by_cases hj : j = l
    · subst hj; exact fb_watchOff_set_size_self _
    · exact fb_watchOff_set_size_other hj _
  have hsz_self : watchSize wvec' l = nsz := by
    rw [fb_watchSize_set_size_self h2l1]
    grind
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj =>
    fb_watchSize_set_size_other hj _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self]; have := hlay.bounds j hj; omega
    · rw [hsz_ne j hjl]; exact hlay.bounds j hj
  · intro j hj hpos; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hpos; exact hlay.pos_off j hj (by omega)
    · rw [hsz_ne j hjl] at hpos; exact hlay.pos_off j hj hpos
  · intro j1 j2 hj1 hj2 hne hp1 hp2
    rw [hoff_eq j1, hoff_eq j2]
    by_cases h1 : j1 = l
    · subst h1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne j2 (Ne.symm hne)] at hp2 ⊢
      rcases hlay.disjoint j1 j2 hj1 hj2 hne (by omega) hp2 with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr hd
    · by_cases h2 : j2 = l
      · subst h2; rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_self] at hp2 ⊢
        rcases hlay.disjoint j1 j2 hj1 hj2 hne hp1 (by omega) with hd | hd
        · exact Or.inl hd
        · exact Or.inr (by omega)
      · rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_ne j2 h2] at hp2 ⊢
        exact hlay.disjoint j1 j2 hj1 hj2 hne hp1 hp2
  · intro j hj idx hidx; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hidx; exact hns idx hidx
    · rw [hsz_ne j hjl] at hidx
      by_cases hszl : watchSize wvec l = 0
      · rw [hout (watchOff wvec j + idx) (by omega)]; exact hlay.no_sentinel j hj idx hidx
      · have := hlay.disjoint j l hj hl hjl (by omega) (by omega)
        rw [hout (watchOff wvec j + idx) (by omega)]; exact hlay.no_sentinel j hj idx hidx

private theorem fb_watchStackLayout_zero_off {cv wlen l : Nat}
    {wvec wstk : List (BitVec 32)} (hlay : WatchStackLayout cv wlen wvec wstk)
    (h2l : 2 * l < wvec.length) (hsz0 : watchSize wvec l = 0) :
    WatchStackLayout cv wlen (wvec.set (2 * l) 0#32) wstk := by
  let wvec' := wvec.set (2 * l) 0#32
  have hsz_eq : ∀ j, watchSize wvec' j = watchSize wvec j := fun j => fb_watchSize_set_off _
  have hoff_l : watchOff wvec' l = 0 := by rw [fb_watchOff_set_off_self h2l]; rfl
  have hoff_ne : ∀ j, j ≠ l → watchOff wvec' j = watchOff wvec j := fun j hj =>
    fb_watchOff_set_off_other hj _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hsz_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hoff_l, hsz0]; exact Nat.zero_le _
    · rw [hoff_ne j hjl]; exact hlay.bounds j hj
  · intro j hj hpos; rw [hsz_eq j] at hpos
    by_cases hjl : j = l
    · subst hjl; omega
    · rw [hoff_ne j hjl]; exact hlay.pos_off j hj hpos
  · intro j1 j2 hj1 hj2 hne hp1 hp2
    rw [hsz_eq j1] at hp1 ⊢; rw [hsz_eq j2] at hp2 ⊢
    by_cases h1 : j1 = l
    · subst h1; omega
    · by_cases h2 : j2 = l
      · subst h2; omega
      · rw [hoff_ne j1 h1, hoff_ne j2 h2]; exact hlay.disjoint j1 j2 hj1 hj2 hne hp1 hp2
  · intro j hj idx hidx; rw [hsz_eq j] at hidx
    by_cases hjl : j = l
    · subst hjl; omega
    · rw [hoff_ne j hjl]; exact hlay.no_sentinel j hj idx hidx

/-! ## 3. Mode-Indexed & Binary-Only Watch Slice Helpers -/

@[expose] public def ModeWatchSliceOk (dense : Bool) (F_cur : List (List Nat)) (cv al : Nat)
    (ar wstk : List (BitVec 32)) (lit p rem : Nat) : Prop :=
  if dense then DenseWatchSliceOk F_cur cv al ar wstk lit p rem
  else WatchSliceOk F_cur cv al ar wstk lit p rem

public theorem fb_modeWatchesInv_layout {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchStackLayout cv wl wvec wstk := by
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at h
  · exact h.layout
  · exact h.layout

public theorem fb_modeWatchesInv_slice {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) {l : Nat} (hl : l < 2 * cv) :
    ModeWatchSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk l
      (watchOff wvec l) (watchSize wvec l) := by
  by_cases hc : dm = 0#64 <;>
    simp only [ModeWatchesInv, ModeWatchSliceOk, hc, ne_eq, not_true_eq_false, decide_false,
      not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h.slices l hl
  · exact h.slices l hl

public theorem fb_modeWatchSliceOk_step {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hpos : 0 < rem) (hw0 : wstk[p]? = some w0) :
    ((w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      ModeWatchSliceOk dense F_cur cv al ar wstk lit (p + 1) (rem - 1)) ∧
    ((w0 &&& 0x80000000#32) = 0#32 →
      2 ≤ rem ∧ ∃ cr, wstk[p + 1]? = some cr ∧ (dense = true → 3 ≤ w0.toNat) ∧
        cr.toNat < 0x80000000 ∧ cr.toNat ∈ arenaClauseRefs ar al ∧
        ModeWatchSliceOk dense F_cur cv al ar wstk lit (p + 2) (rem - 2)) := by
  cases dense <;> simp only [ModeWatchSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · cases h with
    | empty => omega
    | bin hp hf hne hlt hent hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun _ => ⟨hne, hlt, hent, by simpa using hrest⟩, fun h0 => absurd h0 hf⟩
    | large hp hp1 hf hlt href hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun hne => absurd hf hne,
        fun _ => ⟨by omega, _, hp1, fun hc => False.elim hc, hlt, href, by simpa using hrest⟩⟩
  · cases h with
    | empty => omega
    | bin hp hf hne hlt hent hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun _ => ⟨hne, hlt, hent, by simpa using hrest⟩, fun h0 => absurd h0 hf⟩
    | occ hp hp1 hf hsz hlt href hrest =>
      rw [hp] at hw0; cases hw0
      exact ⟨fun hne => absurd hf hne,
        fun _ => ⟨by omega, _, hp1, fun _ => hsz, hlt, href, by simpa using hrest⟩⟩

public theorem fb_watchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @large p rem w0 cref hp hp1 hf hlt href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hlt href
      (ih (p' := p' + 2) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem fb_denseWatchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @occ p rem w0 cref hp hp1 hf hsz hlt href _ ih =>
    exact .occ (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hsz hlt href
      (ih (p' := p' + 2) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem fb_watchSliceLtOk_relocate {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk keep F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @large p rem w0 cref hp hp1 hf hlt hkp href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hlt hkp href
      (ih (p' := p' + 2) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem fb_watchSliceLtOk_append_bin {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceLtOk keep F_cur cv al ar wstk lit p (n + 1) := by
  induction h with
  | empty => exact .bin (by simpa using hp) hf hne hlt hent .empty
  | @bin q r w1 hq hf1 hne1 hlt1 hent1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using
      WatchSliceLtOk.bin hq hf1 hne1 hlt1 hent1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hp))
  | @large q r w1 cr hq hq1 hf1 hlt1 hkp1 href1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 2 r] using
      WatchSliceLtOk.large hq hq1 hf1 hlt1 hkp1 href1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 2 r] using hp))

public theorem fb_watchSliceLtOk_append_large {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n : Nat} {w0 cr : BitVec 32}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p n)
    (hp0 : wstk[p + n]? = some w0) (hp1 : wstk[p + n + 1]? = some cr)
    (hlg : (w0 &&& 0x80000000#32) = 0#32) (hlt : cr.toNat < 0x80000000)
    (hkp : cr.toNat < keep) (href : cr.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceLtOk keep F_cur cv al ar wstk lit p (n + 2) := by
  induction h with
  | empty => exact .large (by simpa using hp0) (by simpa using hp1) hlg hlt hkp href .empty
  | @bin q r w1 hq hf1 hne1 hlt1 hent1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using
      WatchSliceLtOk.bin hq hf1 hne1 hlt1 hent1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hp0)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hp1))
  | @large q r w1 cr1 hq hq1 hf1 hlt1 hkp1 href1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 2 r] using
      WatchSliceLtOk.large hq hq1 hf1 hlt1 hkp1 href1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 2 r] using hp0)
          (by simpa [Nat.add_assoc, Nat.add_comm 2 r] using hp1))

private theorem fb_watchSliceLtOk_to_watchSliceOk {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large hp hp1 hf hlt _ href _ ih => exact .large hp hp1 hf hlt href ih

private theorem fb_watchSliceLtOk_to_binOnly {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk 0 F_cur cv al ar wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large _ _ _ _ hlt0 => omega

public theorem fb_binOnlyWatchSliceOk_relocate {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))

public theorem fb_binOnlyWatchSliceOk_append_bin {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p n : Nat} {w0 : BitVec 32}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p n)
    (hp : wstk[p + n]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchSliceOk F_cur cv wstk lit p (n + 1) := by
  induction h with
  | empty => exact .bin (by simpa using hp) hf hne hlt hent .empty
  | @bin q r w1 hq hf1 hne1 hlt1 hent1 _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using
      BinOnlyWatchSliceOk.bin hq hf1 hne1 hlt1 hent1
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hp))

private theorem fb_binOnlyWatchSliceOk_to_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

private theorem fb_binOnlyWatchSliceOk_to_dense {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

private theorem fb_binOnlyWatchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hk; cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem fb_watchSliceLtOk_ne_sentinel {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hk; cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | @large p rem w0 cr hp hp1 hnb hlt _ _ _ ih =>
    intro idx hk; match idx with
    | 0 =>
      simpa [hp] using fun heq => by rw [heq] at hnb; revert hnb; decide
    | 1 =>
      simpa [hp1] using fun (heq : cr = 0xFFFFFFFF#32) => by rw [heq] at hlt; revert hlt; decide
    | k + 2 =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ## 4. Outer-Loop Step & Exit Helpers (`range` & `impl`) -/

private theorem fb_modeWatchesInv_shrink_slice {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk wstk' : List (BitVec 32)}
    {l nsz : Nat}
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hns : ∀ idx < nsz, wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32)
    (hslice : ModeWatchSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk' l
      (watchOff wvec l) nsz) :
    ModeWatchesInv F_cur cv al wl dm ar
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hlay' := fb_watchStackLayout_shrink_slice (fb_modeWatchesInv_layout hm) hl h2l1 hnsz
    hnsz32 hout hns
  have hoff_self : watchOff wvec' l = watchOff wvec l := fb_watchOff_set_size_self _
  have hsz_self : watchSize wvec' l = nsz := by
    rw [fb_watchSize_set_size_self h2l1]; grind
  have hother : ∀ j < 2 * cv, j ≠ l →
      watchOff wvec' j = watchOff wvec j ∧
      watchSize wvec' j = watchSize wvec j ∧
      ∀ k < watchSize wvec j,
        wstk'[watchOff wvec j + k]? = wstk[watchOff wvec j + k]? := by
    intro j hj hjl
    refine ⟨fb_watchOff_set_size_other hjl _, fb_watchSize_set_size_other hjl _, fun k hk => ?_⟩
    by_cases hsz0 : watchSize wvec l = 0
    · exact hout _ (by omega)
    · have := (fb_modeWatchesInv_layout hm).disjoint j l hj hl hjl (by omega) (by omega)
      exact hout _ (by omega)
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, ModeWatchSliceOk, hdm, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte] at hm hslice ⊢
    refine ⟨hlay', fun j hj => ?_⟩
    by_cases hjl : j = l
    · subst hjl; rw [hoff_self, hsz_self]; exact hslice
    · obtain ⟨ho, hs, hw⟩ := hother j hj hjl; rw [ho, hs]
      exact fb_watchSliceOk_relocate hw (hm.slices j hj)
  · simp only [ModeWatchesInv, ModeWatchSliceOk, hdm, decide_eq_true hdm, ↓reduceIte] at hm hslice ⊢
    refine ⟨hlay', fun j hj => ?_⟩
    by_cases hjl : j = l
    · subst hjl; rw [hoff_self, hsz_self]; exact hslice
    · obtain ⟨ho, hs, hw⟩ := hother j hj hjl; rw [ho, hs]
      exact fb_denseWatchSliceOk_relocate hw (hm.slices j hj)

public theorem fb_range_step_keep_post {F_cur : List (List Nat)} {cv al wl keep : Nat}
    {dm : BitVec 64} {ar wvec wstk wstk1 wstk2 : List (BitVec 32)}
    {l off sz q : Nat}
    (hdkp : 0 < keep → dm = 0#64)
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hlt : ∀ j < l, WatchSliceLtOk keep F_cur cv al ar wstk j (watchOff wvec j) (watchSize wvec j))
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hq_ge : off ≤ q) (hq_le : q ≤ off + sz) (hsz32 : q - off < 2 ^ 32)
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hpre1 : WatchSliceLtOk keep F_cur cv al ar wstk1 l off (q - off)) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
    ModeWatchesInv F_cur cv al wl dm ar wvec' wstk2 ∧
    ∀ j < l + 1,
      WatchSliceLtOk keep F_cur cv al ar wstk2 j (watchOff wvec' j) (watchSize wvec' j) := by
  intro wvec'
  have hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk2[idx]? = wstk[idx]? := by
    intro idx hi
    rw [← hoff, ← hsz] at hi
    rcases hi with hi | hi
    · exact (hout2 idx (Or.inl (by omega))).trans (hout1 idx (Or.inl hi))
    · exact (hout2 idx (Or.inr hi)).trans (hout1 idx (Or.inr hi))
  have hpre2 : WatchSliceLtOk keep F_cur cv al ar wstk2 l off (q - off) :=
    fb_watchSliceLtOk_relocate (fun k hk => hout2 (off + k) (Or.inl (by omega))) hpre1
  have hns : ∀ idx < q - off, wstk2[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hk; rw [← hoff]; exact fb_watchSliceLtOk_ne_sentinel hpre2 idx hk
  have hslice : ModeWatchSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk2 l
      (watchOff wvec l) (q - off) := by
    rw [← hoff]
    by_cases hdm : dm = 0#64
    · simp only [ModeWatchSliceOk, hdm, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact fb_watchSliceLtOk_to_watchSliceOk hpre2
    · by_cases hkz : keep = 0
      · simp only [ModeWatchSliceOk, decide_eq_true hdm, ↓reduceIte]
        exact fb_binOnlyWatchSliceOk_to_dense (fb_watchSliceLtOk_to_binOnly (hkz ▸ hpre2))
      · exact absurd (hdkp (Nat.pos_of_ne_zero hkz)) hdm
  have hm' := fb_modeWatchesInv_shrink_slice hm hl h2l1 (by rw [← hsz]; omega) hsz32 hout hns
    hslice
  refine ⟨hm', fun j hj => ?_⟩
  by_cases hjl : j = l
  · subst hjl
    rw [fb_watchOff_set_size_self, fb_watchSize_set_size_self h2l1]
    have hto : (BitVec.ofNat 32 (q - off)).toNat = q - off := by grind
    rw [hto, ← hoff]; exact hpre2
  · rw [fb_watchOff_set_size_other hjl, fb_watchSize_set_size_other hjl]
    by_cases hj0 : watchSize wvec j = 0
    · rw [hj0]; exact .empty
    · by_cases hl0 : sz = 0
      · exact fb_watchSliceLtOk_relocate (fun k _ =>
          hout (watchOff wvec j + k) (by rw [← hoff, ← hsz]; omega)) (hlt j (by omega))
      · have hd := (fb_modeWatchesInv_layout hm).disjoint j l (by omega) hl hjl
          (Nat.pos_of_ne_zero hj0) (by rw [← hsz]; omega)
        exact fb_watchSliceLtOk_relocate (fun k hk =>
          hout (watchOff wvec j + k) (by
            rcases hd with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))) (hlt j (by omega))

public theorem fb_range_defrag_post {F_cur : List (List Nat)} {cv al : Nat}
    {dm : BitVec 64} {ar wvec wstk wvec' wstk' : List (BitVec 32)} {wl' keep : Nat}
    (hdkp : 0 < keep → dm = 0#64)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hpres : ∀ l < 2 * cv,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hlt : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk l (watchOff wvec l) (watchSize wvec l)) :
    ModeWatchesInv F_cur cv al wl' dm ar wvec' wstk' ∧
    ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk' l (watchOff wvec' l) (watchSize wvec' l) := by
  have hlt' : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk' l (watchOff wvec' l) (watchSize wvec' l) := by
    intro l hl
    obtain ⟨hsz, hws⟩ := hpres l hl
    rw [hsz]
    exact fb_watchSliceLtOk_relocate hws (hlt l hl)
  refine ⟨?_, hlt'⟩
  by_cases hdm : dm = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte]
    exact ⟨hlay', fun l hl => fb_watchSliceLtOk_to_watchSliceOk (hlt' l hl)⟩
  · by_cases hkz : keep = 0
    · simp only [ModeWatchesInv, hdm, ↓reduceIte]
      exact ⟨hlay', fun l hl =>
        fb_binOnlyWatchSliceOk_to_dense (fb_watchSliceLtOk_to_binOnly (hkz ▸ hlt' l hl))⟩
    · exact absurd (hdkp (Nat.pos_of_ne_zero hkz)) hdm

public theorem fb_impl_zero_off_post {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)} {l : Nat}
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hbin : ∀ j < l, BinOnlyWatchSliceOk F_cur cv wstk j (watchOff wvec j) (watchSize wvec j))
    (hl : l < 2 * cv) (h2l : 2 * l < wvec.length) (hsz0 : watchSize wvec l = 0) :
    let wvec' := wvec.set (2 * l) 0#32
    ModeWatchesInv F_cur cv al wl dm ar wvec' wstk ∧
    ∀ j < l + 1, BinOnlyWatchSliceOk F_cur cv wstk j (watchOff wvec' j) (watchSize wvec' j) := by
  intro wvec'
  have hlay' := fb_watchStackLayout_zero_off (fb_modeWatchesInv_layout hm) h2l hsz0
  have hsz_eq : ∀ j, watchSize wvec' j = watchSize wvec j := fun j => fb_watchSize_set_off _
  have hoff_ne : ∀ j, j ≠ l → watchOff wvec' j = watchOff wvec j := fun j hj =>
    fb_watchOff_set_off_other hj _
  have hm' : ModeWatchesInv F_cur cv al wl dm ar wvec' wstk := by
    by_cases hdm : dm = 0#64
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
      refine ⟨hlay', fun j hj => ?_⟩
      rw [hsz_eq j]
      by_cases hjl : j = l
      · subst hjl; rw [hsz0]; exact .empty
      · rw [hoff_ne j hjl]; exact hm.slices j hj
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
      refine ⟨hlay', fun j hj => ?_⟩
      rw [hsz_eq j]
      by_cases hjl : j = l
      · subst hjl; rw [hsz0]; exact .empty
      · rw [hoff_ne j hjl]; exact hm.slices j hj
  refine ⟨hm', fun j hj => ?_⟩
  rw [hsz_eq j]
  by_cases hjl : j = l
  · subst hjl; rw [hsz0]; exact .empty
  · rw [hoff_ne j hjl]; exact hbin j (by omega)

public theorem fb_impl_step_keep_post {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk wstk1 wstk2 : List (BitVec 32)}
    {l off sz q : Nat}
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hbin : ∀ j < l, BinOnlyWatchSliceOk F_cur cv wstk j (watchOff wvec j) (watchSize wvec j))
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hq_ge : off ≤ q) (hq_le : q ≤ off + sz) (hsz32 : q - off < 2 ^ 32)
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hpre1 : BinOnlyWatchSliceOk F_cur cv wstk1 l off (q - off)) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
    ModeWatchesInv F_cur cv al wl dm ar wvec' wstk2 ∧
    ∀ j < l + 1,
      BinOnlyWatchSliceOk F_cur cv wstk2 j (watchOff wvec' j) (watchSize wvec' j) := by
  intro wvec'
  have hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk2[idx]? = wstk[idx]? := by
    intro idx hi
    rw [← hoff, ← hsz] at hi
    rcases hi with hi | hi
    · exact (hout2 idx (Or.inl (by omega))).trans (hout1 idx (Or.inl hi))
    · exact (hout2 idx (Or.inr hi)).trans (hout1 idx (Or.inr hi))
  have hpre2 : BinOnlyWatchSliceOk F_cur cv wstk2 l off (q - off) :=
    fb_binOnlyWatchSliceOk_relocate (fun k hk => hout2 (off + k) (Or.inl (by omega))) hpre1
  have hns : ∀ idx < q - off, wstk2[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hk; rw [← hoff]; exact fb_binOnlyWatchSliceOk_ne_sentinel hpre2 idx hk
  have hslice : ModeWatchSliceOk (decide (dm ≠ 0#64)) F_cur cv al ar wstk2 l
      (watchOff wvec l) (q - off) := by
    rw [← hoff]
    by_cases hdm : dm = 0#64
    · simp only [ModeWatchSliceOk, hdm, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact fb_binOnlyWatchSliceOk_to_watch hpre2
    · simp only [ModeWatchSliceOk, decide_eq_true hdm, ↓reduceIte]
      exact fb_binOnlyWatchSliceOk_to_dense hpre2
  have hm' := fb_modeWatchesInv_shrink_slice hm hl h2l1 (by rw [← hsz]; omega) hsz32 hout hns
    hslice
  refine ⟨hm', fun j hj => ?_⟩
  by_cases hjl : j = l
  · subst hjl
    rw [fb_watchOff_set_size_self, fb_watchSize_set_size_self h2l1]
    have hto : (BitVec.ofNat 32 (q - off)).toNat = q - off := by grind
    rw [hto, ← hoff]; exact hpre2
  · rw [fb_watchOff_set_size_other hjl, fb_watchSize_set_size_other hjl]
    by_cases hj0 : watchSize wvec j = 0
    · rw [hj0]; exact .empty
    · by_cases hl0 : sz = 0
      · exact fb_binOnlyWatchSliceOk_relocate (fun k _ =>
          hout (watchOff wvec j + k) (by rw [← hoff, ← hsz]; omega)) (hbin j (by omega))
      · have hd := (fb_modeWatchesInv_layout hm).disjoint j l (by omega) hl hjl
          (Nat.pos_of_ne_zero hj0) (by rw [← hsz]; omega)
        exact fb_binOnlyWatchSliceOk_relocate (fun k hk =>
          hout (watchOff wvec j + k) (by
            rcases hd with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))) (hbin j (by omega))

public theorem fb_impl_defrag_post {F_cur : List (List Nat)} {cv wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)}
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hpres : ∀ l < 2 * cv,
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hbin : ∀ l < 2 * cv,
      BinOnlyWatchSliceOk F_cur cv wstk l (watchOff wvec l) (watchSize wvec l)) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  refine ⟨hlay', fun l hl => ?_⟩
  obtain ⟨hsz, hws⟩ := hpres l hl
  rw [hsz]
  exact fb_binOnlyWatchSliceOk_relocate hws (hbin l hl)

/-! ## 5. `arenaWatchLargePairs` & `arenaWatchLargePairsOk` Sublist Helpers -/

public theorem fb_wlp_step {w : List (BitVec 32)} {p r : Nat} :
    Arena.arenaWatchLargePairs w p (r + 1) =
      if (w[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match r with
        | 0 => []
        | r' + 1 => (w[p]?.getD 0#32, w[p + 1]?.getD 0#32) ::
            Arena.arenaWatchLargePairs w (p + 2) r'
      else Arena.arenaWatchLargePairs w (p + 1) r := by
  cases r <;> rfl

public theorem fb_wlp_congr {w1 w2 : List (BitVec 32)} :
    ∀ {r p1 p2 : Nat}, (∀ k < r, w1[p1 + k]? = w2[p2 + k]?) →
      Arena.arenaWatchLargePairs w1 p1 r = Arena.arenaWatchLargePairs w2 p2 r
  | 0, _, _, _ => rfl
  | r + 1, p1, p2, hw => by
    have h0 : w1[p1]?.getD 0#32 = w2[p2]?.getD 0#32 := by
      simpa using congrArg (Option.getD · 0#32) (hw 0 (by omega))
    rw [fb_wlp_step, fb_wlp_step, h0]
    split
    · cases r with
      | zero => rfl
      | succ r' =>
        have h1 : w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 :=
          congrArg (Option.getD · 0#32) (hw 1 (by omega))
        rw [h1]
        dsimp only; congr 1
        exact fb_wlp_congr (r := r') (p1 := p1 + 2) (p2 := p2 + 2) fun k hk => by
          rw [Nat.add_assoc p1, Nat.add_assoc p2]
          exact hw (2 + k) (by omega)
    · exact fb_wlp_congr (r := r) (p1 := p1 + 1) (p2 := p2 + 1) fun k hk => by
        rw [Nat.add_assoc p1, Nat.add_assoc p2]
        exact hw (1 + k) (by omega)

public theorem fb_wlp_append_bin {keep : Nat} {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceLtOk keep F cv al ar wstk lit p rem) (hw0 : wstk'[p' + rem]? = some w0)
    (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) :
    Arena.arenaWatchLargePairs wstk' p' (rem + 1) = Arena.arenaWatchLargePairs wstk p rem := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; simp [Arena.arenaWatchLargePairs, hw0, hfl]
  | @bin p rem' w hp hf _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp; simp only [Nat.add_zero] at h0
    rw [fb_wlp_step (w := wstk') (p := p') (r := rem' + 1),
      fb_wlp_step (w := wstk) (p := p) (r := rem')]
    simp only [h0, hp, Option.getD_some, hf, ↓reduceIte]
    exact ih (p' := p' + 1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
  | @large p rem' w cr hp1 hp2 hfl2 _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp1; simp only [Nat.add_zero] at h0
    have h1 : wstk'[p' + 1]? = some cr := (hw 1 (by omega)).trans hp2
    rw [show rem' + 2 + 1 = (rem' + 2) + 1 by omega,
      fb_wlp_step (w := wstk') (p := p') (r := rem' + 2),
      show rem' + 2 = (rem' + 1) + 1 by omega,
      fb_wlp_step (w := wstk) (p := p) (r := rem' + 1)]
    simp only [h0, h1, hp1, hp2, Option.getD_some, hfl2, ↓reduceIte]; congr 1
    exact ih (p' := p' + 2) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
      (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])

public theorem fb_wlp_append_large {keep : Nat} {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cr : BitVec 32}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceLtOk keep F cv al ar wstk lit p rem) (hw0 : wstk'[p' + rem]? = some w0)
    (hcr : wstk'[p' + rem + 1]? = some cr) (hfl : (w0 &&& 0x80000000#32) = 0#32) :
    Arena.arenaWatchLargePairs wstk' p' (rem + 2) =
      Arena.arenaWatchLargePairs wstk p rem ++ [(w0, cr)] := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; simp [Arena.arenaWatchLargePairs, hw0, hcr, hfl]
  | @bin p rem' w hp hf _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp; simp only [Nat.add_zero] at h0
    rw [show rem' + 1 + 2 = (rem' + 2) + 1 by omega,
      fb_wlp_step (w := wstk') (p := p') (r := rem' + 2),
      fb_wlp_step (w := wstk) (p := p) (r := rem')]
    simp only [h0, hp, Option.getD_some, hf, ↓reduceIte]
    exact ih (p' := p' + 1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
      (by rwa [show p' + 1 + rem' + 1 = p' + (rem' + 1) + 1 by omega])
  | @large p rem' w cr' hp1 hp2 hfl2 _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp1; simp only [Nat.add_zero] at h0
    have h1 : wstk'[p' + 1]? = some cr' := (hw 1 (by omega)).trans hp2
    rw [show rem' + 2 + 2 = (rem' + 3) + 1 by omega,
      fb_wlp_step (w := wstk') (p := p') (r := rem' + 3),
      show rem' + 2 = (rem' + 1) + 1 by omega,
      fb_wlp_step (w := wstk) (p := p) (r := rem' + 1)]
    simp only [h0, h1, hp1, hp2, Option.getD_some, hfl2, ↓reduceIte, List.cons_append,
      List.cons.injEq, true_and]
    exact ih (p' := p' + 2) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
      (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])
      (by rwa [show p' + 2 + rem' + 1 = p' + (rem' + 2) + 1 by omega])

public theorem fb_wlp_nil_of_zero {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk 0 F cv al ar wstk lit p rem) :
    Arena.arenaWatchLargePairs wstk p rem = [] := by
  induction h with
  | empty => rfl
  | bin hp hf _ _ _ _ ih => rw [fb_wlp_step]; simp [hp, hf, ih]
  | large _ _ _ _ hk => omega

public theorem fb_watchLargePairsOk_sublist {refs : List Nat} {ar : List (BitVec 32)}
    {oom : BitVec 64} {cv l : Nat} {ps ps' : List (BitVec 32 × BitVec 32)}
    (hsub : ps'.Sublist ps) (hok : Arena.arenaWatchLargePairsOk refs ar oom cv l ps) :
    Arena.arenaWatchLargePairsOk refs ar oom cv l ps' :=
  ⟨hok.1.sublist (hsub.map _), fun pr hp => hok.2 pr (hsub.mem hp)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
