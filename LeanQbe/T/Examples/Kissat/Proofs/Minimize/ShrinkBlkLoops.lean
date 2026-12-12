/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_lower_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkHelpers
import LeanQbe.T.Examples.Kissat.Src.Minimize
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Factored Sub-Expression WP Proofs for `kissat_shrink_block` (`Proofs.Minimize.ShrinkBlkLoops`)

Proves `shrink_after_wp`, `shrink_cl_check_wp`, `shrink_cl_bin_wp`, `shrink_cl_loop_wp`, and
`shrink_jreason_after_wp` using FrameCalc (`sym => fsteps`, `fsteps_nogrp`).
(`0` `Proof.*` imports, `0` `public section`.)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Src.Minimize

private theorem sb_bv64_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem sb_bv64_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := sb_bv64_add (b := 1#64) h

private theorem sb_bv64_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  change (a - 1#64).toNat = a.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ a.toNat; exact h))]; rfl

private theorem sb_bv64_mul4_div4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat / 4 = a.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h, Nat.mul_div_right _ (by decide : 0 < 4)]

c0_subexpr! shrinkReasonSub from kissat_shrink_block_body at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_load]
c0_subexpr! shrinkClBinSub from shrinkReasonSub at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
private c0_subexpr! shrinkClCheckSub from shrinkClBinSub at
  [to_group, entry]
c0_subexpr! shrinkClLoopSub from shrinkReasonSub at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0]

/-! ## 1. BitVec / C0 Helpers -/

private theorem bv8_and8_eq0_c0 {a : BitVec 8}
    (h : ((a.setWidth 32 &&& (8#8).setWidth 32) == (0#8).setWidth 32) = true) :
    (a &&& 8#8) = 0#8 := by
  revert a h; decide

private theorem bv8_and8_ne0_c0 {a : BitVec 8}
    (h : ((a.setWidth 32 &&& (8#8).setWidth 32) == (0#8).setWidth 32) = false) :
    (a &&& 8#8) ≠ 0#8 := by
  revert a h; decide

private theorem bv8_and247_c0' (a : BitVec 8) :
    BitVec.truncate 8 (a.setWidth 32 &&& (BitVec.truncate 8 (247 : BitVec 32)).setWidth 32) =
      a &&& 0xF7#8 := by
  revert a; decide

private theorem bv8_or8_c0' (a : BitVec 8) :
    BitVec.truncate 8 (a.setWidth 32 ||| (BitVec.truncate 8 (8 : BitVec 32)).setWidth 32) =
      a ||| 8#8 := by
  revert a; decide

private theorem list_set_eq {α : Type} {xs : List α} {i j : Nat} {v w : α}
    (hij : i = j) (hvw : v = w) : xs.set i v = xs.set j w := by
  subst hij; subst hvw; rfl

private theorem bv8_and247_sw (a : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 247#32)) =
      a &&& 0xF7#8 := by
  revert a; decide

private theorem sb_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem sb_mrk_clear8_eq {mrk : List (BitVec 8)} {sstk : List (BitVec 32)}
    {i4 i : Nat} (h4 : i4 = i) (hi4 : i4 < sstk.length) (hi : i < sstk.length)
    (hmrk : ((sstk[i4]'hi4).setWidth 64).toNat < mrk.length) :
    mrk.set ((sstk[i4]'hi4).setWidth 64).toNat
      (BitVec.setWidth 8
        (BitVec.setWidth 32 (mrk[((sstk[i4]'hi4).setWidth 64).toNat]'hmrk) &&&
         BitVec.setWidth 32 (BitVec.setWidth 8 247#32))) =
    mrk.set (sstk[i]'hi).toNat (mrk[(sstk[i]'hi).toNat]?.getD 0#8 &&& 0xF7#8) := by
  subst h4
  have hidx : ((sstk[i4]'hi4).setWidth 64).toNat = (sstk[i4]'hi).toNat :=
    sb_zext64_toNat _
  rw [bv8_and247_sw]
  refine list_set_eq hidx ?_
  have hmrk' : (sstk[i4]'hi).toNat < mrk.length := hidx ▸ hmrk
  rw [List.getElem?_eq_getElem hmrk', Option.getD_some]
  congr 1

private theorem minDfsHdr_mark (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).mark = h.mark := by cases h; rfl
private theorem minDfsHdr_level (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).level = h.level := by cases h; rfl
private theorem minDfsHdr_reason (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).reason = h.reason := by cases h; rfl
private theorem minDfsHdr_trail (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).trail = h.trail := by cases h; rfl
private theorem minDfsHdr_sstk (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).shrink_stk = h.shrink_stk := by cases h; rfl
private theorem minDfsHdr_arena (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).arena = h.arena := by cases h; rfl
private theorem minDfsHdr_wsort (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).wsort = h.wsort := by cases h; rfl
private theorem minDfsHdr_mclr (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).min_clr = h.min_clr := by cases h; rfl
private theorem minDfsHdr_tmp (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).tmp_lits = h.tmp_lits := by cases h; rfl
private theorem minDfsHdr_cv (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).cur_vars = h.cur_vars := by cases h; rfl
private theorem minDfsHdr_cl (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).cur_level = h.cur_level := by cases h; rfl
private theorem minDfsHdr_te (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).trail_end = h.trail_end := by cases h; rfl
private theorem minDfsHdr_al (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).arena_len = h.arena_len := by cases h; rfl
private theorem minDfsHdr_ws2 (h : FullHdr) (a b c : BitVec 64) :
    (minDfsHdrUpd h a b c).work_stk2 = h.work_stk2 := by cases h; rfl

private theorem minDfsHdr_trailInv {F_cur} {h : FullHdr} {vals} {lvl rsns trl ar}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (a b c : BitVec 64) :
    MinTrailInv F_cur (minDfsHdrUpd h a b c) vals lvl rsns trl ar :=
  { arena := by rw [minDfsHdr_cv, minDfsHdr_al]; exact htr.arena
    cur_level_le := by rw [minDfsHdr_cl, minDfsHdr_te]; exact htr.cur_level_le
    trail_lits_lt := by rw [minDfsHdr_te, minDfsHdr_cv]; exact htr.trail_lits_lt
    trail_vars_nodup := by rw [minDfsHdr_te]; exact htr.trail_vars_nodup
    vals_neg_iff := by rw [minDfsHdr_cv]; exact htr.vals_neg_iff
    trail_vals_true := by rw [minDfsHdr_te]; exact htr.trail_vals_true
    vals_pos_on_trail := by rw [minDfsHdr_cv, minDfsHdr_te]; exact htr.vals_pos_on_trail
    vals_lvl_le := by rw [minDfsHdr_cv, minDfsHdr_cl]; exact htr.vals_lvl_le
    vals_level0_sound := by rw [minDfsHdr_cv]; exact htr.vals_level0_sound
    reason_inv_below := by
      rw [minDfsHdr_te, minDfsHdr_cl, minDfsHdr_cv, minDfsHdr_al]; exact htr.reason_inv_below }

/-! ## 2. Factored Tail Expr & WP Proof (`if (failed || uip == 0xFFFFFFFFu) ...`) -/

public noncomputable abbrev shrinkBit8Core {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (pMark : V i64) (sv : V i32) (imm32 : BitVec 32) (op : OpCode [i32, i32] [i32])
    (k : Expr V C rs) : Expr V C rs :=
  .let_ (Op.mk (.zext 32 64) (.var sv, ())) fun pa_idx =>
  .let_ (Op.mk (.add i64) (.var pMark, .var pa_idx.fst, ())) fun pa_l =>
  .let_ (Op.mk (.zext 32 64) (.var sv, ())) fun pr_idx =>
  .let_ (Op.mk (.add i64) (.var pMark, .var pr_idx.fst, ())) fun pa_r =>
  .load i8 (.var pa_r.fst) fun ld =>
  .let_ (Op.mk (.trunc 32 8) (.imm imm32, ())) fun m8 =>
  .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun l32 =>
  .let_ (Op.mk (.zext 8 32) (.var m8.fst, ())) fun m32 =>
  .let_ (Op.mk op (.var l32.fst, .var m32.fst, ())) fun a32 =>
  .let_ (Op.mk (.trunc 32 8) (.var a32.fst, ())) fun a8 =>
  .store (.var a8.fst) (.var pa_l.fst) k

public noncomputable abbrev shrinkBit8ClearExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pMark : V i64) (sv : V i32) (k : Expr V C rs) : Expr V C rs :=
  shrinkBit8Core pMark sv 247 (.and i32) k

public noncomputable abbrev shrinkBit8SetExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pMark : V i64) (sv : V i32) (k : Expr V C rs) : Expr V C rs :=
  shrinkBit8Core pMark sv 8 (.or i32) k

public noncomputable abbrev shrinkAfterExpr {V : Ty → Type} {C : List Ty → Type}
    (h pTmp pMark pShrinkStk beg end_b slen : V i64) (failed : V .bool) (uip : V i32) :
    Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let failBody : Expr V C [.bool] :=
    .group (sig := [[i64]]) (fun Ls => .cons (fun i =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen, ())) fun cmp =>
      .jnz (.var cmp.fst)
        (.let_ (op64 (.mul i64) (.var i.fst) (.imm 4)) fun off =>
         .let_ (op64 (.add i64) (.var pShrinkStk) (.var off.fst)) fun addr =>
         .load i32 (.var addr.fst) fun sv =>
         shrinkBit8ClearExpr pMark sv
           (.let_ (op64 (.add i64) (.var i.fst) (.imm 1)) fun i1 =>
            .jump Ls.fst (.var i1.fst, ())))
        (.ret (.imm false, ()))) .nil)
      (fun Ls => .jump Ls.fst (.imm 0, ()))
  let succBody : Expr V C [.bool] :=
    .group (sig := [[i64]]) (fun Lk => .cons (fun k =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var k.fst, .var end_b, ())) fun cmp =>
      .jnz (.var cmp.fst)
        (.let_ (op64 (.mul i64) (.var k.fst) (.imm 4)) fun off =>
         .let_ (op64 (.add i64) (.var pTmp) (.var off.fst)) fun addr =>
         .store (@Arg.imm V i32 (4294967295 : BitVec 32)) (.var addr.fst)
           (.let_ (op64 (.add i64) (.var k.fst) (.imm 1)) fun k1 =>
            .jump Lk.fst (.var k1.fst, ())))
        (.let_ (op64 (.mul i64) (.var beg) (.imm 4)) fun boff =>
         .let_ (op64 (.add i64) (.var pTmp) (.var boff.fst)) fun baddr =>
         .let_ (Op.mk (.xor i32) (.var uip, .imm 1, ())) fun xlit =>
         .store (.var xlit.fst) (.var baddr.fst)
           (.group (sig := [[i64]]) (fun Li => .cons (fun i =>
             .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen, ())) fun cmpi =>
             .jnz (.var cmpi.fst)
               (.let_ (op64 (.mul i64) (.var i.fst) (.imm 4)) fun offi =>
                .let_ (op64 (.add i64) (.var pShrinkStk) (.var offi.fst)) fun addri =>
                .load i32 (.var addri.fst) fun sv =>
                shrinkBit8ClearExpr pMark sv
                  (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
                   .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
                     (.var h, .var sv, .var t2.fst, ()) fun _ =>
                   .let_ (op64 (.add i64) (.var i.fst) (.imm 1)) fun i1 =>
                   .jump Li.fst (.var i1.fst, ())))
               (.ret (.imm true, ()))) .nil)
             (fun Li => .jump Li.fst (.imm 0, ()))))) .nil)
      (fun Lk => .jump Lk.fst (.var beg, ()))
  .group (sig := [[]]) (fun _Jt => .cons (fun _ => failBody) .nil) fun Jt =>
    .jnz (.var failed) (.jump Jt.fst ())
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl)
          (.var uip, .imm (4294967295 : BitVec 32), ())) fun cmpu =>
       .jnz (.var cmpu.fst) (.jump Jt.fst ()) succBody)

private theorem shrink_after_fail_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64} {keepLen slen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (_hbeg_end : beg.toNat < end_b.toNat) (_hend_kl : end_b.toNat ≤ keepLen)
    (_hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hm : (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Ls => .cons (fun i =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen_bv, ())) fun cmp =>
        .jnz (.var cmp.fst)
          (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun off =>
           .let_ (Op.mk (.add i64) (.var h.shrink_stk, .var off.fst, ())) fun addr =>
           .load i32 (.var addr.fst) fun sv =>
           shrinkBit8ClearExpr h.mark sv
             (.let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
              .jump Ls.fst (.var i1.fst, ())))
          (.ret (.imm false, ()))) .nil)
        (fun Ls => .jump Ls.fst (.imm 0, ()))) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have _ := htmp_len0
  refine wp_loop_group (ts := [i64]) (fun n (i_bv, ()) m_i =>
      n = slen - i_bv.toNat ∧ i_bv.toNat ≤ slen ∧
      ∃ mrk_i, ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
        mcl1 mcf1 slen keepLen ∧
        (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          ∃ j, i_bv.toNat ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) ∧
        (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr1 ⋆ R) m_i) ?_ ?_
  · rintro L n_i ⟨i_bv, ⟨⟩⟩ m_i hL ⟨rfl, hi_le, mrk_i, hb_i, hrem_i, hm_i⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i_bv.toNat < slen := by
            have : i_bv.toNat < slen_bv.toNat := by assumption
            omega
          have hsi_len : i_bv.toNat < sstk1.length := by
            have := hb_i.slen_le; rw [hb_i.sstk_len]; exact lt_of_lt_of_le (by omega)
              (le_trans hcv hsstk_len)
          obtain ⟨hsv_lt, hsv_arr, hb2, _, hrem2⟩ :=
            shrink_clear_step hbds htr hsstk_len hb_i hi_lt hrem_i
          let sv := sstk1[i_bv.toNat]'hsi_len
          have hi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 := by
            have := hb_i.slen_le; exact sb_bv64_add1 (by omega)
          have h4 : (i_bv * 4#64).toNat / 4 = i_bv.toNat := by
            have := hb_i.slen_le; exact sb_bv64_mul4_div4 (by omega)
          have h4_bd : (i_bv * 4#64).toNat / 4 < sstk1.length := by rw [h4]; exact hsi_len
          have hmrk_bd : ((sstk1[(i_bv * 4#64).toNat / 4]'h4_bd).setWidth 64).toNat <
              mrk_i.length := by simp only [sb_zext64_toNat, h4]; exact hsv_arr
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hL (slen - (i_bv + 1#64).toNat) (i_bv + 1#64, ()) _ (by rw [hi1]; omega)
                ⟨rfl, by rw [hi1]; omega, _, hb2, by rw [hi1]; exact hrem2, ?_⟩
              rw [← sb_mrk_clear8_eq h4 h4_bd hsi_len hmrk_bd]; framecalc
      · ftactic =>
          have hi_eq : i_bv.toNat = slen := by
            have : ¬ (i_bv.toNat < slen_bv.toNat) := by assumption
            omega
          subst hi_eq
          have hno8_f : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw => by
            by_cases hnz : (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8
            · exact hnz
            · obtain ⟨j, hj1, hj2, _⟩ := hrem_i w hw hnz; omega
          refine hQ false mrk_i tmp mclr1 sstk1 wsort1 mcl1 mcf1 ticks1 m_i
            ⟨rfl, hb_i.mrk_len, hb_i.mclr_len, hb_i.sstk_len, hb_i.wsort_len, hb_i.mcl_le,
              hb_i.min_inv, hb_i.mrk_above, hno8_f, hb_i.mono2, (fun _ => rfl),
              (fun _ _ _ => rfl), (fun _ _ => rfl), (fun k hk1 hk2 _ => hblk_lvl k hk1 hk2),
              (fun hnd _ => hnd), (fun hE => hE),
              (fun k hk hne => ⟨(hkeep k hk hne).1, (hkeep k hk hne).2.1,
                hb_i.mono2 _ (by have := (hkeep k hk hne).1; omega) (hkeep k hk hne).2.2⟩)⟩
            hm_i
  · intro L hL
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hL slen (0#64, ()) m ⟨by simp, Nat.zero_le _, mrk1, hb,
          fun w hw h8 => by
            obtain ⟨j, hj, hje⟩ := hb.bit8_sstk w hw h8; exact ⟨j, Nat.zero_le _, hj, hje⟩,
          hm⟩

private theorem shrink_after_succ_mark_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp tmp_f mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl uip : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64}
    {keepLen slen t_uip : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hstk1 : ShrinkStk8 mrk1 sstk1 slen)
    (huip_te : t_uip < h.trail_end.toNat) (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (huip_8 : (mrk1[uip.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk1 : ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat)
    (hres1 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      w = uip.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
        (trl[idx]?.getD 0#32).toNat / 2 = w ∧
        ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
          mrk1 idx)
    (htf_len : tmp_f.length = tmp.length)
    (htf_out : ∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) → tmp_f[k]? = tmp[k]?)
    (htf_tail : ∀ k, keepLen ≤ k → tmp_f[k]? = tmp[k]?)
    (htf_beg : tmp_f[beg.toNat]? = some (uip ^^^ 1#32))
    (htf_rest : ∀ k, beg.toNat < k → k < end_b.toNat → tmp_f[k]? = some 0xFFFFFFFF#32)
    (hm : (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp_f ⋆
      array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Li => .cons (fun i =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen_bv, ())) fun cmpi =>
        .jnz (.var cmpi.fst)
          (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun offi =>
           .let_ (Op.mk (.add i64) (.var h.shrink_stk, .var offi.fst, ())) fun addri =>
           .load i32 (.var addri.fst) fun sv =>
           shrinkBit8ClearExpr h.mark sv
             (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
              .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
                (.var hp, .var sv, .var t2.fst, ()) fun _ =>
              .let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
              .jump Li.fst (.var i1.fst, ())))
          (.ret (.imm true, ()))) .nil)
        (fun Li => .jump Li.fst (.imm 0, ()))) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 := by omega
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hb.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hmclr_cv : h.cur_vars.toNat ≤ mclr.length := le_trans hcv hbds.mclr_len
  have hsstk1_cv : h.cur_vars.toNat ≤ sstk1.length := by
    rw [hb.sstk_len]; exact le_trans hcv hsstk_len
  refine wp_loop_group (ts := [i64]) (fun n (i_bv, ()) m_i =>
      n = slen - i_bv.toNat ∧ i_bv.toNat ≤ slen ∧
      ∃ (mrk_i : List (BitVec 8)) (mclr_i : List (BitVec 32)) (mcl_i mcf_i : BitVec 64),
        mrk_i.length = mrk1.length ∧ mclr_i.length = mclr.length ∧
        mcl_i.toNat ≤ h.max_vars.toNat ∧
        (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 0xF1#8) = 0#8) ∧
        (mcf_i = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
          ∃ k < mcl_i.toNat, (mclr_i[k]?.getD 0#32).toNat = w) ∧
        (∀ w, h.cur_vars.toNat ≤ w → mrk_i[w]? = mrk1[w]?) ∧
        (∀ w < h.cur_vars.toNat,
          (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
        (∀ k < i_bv.toNat, (mrk_i[(sstk1[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
        (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          ∃ j, i_bv.toNat ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) ∧
        (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
          (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
        (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
        (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp_f ⋆
         array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i) ?_ ?_
  · rintro Li n_i ⟨i_bv, ⟨⟩⟩ m_i hLi ⟨rfl, hi_le, mrk_i, mclr_i, mcl_i, mcf_i, hmrki, hmclri,
        hmcli, hdom_i, hcov_i, hm_ab, hm2_i, hdone_2, hrem8, hnew2, h8orig, hm_i⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i_bv.toNat < slen := by
            have : i_bv.toNat < slen_bv.toNat := by assumption
            omega
          have hsi_len : i_bv.toNat < sstk1.length := by
            have := hb.slen_le; exact lt_of_lt_of_le (by omega) hsstk1_cv
          let sv := sstk1[i_bv.toNat]'hsi_len
          have hstep_all := shrink_succ_mark_step hcv32 hcv hmrk1_cv hmclr_cv hsstk1_cv
            hb.slen_le hb.sstk_lt hstk1 hi_lt hmrki hmclri hmcli hdom_i hcov_i hm_ab hm2_i
            hdone_2 hrem8 hnew2 h8orig (ticks1 := ticks1)
          obtain ⟨hsv_lt, hsv_arr, _, _, _, hmf_len, hcf_len, hml_le, hdomf, hcovf, hfab, hm2f,
            hdone2f, hrem8f, hnew2f, h8of⟩ := hstep_all
          have h4_s : (i_bv * 4#64).toNat / 4 = i_bv.toNat := by
            have := hb.slen_le; exact sb_bv64_mul4_div4 (by omega)
          have h4_bd : (i_bv * 4#64).toNat / 4 < sstk1.length := by rw [h4_s]; exact hsi_len
          have hmrk_bd : ((sstk1[(i_bv * 4#64).toNat / 4]'h4_bd).setWidth 64).toNat <
              mrk_i.length := by simp only [sb_zext64_toNat, h4_s]; exact hsv_arr
          let mrk_mid := mrk_i.set sv.toNat (mrk_i[sv.toNat]?.getD 0#8 &&& 0xF7#8)
          let h_mid := minDfsHdrUpd h mcl_i mcf_i ticks1
          have hsv_eq : sstk1[(i_bv * 4#64).toNat / 4]'h4_bd = sv := by
            dsimp only [sv]; simp only [h4_s]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMm
              refine ⟨h_mid, mrk_mid, mclr_i,
                array (t := i32) h.tmp_lits tmp_f ⋆ array (t := i32) h.level lvl ⋆
                  array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
                  array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
                  array (t := i32) h.wsort wsort1 ⋆ R,
                hcv32, by dsimp only [mrk_mid]; rw [List.length_set, hmrki]; exact hmrk1_cv,
                by rw [hmclri]; exact hmclr_cv, ?_, fun m_fin hm_fin => ?_⟩
              · dsimp only [mrk_mid, sv]
                rw [← sb_mrk_clear8_eq h4_s h4_bd hsi_len hmrk_bd, minDfsHdr_mark, minDfsHdr_mclr]
                framecalc
              · have h_fin_eq := minDfsHdrUpd_minMarkHdr h mcf_i ticks1 mcl_i mrk_mid sv.toNat 2#8
                have hhi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 := by
                  have := hb.slen_le; exact sb_bv64_add1 (by omega)
                have hsv_eq2 : (sstk1[(i_bv * 4#64).toNat / 4]'h4_bd).toNat = sv.toNat :=
                  congrArg BitVec.toNat hsv_eq
                rw [hsv_eq2] at hm_fin
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine hLi (slen - (i_bv + 1#64).toNat) (i_bv + 1#64, ()) m_fin
                      (by rw [hhi1]; omega)
                      ⟨rfl, by rw [hhi1]; omega,
                        minMarkMrk h_mid mrk_mid sv.toNat 2#8,
                        minMarkMclr h_mid mrk_mid mclr_i sv.toNat 2#8,
                        (minMarkHdr h_mid mrk_mid sv.toNat 2#8).min_clr_len,
                        (minMarkHdr h_mid mrk_mid sv.toNat 2#8).min_clr_full,
                        hmf_len, hcf_len, hml_le, hdomf, hcovf, hfab, hm2f,
                        by rw [hhi1]; exact hdone2f, by rw [hhi1]; exact hrem8f, hnew2f, h8of, ?_⟩
                    rw [← h_fin_eq]
                    rw [minDfsHdr_mark, minDfsHdr_mclr] at hm_fin
                    framecalc
      · ftactic =>
          have hi_eq : i_bv.toNat = slen := by
            have : ¬ (i_bv.toNat < slen_bv.toNat) := by assumption
            omega
          subst hi_eq
          have hno8_f : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw => by
            by_cases hnz : (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8
            · exact hnz
            · obtain ⟨j, hj1, hj2, _⟩ := hrem8 w hw hnz; omega
          have h8_to_2 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
              (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := fun w hw h8 => by
            obtain ⟨j, hj, hjeq⟩ := hb.bit8_sstk w hw h8
            rw [← hjeq]; exact hdone_2 j hj
          obtain ⟨hmin_f, hEnt_f, hlvl_f, hkeep_f⟩ := shrink_blk_success_finish hbds
            htmp_len0 htr hbeg_end hend_kl hkl_cv hkeep hb htf_len hdom_i hcov_i hm2_i h8_to_2
            hnew2 huip_te huip_eq huip_8 huip_lvl hres1 hblk1 htf_out htf_beg htf_rest
          exact hQ true mrk_i tmp_f mclr_i sstk1 wsort1 mcl_i mcf_i ticks1 m_i
            ⟨htf_len, hmrki.trans hb.mrk_len, hmclri, hb.sstk_len, hb.wsort_len,
              hmcli, hmin_f, fun w hw => (hm_ab w hw).trans (hb.mrk_above w hw), hno8_f,
              fun w hw h2 => hm2_i w hw (hb.mono2 w hw h2), (fun hf' => by cases hf'),
              htf_out, htf_tail, hlvl_f,
              fun hnd hout => shrink_tmp_nodup (by omega) (by rw [htf_len]; omega)
                huip_lvl htf_out htf_beg htf_rest hnd hout,
              hEnt_f, hkeep_f⟩
            hm_i
  · intro Li hLi
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hLi slen (0#64, ()) m ⟨by simp, Nat.zero_le _, mrk1, mclr1, mcl1, mcf1, rfl,
          hb.mclr_len, hb.mcl_le, hb.min_inv.mrk_dom, hb.min_inv.clr_cov, fun _ _ => rfl,
          fun _ _ h => h, fun k hk => by simp at hk,
          fun w hw h8 => by
            obtain ⟨j, hj, hjeq⟩ := hb.bit8_sstk w hw h8; exact ⟨j, Nat.zero_le _, hj, hjeq⟩,
          fun _ _ h => Or.inl h, fun _ _ h => h, hm⟩

public theorem shrink_after_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl uip : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64}
    {keepLen slen t_uip : Nat} {failed : Bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hok : failed = false → ShrinkStk8 mrk1 sstk1 slen ∧ uip ≠ 0xFFFFFFFF#32 ∧
      t_uip < h.trail_end.toNat ∧ (trl[t_uip]?.getD 0#32).toNat = uip.toNat ∧
      (mrk1[uip.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
      (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
      ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat ∧
      (∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        w = uip.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
          (trl[idx]?.getD 0#32).toNat / 2 = w ∧
          ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
            mrk1 idx))
    (hm : (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkAfterExpr hp h.tmp_lits h.mark h.shrink_stk beg end_b slen_bv failed uip)
      m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  dsimp only [shrinkAfterExpr]
  refine wp_join_group (ts := []) (fun _ m_fail => m_fail = m) ?_ ?_
  · rintro _ ⟨⟩ m_f hm_f; subst m_f; rw [Blocks.get_here]
    exact shrink_after_fail_wp hbds hsstk_len htmp_len0 htr hbeg_end hend_kl hkl_cv hblk_lvl hkeep
      hsl_bv hb hm hQ
  · rintro Jt hJt
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          have hf : failed = false := by assumption
          have huip_ne : uip ≠ 0xFFFFFFFF#32 := (hok hf).2.1
          obtain ⟨hstk1, _, huip_te, huip_eq, huip_8, huip_lvl, hblk1, hres1⟩ := hok hf
          refine wp_loop_group (ts := [i64]) (fun n (k_bv, ()) m_k =>
              n = end_b.toNat - k_bv.toNat ∧ beg.toNat ≤ k_bv.toNat ∧ k_bv.toNat ≤ end_b.toNat ∧
              ∃ tmp_k, tmp_k.length = tmp.length ∧
                (∀ j < keepLen, (j < beg.toNat ∨ k_bv.toNat ≤ j) → tmp_k[j]? = tmp[j]?) ∧
                (∀ j, keepLen ≤ j → tmp_k[j]? = tmp[j]?) ∧
                (∀ j, beg.toNat ≤ j → j < k_bv.toNat → tmp_k[j]? = some 0xFFFFFFFF#32) ∧
                (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆
                 array (t := i32) h.tmp_lits tmp_k ⋆ array (t := i8) h.mark mrk1 ⋆
                 array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                 array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk1 ⋆
                 array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort1 ⋆
                 array (t := i32) h.min_clr mclr1 ⋆ R) m_k) ?_ ?_
          · rintro Lk n_k ⟨k_bv, ⟨⟩⟩ m_k hLk
              ⟨rfl, hk_beg, hk_end, tmp_k, htk_len, htk_out, htk_tail, htk_ff, hm_k⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkl : k_bv.toNat < end_b.toNat := by assumption
                  obtain ⟨hk_arr, htk2_len, htk2_ff⟩ := shrink_succ_tmp_step htk_len hkl
                    (by omega) htk_ff
                  have hk1 : (k_bv + 1#64).toNat = k_bv.toNat + 1 :=
                    sb_bv64_add1 (by omega)
                  refine hLk (end_b.toNat - (k_bv + 1#64).toNat) (k_bv + 1#64, ()) _
                    (by rw [hk1]; omega) ⟨rfl, by rw [hk1]; omega, by rw [hk1]; omega, _,
                      htk2_len, fun j hj hjb => by
                        rw [List.getElem?_set_ne (by rw [hk1] at hjb; omega)]
                        exact htk_out j hj
                          (hjb.elim Or.inl fun h' => Or.inr (by rw [hk1] at h'; omega)),
                      fun j hj => by rw [List.getElem?_set_ne (by omega)]; exact htk_tail j hj,
                      by rw [hk1]; exact htk2_ff, ?_⟩
                  have h4 : (k_bv * 4#64).toNat / 4 = k_bv.toNat :=
                    sb_bv64_mul4_div4 (by omega)
                  rw [← h4]; framecalc
              · ftactic =>
                  have hk_eq : k_bv.toNat = end_b.toNat := by
                    have : ¬ (k_bv.toNat < end_b.toNat) := by assumption
                    omega
                  have hbeg_arr : beg.toNat < tmp_k.length := by rw [htk_len]; omega
                  let tmp_f := tmp_k.set beg.toNat (uip ^^^ 1#32)
                  have htf_len : tmp_f.length = tmp.length := by simp [tmp_f, htk_len]
                  have htf_out : ∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) →
                      tmp_f[k]? = tmp[k]? := fun k hk hkb => by
                    dsimp only [tmp_f]; rw [List.getElem?_set_ne (by omega)]
                    exact htk_out k hk (hkb.imp id fun h' => by omega)
                  have htf_tail : ∀ k, keepLen ≤ k → tmp_f[k]? = tmp[k]? := fun k hk => by
                    dsimp only [tmp_f]; rw [List.getElem?_set_ne (by omega)]
                    exact htk_tail k hk
                  have htf_beg : tmp_f[beg.toNat]? = some (uip ^^^ 1#32) :=
                    List.getElem?_set_self hbeg_arr
                  have htf_rest : ∀ k, beg.toNat < k → k < end_b.toNat →
                      tmp_f[k]? = some 0xFFFFFFFF#32 := fun k hk1 hk2 => by
                    dsimp only [tmp_f]; rw [List.getElem?_set_ne (by omega)]
                    exact htk_ff k (by omega) (by omega)
                  have hb4 : (beg * 4#64).toNat / 4 = beg.toNat :=
                    sb_bv64_mul4_div4 (by omega)
                  refine shrink_after_succ_mark_wp (ticks1 := ticks1) hMm hbds hsstk_len htmp_len0
                    htr hbeg_end hend_kl hkl_cv hkeep hsl_bv hb hstk1 huip_te huip_eq huip_8
                    huip_lvl hblk1 hres1 htf_len htf_out htf_tail htf_beg htf_rest ?_ hQ
                  dsimp only [tmp_f]; rw [← hb4]; framecalc
          · intro Lk hLk
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hLk (end_b.toNat - beg.toNat) (beg, ()) m ⟨rfl, le_refl _, le_of_lt hbeg_end,
                  tmp, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, hm⟩

/-! ## 3. Factored Reason-Literal Check, Binary Branch & Non-Binary Loop -/

private theorem bv8_or8_sw2 (a : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a ||| BitVec.setWidth 32 (BitVec.setWidth 8 8#32)) =
      a ||| 8#8 := by
  revert a; decide

private theorem shrink_cl_check_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk0 mrk_c : List (BitVec 8)}
    {tmp mclr mclr_c lvl rsns ws2 sstk sstk_c wsort wsort_c ar trl : List (BitVec 32)}
    {blvl uip rsn ot : BitVec 32} {beg end_b op_c sl_c mcl_c mcf_c ticks_c : BitVec 64}
    {keepLen t_uip j_n : Nat} {is_bin : Bool}
    {R : Mem 64 → Prop} {m_c : Mem 64} {Q : Post [.bool]} {X : XPost}
    {J1 : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin j_n)
    (hq_lt2v : shrinkRsnLit ar rsn is_bin j_n < 2 * h.cur_vars.toNat)
    (hq_src : shrinkRsnLit ar rsn is_bin j_n = uip.toNat ∨
      ((lvl[shrinkRsnLit ar rsn is_bin j_n / 2]?.getD 0#32).toNat = 0 ∧
        vals[shrinkRsnLit ar rsn is_bin j_n]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = shrinkRsnLit ar rsn is_bin j_n ^^^ 1 ∧
        (lvl[shrinkRsnLit ar rsn is_bin j_n / 2]?.getD 0#32).toNat ≤ blvl.toNat)
    (hinv_c : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin op_c.toNat sl_c.toNat j_n false
      mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c)
    (h8_c : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_c (t_uip - 1) t_uip)
    (hm_c : (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c)
    (hJ1 : ∀ op_1 sl_1 f_1 m_1,
      (∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
        ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin op_1.toNat sl_1.toNat
            (j_n + 1) f_1
          mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ∧
        (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_1 ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_1 ⋆ array (t := i32) h.min_clr mclr_1 ⋆ R) m_1) →
      J1 (op_1, sl_1, f_1, ()) m_1) :
    wp Γ Q X (shrinkClCheckSub hp blvl h.mark h.level h.shrink_stk h.cur_vars
      op_c sl_c false uip ot (ot >>> 1) (J1, ())) m_c := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have hov_nat : (ot >>> 1).toNat = ot.toNat / 2 := Common.bv32_shr1_toNat ot
  have hne_lt : ot.toNat < 2 * h.cur_vars.toNat := hot_eq ▸ hq_lt2v
  have hov_lt : (ot >>> 1).toNat < h.cur_vars.toNat := by rw [hov_nat]; omega
  have hov_64 : ((ot >>> 1).setWidth 64).toNat = ot.toNat / 2 := by
    rw [sb_zext64_toNat, hov_nat]
  have hlvl_bd : (ot >>> 1).toNat < lvl.length :=
    lt_of_lt_of_le hov_lt (le_trans hcv hbds.lvl_len)
  have hmrk_bd : (ot >>> 1).toNat < mrk_c.length := by
    rw [hinv_c.base.mrk_len]; exact lt_of_lt_of_le hov_lt (le_trans hcv hbds.mrk_len)
  have hl4_idx : ((ot >>> 1).setWidth 64 * 4#64).toNat / 4 = (ot >>> 1).toNat := by
    rw [sb_bv64_mul4_div4 (by rw [sb_zext64_toNat]; omega), sb_zext64_toNat]
  have hl4_bd : ((ot >>> 1).setWidth 64 * 4#64).toNat / 4 < lvl.length := by
    rw [hl4_idx]; exact hlvl_bd
  have hm64_bd : ((ot >>> 1).setWidth 64).toNat < mrk_c.length := by
    rw [sb_zext64_toNat]; exact hmrk_bd
  dsimp only [shrinkClCheckSub]
  have hJ1w : Unit → _ := fun () => hJ1
  clear hJ1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hne_u : ot ≠ uip := by assumption
        refine wp_join_group (ts := [i64, i64, .bool])
          (fun (op_p, sl_p, f_p, ()) m_p =>
            ∃ mrk_p mclr_p sstk_p wsort_p mcl_p mcf_p ticks_p,
              ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
                blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin
                op_p.toNat sl_p.toNat (j_n + 1) f_p mrk_p mclr_p sstk_p wsort_p
                mcl_p mcf_p ∧
              (Eq ((minDfsHdrUpd h mcl_p mcf_p ticks_p).At hp) ⋆
               array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk_p ⋆
               array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
               array (t := i32) h.trail trl ⋆
               array (t := i32) h.shrink_stk sstk_p ⋆ array (t := i32) h.work_stk2 ws2 ⋆
               array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort_p ⋆
               array (t := i32) h.min_clr mclr_p ⋆ R) m_p) ?_ ?_
        · rintro _ ⟨op_p, sl_p, f_p, ⟨⟩⟩ m_p h_in
          rw [Blocks.get_here]
          exact hJ1w () op_p sl_p f_p m_p h_in
        · intro Jp hJp
          have hJpw : Unit → _ := fun () => hJp
          clear hJp
          have hmov_eq : mrk_c[((ot >>> 1).setWidth 64).toNat]'hm64_bd =
              mrk_c[(ot >>> 1).toNat]'hmrk_bd := by congr 1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h8_ov : (mrk_c[(ot >>> 1).toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
                  rw [List.getElem?_eq_getElem hmrk_bd, Option.getD_some]
                  exact bv8_and8_eq0_sw (by assumption)
                have hlov_pos : 0 < (lvl[ot.toNat / 2]?.getD 0#32).toNat := by
                  have hc_pos : (0 : BitVec 32).toNat < (lvl[(ot >>> 1).toNat]'hlvl_bd).toNat := by
                    assumption
                  rw [← hov_nat, List.getElem?_eq_getElem hlvl_bd, Option.getD_some]
                  exact hc_pos
                refine wp_join_group (ts := [i64, i64, .bool])
                  (fun (op_2, sl_2, f_2, ()) m_2 =>
                    ∃ mrk_2 mclr_2 sstk_2 wsort_2 mcl_2 mcf_2 ticks_2,
                      ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
                        blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin
                        op_2.toNat sl_2.toNat (j_n + 1) f_2 mrk_2 mclr_2 sstk_2 wsort_2
                        mcl_2 mcf_2 ∧
                      (Eq ((minDfsHdrUpd h mcl_2 mcf_2 ticks_2).At hp) ⋆
                       array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk_2 ⋆
                       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                       array (t := i32) h.trail trl ⋆
                       array (t := i32) h.shrink_stk sstk_2 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort_2 ⋆
                       array (t := i32) h.min_clr mclr_2 ⋆ R) m_2) ?_ ?_
                · rintro _ ⟨op_2, sl_2, f_2, ⟨⟩⟩ m_2 h_in
                  rw [Blocks.get_here]
                  exact hJpw () (op_2, sl_2, f_2, ()) m_2 h_in
                · intro J2 hJ2
                  have hJ2w : Unit → _ := fun () => hJ2
                  clear hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hq_not_uip := hq_src.resolve_left (by
                          rw [← hot_eq]; exact fun heq => hne_u (BitVec.eq_of_toNat_eq heq))
                        obtain ⟨m_s, hm_s, hmeq_s, _⟩ := hq_not_uip.resolve_left (fun h0 => by
                          rw [← hot_eq] at h0; omega)
                        have hlt_b : (lvl[ot.toNat / 2]?.getD 0#32).toNat < blvl.toNat := by
                          have hc_lt : (lvl[(ot >>> 1).toNat]'hlvl_bd).toNat < blvl.toNat := by
                            assumption
                          rw [← hov_nat, List.getElem?_eq_getElem hlvl_bd, Option.getD_some]
                          exact hc_lt
                        have hov_lvl_lt : (lvl[(ot >>> 1).toNat]?.getD 0#32).toNat <
                            h.cur_level.toNat := by
                          rw [hov_nat]; exact lt_trans hlt_b hblvl_lt
                        have hval_ot : vals[ot.toNat]?.getD 0#8 = 0xFF#8 :=
                          (htr.vals_neg_iff ot.toNat hne_lt).mpr (by
                            rw [hot_eq, ← hmeq_s]
                            exact htr.trail_vals_true m_s (lt_trans hm_s ht_te))
                        have hno8_ov := shrinkOkInv_lvl_lt_no8 (ov := (ot >>> 1).toNat)
                          (fun w hw h8 => (h8_c w hw h8).1)
                          (by rw [hov_nat]; exact hlt_b)
                        let h_c := minDfsHdrUpd h mcl_c mcf_c ticks_c
                        have hbds_c : MinBaseBounds h_c mrk_c mclr_c lvl rsns ws2
                            wsort_c ar trl vals :=
                          ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le,
                            hinv_c.base.mcl_le,
                            by rw [hinv_c.base.mrk_len]; exact hbds.mrk_len,
                            by rw [hinv_c.base.mclr_len]; exact hbds.mclr_len,
                            hbds.lvl_len, hbds.rsns_len,
                            hbds.ws2_len,
                            by rw [hinv_c.base.wsort_len]; exact hbds.wsort_len,
                            hbds.ar_len, hbds.trl_len, hbds.vals_len⟩
                        refine wp_join_group (ts := [.bool]) (fun (fb, ()) m_fb =>
                          ∃ mrk2 mclr2 sstk2 wsort2 mcl2 mcf2 ticks2,
                            ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort
                              ar trl blvl uip rsn beg.toNat end_b.toNat keepLen t_uip
                              is_bin op_c.toNat sl_c.toNat (j_n + 1) fb mrk2 mclr2 sstk2
                              wsort2 mcl2 mcf2 ∧
                            (Eq ((minDfsHdrUpd h mcl2 mcf2 ticks2).At hp) ⋆
                             array (t := i32) h.tmp_lits tmp ⋆
                             array (t := i8) h.mark mrk2 ⋆
                             array (t := i32) h.level lvl ⋆
                             array (t := i32) h.reason rsns ⋆
                             array (t := i32) h.trail trl ⋆
                             array (t := i32) h.shrink_stk sstk2 ⋆
                             array (t := i32) h.work_stk2 ws2 ⋆
                             array (t := i32) h.arena ar ⋆
                             array (t := i32) h.wsort wsort2 ⋆
                             array (t := i32) h.min_clr mclr2 ⋆ R) m_fb) ?_ ?_
                        · rintro _ ⟨fb, ⟨⟩⟩ m_fb h_fb
                          rw [Blocks.get_here]
                          exact hJ2w () (op_c, sl_c, fb, ()) m_fb h_fb
                        · intro J2a hJ2a
                          have hJ2aw : Unit → _ := fun () => hJ2a
                          clear hJ2a
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_group (ts := [.bool]) (fun (fb, ()) m_fb =>
                                  ∃ mrk2 mclr2 sstk2 wsort2 mcl2 mcf2 ticks2,
                                    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort
                                      ar trl blvl uip rsn beg.toNat end_b.toNat keepLen t_uip
                                      is_bin op_c.toNat sl_c.toNat (j_n + 1) fb mrk2 mclr2 sstk2
                                      wsort2 mcl2 mcf2 ∧
                                    (Eq ((minDfsHdrUpd h mcl2 mcf2 ticks2).At hp) ⋆
                                     array (t := i32) h.tmp_lits tmp ⋆
                                     array (t := i8) h.mark mrk2 ⋆
                                     array (t := i32) h.level lvl ⋆
                                     array (t := i32) h.reason rsns ⋆
                                     array (t := i32) h.trail trl ⋆
                                     array (t := i32) h.shrink_stk sstk2 ⋆
                                     array (t := i32) h.work_stk2 ws2 ⋆
                                     array (t := i32) h.arena ar ⋆
                                     array (t := i32) h.wsort wsort2 ⋆
                                     array (t := i32) h.min_clr mclr2 ⋆ R) m_fb) ?_ ?_
                                · rintro _ ⟨fb, ⟨⟩⟩ m_fb h_fb
                                  rw [Blocks.get_here]
                                  exact hJ2aw () (fb, ()) m_fb h_fb
                                · intro J2b hJ2b
                                  have hJ2bw : Unit → _ := fun () => hJ2b
                                  clear hJ2b
                                  apply wp_call_of_spec
                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hSL
                                  refine ⟨F_cur, h_c, vals, mrk_c, mclr_c, lvl, rsns, ws2,
                                    wsort_c, ar, trl, activeTmpLits tmp keepLen,
                                    array (t := i32) h.tmp_lits tmp ⋆
                                      array (t := i32) h.trail trl ⋆
                                      array (t := i32) h.shrink_stk sstk_c ⋆ R,
                                    Common.bv32_shr1_toNat ot,
                                    ⟨hbds_c, minDfsHdr_trailInv htr _ _ _,
                                      by rw [minDfsHdr_cv, minDfsHdr_cl, minDfsHdr_te,
                                          minDfsHdr_al]; exact hinv_c.base.min_inv,
                                      by rw [minDfsHdr_cv]; exact hne_lt, hval_ot,
                                      by rw [minDfsHdr_cl]; exact hov_lvl_lt,
                                      by rw [minDfsHdr_cv]; exact hno8_ov⟩,
                                    hlov_pos,
                                    by
                                      rw [minDfsHdr_mark, minDfsHdr_level, minDfsHdr_reason,
                                        minDfsHdr_ws2, minDfsHdr_arena, minDfsHdr_wsort,
                                        minDfsHdr_mclr]
                                      framecalc,
                                    fun ok_l mrk2 mclr2 wsort2 mcl2 mcf2 ticks2 m2
                                      hpost2 hgot2 hm2 => ?_⟩
                                  rw [minDfsHdrUpd_compose] at hm2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hot_t : ok_l = true := by assumption
                                        exact hJ2bw () (false, ()) m2
                                          ⟨mrk2, mclr2, sstk_c, wsort2, mcl2, mcf2, ticks2,
                                            shrink_cl_step_lower_ok htr ht_te hblk_lt hinv_c hot_eq
                                              ⟨m_s, hm_s, hot_eq ▸ hmeq_s⟩
                                              hpost2.mrk_len hpost2.mclr_len hpost2.wsort_len
                                              hpost2.mcl_le hpost2.mrk_hi_pres hpost2.bit2_mono
                                              hpost2.bit8_pres hpost2.min_inv (hgot2 hot_t),
                                            by
                                              rw [minDfsHdr_mark, minDfsHdr_level,
                                                minDfsHdr_reason, minDfsHdr_ws2, minDfsHdr_arena,
                                                minDfsHdr_wsort, minDfsHdr_mclr] at hm2
                                              framecalc⟩
                                    · ftactic =>
                                        exact hJ2bw () (true, ()) m2
                                          ⟨mrk2, mclr2, sstk_c, wsort2, mcl2, mcf2, ticks2,
                                            shrink_cl_step_fail hinv_c hpost2.mrk_len
                                              hpost2.mclr_len hpost2.wsort_len hpost2.mcl_le
                                              hpost2.mrk_hi_pres hpost2.bit2_mono hpost2.bit8_pres
                                              hpost2.min_inv,
                                            by
                                              rw [minDfsHdr_mark, minDfsHdr_level,
                                                minDfsHdr_reason, minDfsHdr_ws2, minDfsHdr_arena,
                                                minDfsHdr_wsort, minDfsHdr_mclr] at hm2
                                              framecalc⟩
                            · ftactic =>
                                have h2nz : (mrk_c[(ot >>> 1).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
                                  rw [List.getElem?_eq_getElem hmrk_bd, Option.getD_some]
                                  exact bv8_and2_ne0_sw (by assumption)
                                exact hJ2aw () (false, ()) m_c
                                  ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
                                    shrink_cl_step_lower_ok htr ht_te hblk_lt hinv_c hot_eq
                                      ⟨m_s, hm_s, hot_eq ▸ hmeq_s⟩
                                      rfl rfl rfl hinv_c.base.mcl_le (fun _ _ => rfl)
                                      (fun _ _ h2 => h2) (fun _ _ => rfl)
                                      hinv_c.base.min_inv h2nz,
                                    hm_c⟩
                    · ftactic =>
                        refine wp_join_group (ts := [i64, i64, .bool])
                          (fun (op_e, sl_e, f_e, ()) m_e =>
                            ∃ mrk_e mclr_e sstk_e wsort_e mcl_e mcf_e ticks_e,
                              ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort
                                ar trl blvl uip rsn beg.toNat end_b.toNat keepLen t_uip
                                is_bin op_e.toNat sl_e.toNat (j_n + 1) f_e mrk_e mclr_e
                                sstk_e wsort_e mcl_e mcf_e ∧
                              (Eq ((minDfsHdrUpd h mcl_e mcf_e ticks_e).At hp) ⋆
                               array (t := i32) h.tmp_lits tmp ⋆
                               array (t := i8) h.mark mrk_e ⋆
                               array (t := i32) h.level lvl ⋆
                               array (t := i32) h.reason rsns ⋆
                               array (t := i32) h.trail trl ⋆
                               array (t := i32) h.shrink_stk sstk_e ⋆
                               array (t := i32) h.work_stk2 ws2 ⋆
                               array (t := i32) h.arena ar ⋆
                               array (t := i32) h.wsort wsort_e ⋆
                               array (t := i32) h.min_clr mclr_e ⋆ R) m_e) ?_ ?_
                        · rintro _ ⟨op_e, sl_e, f_e, ⟨⟩⟩ m_e h_e
                          rw [Blocks.get_here]
                          exact hJ2w () (op_e, sl_e, f_e, ()) m_e h_e
                        · intro J2e hJ2e
                          have hJ2ew : Unit → _ := fun () => hJ2e
                          clear hJ2e
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have heq_b : (lvl[ot.toNat / 2]?.getD 0#32).toNat =
                                    blvl.toNat := by
                                  have hcmp : lvl[(ot >>> 1).toNat]'hlvl_bd = blvl := by
                                    assumption
                                  rw [← hov_nat, List.getElem?_eq_getElem hlvl_bd,
                                    Option.getD_some]
                                  exact congrArg BitVec.toNat hcmp
                                have hcv_sl : sl_c.toNat < h.cur_vars.toNat := by assumption
                                have hsl4 : (sl_c * 4#64).toNat / 4 = sl_c.toNat :=
                                  sb_bv64_mul4_div4 (by omega)
                                have hsl_bd : (sl_c * 4#64).toNat / 4 < sstk_c.length := by
                                  rw [hsl4, hinv_c.base.sstk_len]
                                  exact lt_of_lt_of_le hcv_sl (le_trans hcv hsstk_len)
                                let mrk_p := mrk_c.set (ot >>> 1).toNat
                                  (mrk_c[(ot >>> 1).toNat]?.getD 0#8 ||| 8#8)
                                have hq_not_uip := hq_src.resolve_left (by
                                  rw [← hot_eq]
                                  exact fun heq => hne_u (BitVec.eq_of_toNat_eq heq))
                                obtain ⟨m0, hm0, hmeq, _⟩ := hq_not_uip.resolve_left (fun h0 => by
                                  rw [← hot_eq] at h0; omega)
                                have hopl_c := (hinv_c.ok rfl).2.2.2.2.2.1
                                have := hinv_c.base.slen_le
                                have hop1' : (op_c + 1#64).toNat = op_c.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have hsl1' : (sl_c + 1#64).toNat = sl_c.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have hget_mp : mrk_c[(ot >>> 1).toNat]'hmrk_bd =
                                    mrk_c[(ot >>> 1).toNat]?.getD 0#8 := by
                                  rw [List.getElem?_eq_getElem hmrk_bd, Option.getD_some]
                                have hm_set_eq :
                                    mrk_c.set ((ot >>> 1).setWidth 64).toNat
                                      (BitVec.setWidth 8
                                        (BitVec.setWidth 32
                                          (mrk_c[((ot >>> 1).setWidth 64).toNat]'hm64_bd) |||
                                          BitVec.setWidth 32 (BitVec.setWidth 8 8#32))) =
                                    mrk_p := by
                                  refine list_set_eq (sb_zext64_toNat _) ?_
                                  rw [hmov_eq, bv8_or8_sw2, hget_mp]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine hJ2ew () (op_c + 1#64, sl_c + 1#64, false, ()) _
                                      ⟨mrk_p, mclr_c, sstk_c.set sl_c.toNat (ot >>> 1), wsort_c,
                                        mcl_c, mcf_c, ticks_c, ?_, ?_⟩
                                    · rw [hop1', hsl1']
                                      exact shrink_cl_step_push hbds htr hsstk_len ht_te hblk_lt
                                        hinv_c hot_eq (hot_eq ▸ hq_lt2v)
                                        ⟨m0, hm0, hot_eq ▸ hmeq⟩ heq_b hcv_sl
                                    · rw [← hm_set_eq, ← hsl4]; framecalc
                            · ftactic =>
                                exact hJ2ew () (op_c, sl_c, true, ()) m_c
                                  ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
                                    ⟨hinv_c.base, hinv_c.mono2_prev, fun hf => by cases hf⟩, hm_c⟩
                            · ftactic =>
                                exact hJ2ew () (op_c, sl_c, true, ()) m_c
                                  ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
                                    ⟨hinv_c.base, hinv_c.mono2_prev, fun hf => by cases hf⟩, hm_c⟩
            · ftactic =>
                have h8nz : (mrk_c[ot.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
                  rw [← hov_nat, List.getElem?_eq_getElem hmrk_bd, Option.getD_some]
                  exact bv8_and8_ne0_sw (by assumption)
                have hlov_pos : 0 < (lvl[ot.toNat / 2]?.getD 0#32).toNat := by
                  have hc_pos : (0 : BitVec 32).toNat < (lvl[(ot >>> 1).toNat]'hlvl_bd).toNat := by
                    assumption
                  rw [← hov_nat, List.getElem?_eq_getElem hlvl_bd, Option.getD_some]
                  exact hc_pos
                have hq_not_uip := hq_src.resolve_left (by
                  rw [← hot_eq]; exact fun heq => hne_u (BitVec.eq_of_toNat_eq heq))
                obtain ⟨m_s, hm_s, hmeq_s, _⟩ := hq_not_uip.resolve_left (fun h0 => by
                  rw [← hot_eq] at h0; omega)
                refine hJpw () (op_c, sl_c, false, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c,
                  mcl_c, mcf_c, ticks_c, shrink_cl_step_skip htr ht_te hinv_c hot_eq
                    (Or.inr (Or.inr ⟨m_s, hm_s, hot_eq ▸ hmeq_s, Or.inr h8nz⟩)) hueq, hm_c⟩
            · ftactic =>
                have hl0 : (lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 := by
                  have hng : ¬ ((0 : BitVec 32).toNat < (lvl[(ot >>> 1).toNat]'hlvl_bd).toNat) := by
                    assumption
                  rw [← hov_nat, List.getElem?_eq_getElem hlvl_bd, Option.getD_some]
                  exact Nat.eq_zero_of_not_pos hng
                obtain h0_ff | ⟨m_s, hm_s, hmeq_s, _⟩ := hq_src.resolve_left (by
                  rw [← hot_eq]; exact fun heq => hne_u (BitVec.eq_of_toNat_eq heq))
                · refine hJpw () (op_c, sl_c, false, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c,
                    mcl_c, mcf_c, ticks_c, shrink_cl_step_skip htr ht_te hinv_c hot_eq
                      (Or.inr (Or.inl (by rw [hot_eq]; exact h0_ff))) hueq, hm_c⟩
                · refine hJpw () (op_c, sl_c, false, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c,
                    mcl_c, mcf_c, ticks_c, shrink_cl_step_skip htr ht_te hinv_c hot_eq
                      (Or.inr (Or.inr ⟨m_s, hm_s, hot_eq ▸ hmeq_s, Or.inl hl0⟩)) hueq, hm_c⟩
    · ftactic =>
        have heq_u : ot.toNat = uip.toNat := by
          have he : ot = uip := by assumption
          exact congrArg BitVec.toNat he
        exact hJ1w () op_c sl_c false m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
          shrink_cl_step_skip htr ht_te hinv_c hot_eq (Or.inl heq_u) hueq, hm_c⟩

public theorem shrink_cl_bin_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns ws2 sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip rsn : BitVec 32} {beg end_b open_i slen_i mcl_i mcf_i ticks_i : BitVec 64}
    {keepLen t_uip : Nat}
    {R : Mem 64 → Prop} {m_i : Mem 64} {Q : Post [.bool]} {X : XPost}
    {Jr : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hq_inv : ∀ k < 1,
      let q := shrinkRsnLit ar rsn true k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat))
    (hb_i : ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
      ar trl mcl_i mcf_i slen_i.toNat keepLen)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_uip - 1) t_uip)
    (hcnt_a : trailCount8 trl mrk_i t_uip ≤ open_i.toNat - 1)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hm_i : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_i).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i)
    (hJr : ∀ op_1 sl_1 f_1 m_1,
      (∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip true op_1.toNat sl_1.toNat 1 f_1
          mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ∧
        (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_1 ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_1 ⋆ array (t := i32) h.min_clr mclr_1 ⋆ R) m_1) →
      Jr (op_1, sl_1, f_1, ()) m_1) :
    wp Γ Q X (shrinkClBinSub hp blvl h.mark h.level h.shrink_stk h.cur_vars
      open_i slen_i false uip rsn (Jr, ())) m_i := by
  dsimp only [shrinkClBinSub]
  obtain ⟨hq_lt2v, hq_src⟩ := hq_inv 0 (by omega)
  have hinv_0 : ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip true open_i.toNat slen_i.toNat 0 false
      mrk_i mclr_i sstk_i wsort_i mcl_i mcf_i :=
    ⟨hb_i, fun _ _ h' => h', fun _ => ⟨hblk_i, hstk_i, h8_a, hcnt_a, hop2, hopl,
      fun _ hk' => by simp at hk'⟩⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i64, .bool])
        (fun (op_1, sl_1, f_1, ()) m_1 =>
          ∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
            ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
              blvl uip rsn beg.toNat end_b.toNat keepLen t_uip true op_1.toNat sl_1.toNat 1 f_1
              mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ∧
            (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
             array (t := i8) h.mark mrk_1 ⋆ array (t := i32) h.level lvl ⋆
             array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
             array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
             array (t := i32) h.arena ar ⋆
             array (t := i32) h.wsort wsort_1 ⋆ array (t := i32) h.min_clr mclr_1 ⋆ R) m_1) ?_ ?_
      · rintro _ ⟨op_1, sl_1, f_1, ⟨⟩⟩ m_1 h_in
        rw [Blocks.get_here]
        exact hJr op_1 sl_1 f_1 m_1 h_in
      · intro J1 hJ1
        exact shrink_cl_check_wp hSL hbds hsstk_len htr hblvl_lt ht_te hend_le hueq hblk_lt
          (by dsimp only [shrinkRsnLit]; simp) hq_lt2v hq_src hinv_0 h8_a hm_i
          (fun op_1 sl_1 f_1 m_1 h_in => hJ1 (op_1, sl_1, f_1, ()) m_1 h_in)

public theorem shrink_cl_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns ws2 sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip rsn csz_h : BitVec 32} {beg end_b open_i slen_i mcl_i mcf_i ticks_h : BitVec 64}
    {keepLen t_uip : Nat}
    {R : Mem 64 → Prop} {m_hdr : Mem 64} {Q : Post [.bool]} {X : XPost}
    {Jr : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hbig : rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ h.arena_len.toNat)
    (hq_inv : ∀ k < arenaClauseSize ar rsn.toNat,
      let q := shrinkRsnLit ar rsn false k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat))
    (hcsz_eq : csz_h.toNat = arenaClauseSize ar rsn.toNat)
    (hb_i : ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
      ar trl mcl_i mcf_i slen_i.toNat keepLen)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_uip - 1) t_uip)
    (hcnt_a : trailCount8 trl mrk_i t_uip ≤ open_i.toNat - 1)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hm_hdr : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_h).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_hdr)
    (hJr : ∀ op_c sl_c f_c m_c,
      (∃ mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ticks_c,
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip false op_c.toNat sl_c.toNat
          (arenaClauseSize ar rsn.toNat) f_c mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ∧
        (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c) →
      Jr (op_c, sl_c, f_c, ()) m_c) :
    wp Γ Q X (shrinkClLoopSub hp blvl h.mark h.level h.shrink_stk h.arena h.cur_vars
      open_i slen_i false uip rsn (Jr, ()) csz_h) m_hdr := by
  dsimp only [shrinkClLoopSub]
  refine wp_loop_group (ts := [i64, i64, .bool, i32])
    (fun nc (op_c, sl_c, f_c, j_c, ()) m_c =>
      ∃ mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ticks_c,
        nc = csz_h.toNat - j_c.toNat ∧ j_c.toNat ≤ csz_h.toNat ∧
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip false op_c.toNat sl_c.toNat j_c.toNat
          f_c mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ∧
        (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c) ?_ ?_
  · rintro Lc nc ⟨op_c, sl_c, f_c, j_c, ⟨⟩⟩ m_c hLc
      ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, rfl, hj_le, hinv_c, hm_c⟩
    rw [Blocks.get_here]
    have hJrw : Unit → _ := fun () => hJr
    clear hJr
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hft : f_c = true := by assumption
          subst hft
          exact hJrw () op_c sl_c true m_c
            ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
              ⟨hinv_c.base, hinv_c.mono2_prev, fun h' => by cases h'⟩, hm_c⟩
      · ftactic =>
          have hj_lt : j_c.toNat < csz_h.toNat := by assumption
          have hf_false : f_c = false := by assumption
          subst hf_false
          have hcsz_e : j_c.toNat < arenaClauseSize ar rsn.toNat := by omega
          obtain ⟨hq_lt2v, hq_src⟩ := hq_inv j_c.toNat hcsz_e
          have h4 : ((rsn.setWidth 64 + 3#64 + j_c.setWidth 64) * 4#64).toNat / 4 =
              rsn.toNat + 3 + j_c.toNat := by
            have := hbds.alen_lt
            have h3_64 : (3#64 : BitVec 64).toNat = 3 := rfl
            have ha1 : (rsn.setWidth 64 + 3#64).toNat = rsn.toNat + 3 := by
              have := rsn.isLt
              rw [sb_bv64_add (by rw [sb_zext64_toNat, h3_64]; omega), sb_zext64_toNat, h3_64]
            have ha2 : (rsn.setWidth 64 + 3#64 + j_c.setWidth 64).toNat =
                rsn.toNat + 3 + j_c.toNat := by
              rw [sb_bv64_add (by rw [ha1, sb_zext64_toNat]; omega),
                ha1, sb_zext64_toNat]
            rw [sb_bv64_mul4_div4 (by rw [ha2]; omega), ha2]
          have h4_bd : ((rsn.setWidth 64 + 3#64 + j_c.setWidth 64) * 4#64).toNat / 4 <
              ar.length := by
            rw [h4]; have := hbds.ar_len; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              let ot := ar[((rsn.setWidth 64 + 3#64 + j_c.setWidth 64) * 4#64).toNat / 4]'h4_bd
              have har_bd' : rsn.toNat + 3 + j_c.toNat < ar.length := by
                have := hbds.ar_len; omega
              have hot_eq : ot.toNat = shrinkRsnLit ar rsn false j_c.toNat := by
                dsimp only [ot, shrinkRsnLit]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hget :
                    ar[((rsn.setWidth 64 + 3#64 + j_c.setWidth 64) * 4#64).toNat / 4]'h4_bd =
                      ar[rsn.toNat + 3 + j_c.toNat]'har_bd' := by congr 1
                rw [hget, List.getElem?_eq_getElem har_bd', Option.getD_some]
              refine wp_join_group (ts := [i64, i64, .bool])
                (fun (op_1, sl_1, f_1, ()) m_1 =>
                  ∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
                    ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
                      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip false
                      op_1.toNat sl_1.toNat (j_c.toNat + 1) f_1 mrk_1 mclr_1 sstk_1
                      wsort_1 mcl_1 mcf_1 ∧
                    (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆
                     array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk_1 ⋆
                     array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                     array (t := i32) h.trail trl ⋆
                     array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                     array (t := i32) h.arena ar ⋆
                     array (t := i32) h.wsort wsort_1 ⋆
                     array (t := i32) h.min_clr mclr_1 ⋆ R) m_1) ?_ ?_
              · rintro _ ⟨op_1, sl_1, f_1, ⟨⟩⟩ m_1
                  ⟨mrk_1, mclr_1, sstk_1, wsort_1, mcl_1, mcf_1, ticks_1, hinv_1, hm_1⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hj1 : (j_c + 1#32).toNat = j_c.toNat + 1 := by
                      have := hbds.alen_lt; exact min_bv32_add1_toNat (by omega)
                    exact hLc (csz_h.toNat - (j_c + 1#32).toNat)
                      (op_1, sl_1, f_1, j_c + 1#32, ()) m_1 (by rw [hj1]; omega)
                      ⟨mrk_1, mclr_1, sstk_1, wsort_1, mcl_1, mcf_1, ticks_1, rfl,
                        by rw [hj1]; omega, by rw [hj1]; exact hinv_1, hm_1⟩
              · intro J1 hJ1
                exact shrink_cl_check_wp hSL hbds hsstk_len htr hblvl_lt ht_te hend_le
                  hueq hblk_lt hot_eq hq_lt2v hq_src hinv_c (hinv_c.ok rfl).2.2.1 hm_c
                  (fun op_1 sl_1 f_1 m_1 h_in => hJ1 (op_1, sl_1, f_1, ()) m_1 h_in)
      · ftactic =>
          have hj_eq : j_c.toNat = arenaClauseSize ar rsn.toNat := by
            have : ¬ (j_c.toNat < csz_h.toNat) := by assumption
            omega
          rw [hj_eq] at hinv_c
          exact hJrw () op_c sl_c f_c m_c
            ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, hinv_c, hm_c⟩
  · intro Lc hLc
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLc csz_h.toNat (open_i, slen_i, false, 0#32, ()) m_hdr
          ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_h, by simp, Nat.zero_le _,
            ⟨hb_i, fun _ _ h' => h', fun _ => ⟨hblk_i, hstk_i, h8_a, hcnt_a, hop2, hopl,
              fun _ hk' => by simp at hk'⟩⟩, hm_hdr⟩

public theorem shrink_jreason_after_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk_i mrk_c : List (BitVec 8)}
    {tmp mclr mclr_c lvl rsns ws2 sstk sstk_c wsort wsort_c ar trl : List (BitVec 32)}
    {blvl uip_a rsn : BitVec 32}
    {beg end_b op_c sl_c t_a t1_v mcl_c mcf_c ticks_c : BitVec 64}
    {keepLen : Nat} {is_bin f_c : Bool}
    {R : Mem 64 → Prop} {m_c : Mem 64} {Q : Post [.bool]} {X : XPost}
    {L : Cont [i64, i64, .bool, i32, i64]}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (hte : t_a.toNat < h.trail_end.toNat)
    (ht_pos' : 0 < t_a.toNat) (htm1 : t1_v.toNat = t_a.toNat - 1)
    (hueq : (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat)
    (hulvl : (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[t_a.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32)
    (hinv : ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
      blvl uip_a rsn beg.toNat end_b.toNat keepLen t_a.toNat is_bin op_c.toNat sl_c.toNat
      (if is_bin then 1 else arenaClauseSize ar rsn.toNat) f_c
      mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c)
    (hm_c : (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c)
    (hL : ∀ ys m', ys.2.2.2.2.1.toNat < t_a.toNat →
      (∃ mrk_n mclr_n sstk_n wsort_n mcl_n mcf_n ticks_n,
        ShrinkBaseInv h vals mrk mrk_n tmp mclr mclr_n lvl rsns sstk sstk_n wsort wsort_n
          ar trl mcl_n mcf_n ys.2.1.toNat keepLen ∧
        (ys.2.2.1 = false → ShrinkStk8 mrk_n sstk_n ys.2.1.toNat ∧ 1 ≤ ys.1.toNat ∧
          ys.1.toNat ≤ (end_b.toNat - beg.toNat) + ys.2.1.toNat ∧
          ShrinkBlk8 tmp mrk_n beg.toNat end_b.toNat ∧
          ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
            h.trail_end.toNat h.arena_len.toNat mrk_n ys.2.2.2.2.1.toNat h.trail_end.toNat ∧
          trailCount8 trl mrk_n (min (ys.2.2.2.2.1.toNat + 1) h.trail_end.toNat) ≤ ys.1.toNat) ∧
        (Eq ((minDfsHdrUpd h mcl_n mcf_n ticks_n).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_n ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_n ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_n ⋆ array (t := i32) h.min_clr mclr_n ⋆ R) m') →
      L ys m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _Jo => .cons (fun op_d =>
        .jump L (.var op_d.fst, .var sl_c, .var f_c, .var uip_a, .var t1_v, ())) .nil)
        fun Jo =>
        .jnz (.var f_c) (.jump Jo.fst (.var op_c, ()))
          (.let_ (Op.mk (.sub i64) (.var op_c, .imm 1, ())) fun op1 =>
           .jump Jo.fst (.var op1.fst, ()))) m_c := by
  refine wp_join_group (ts := [i64])
    (fun (op_d, ()) m_d => m_d = m_c ∧
      (f_c = false → ShrinkStk8 mrk_c sstk_c sl_c.toNat ∧
        1 ≤ op_d.toNat ∧ op_d.toNat ≤ (end_b.toNat - beg.toNat) + sl_c.toNat ∧
        ShrinkBlk8 tmp mrk_c beg.toNat end_b.toNat ∧
        ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
          h.trail_end.toNat h.arena_len.toNat mrk_c t1_v.toNat h.trail_end.toNat ∧
        trailCount8 trl mrk_c (min (t1_v.toNat + 1) h.trail_end.toNat) ≤ op_d.toNat)) ?_ ?_
  · rintro _ ⟨op_d, ⟨⟩⟩ m_d ⟨hm_d, hok_d⟩; subst m_d; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · tactic => omega
      · ftactic =>
          exact ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, hinv.base, hok_d, hm_c⟩
  · intro Jo hJo
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hft : f_c = true := by assumption
          exact ⟨rfl, fun hf => by cases (hft.symm.trans hf)⟩
      · ftactic =>
          have hfc : f_c = false := by assumption
          obtain ⟨hblk_c, hstk_c, h8_c, hcnt_c, hop2_c, hopl_c, hcov_c⟩ := hinv.ok hfc
          have hop1 : (op_c - 1).toNat = op_c.toNat - 1 :=
            sb_bv64_sub1 (by omega)
          obtain ⟨h8_aft, hcnt_aft⟩ := shrink_cl_after_step hbds.ar_len htr hte ht_pos' hueq hulvl
            hblvl_lt hrsn_ne hrsn_eq his_bin hcov_c h8_c hcnt_c
          exact ⟨rfl, fun _ =>
            ⟨hstk_c, by rw [hop1]; omega, by rw [hop1]; omega, hblk_c,
              by rw [htm1]; exact h8_aft, by rw [htm1, hop1]; exact hcnt_aft⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
