/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_block
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinShrinkHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

private theorem ms_get_div2_toNat {xs : List (BitVec 32)} {x : BitVec 32}
    {m : Nat} (hm : x.toNat / 2 = m) (hx : m < xs.length) :
    (xs[x.toNat / 2]?.getD 0#32).toNat = (xs[m]'hx).toNat := by grind

private theorem ms_get_div2_zext64 {xs : List (BitVec 32)} {x : BitVec 32}
    {m : Nat} (hm : x.toNat / 2 = m) (hx : m < xs.length) :
    (xs[x.toNat / 2]?.getD 0#32).toNat = ((xs[m]'hx).setWidth 64).toNat := by grind

private theorem ms_bv32_lt_zext64 {xs : List (BitVec 32)} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} {m : BitVec 64}
    (hij : i = j) (h : m.toNat < (xs[i]'hi).toNat % 2 ^ 64) :
    m.toNat < ((xs[j]'hj).setWidth 64).toNat := by subst hij; grind

private theorem ms_bv32_zext64_le {xs : List (BitVec 32)} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} {m : BitVec 64}
    (hij : i = j) (h : ¬ m.toNat < (xs[i]'hi).toNat % 2 ^ 64) :
    ((xs[j]'hj).setWidth 64).toNat ≤ m.toNat := by subst hij; grind

/-!
# Early Loop ASTs & WP Proofs for `kissat_shrink_and_minimize_impl`
(`Proofs.Minimize.MinShrinkLoops`)

Factored AST definitions and FrameCalc WP proofs for the initial marking loop, `work_stk1` push
block, fallback `kissat_minimize_literal` loop, and main level-block shrink loop.
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`.)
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

/-! ## 1. Loop Header & `MinShrinkScratch` Helpers -/

@[expose] public noncomputable def minShrinkLoopHdr (h : FullHdr) (conf : BitVec 64)
    (b : MinShrinkScratch) : FullHdr :=
  (minDfsHdrUpd (h.set_conflicts conf) b.mcl b.mcf b.ticks).set_res_sz b.resSz

private theorem loopHdr_tmp (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).tmp_lits = h.tmp_lits := by cases h; rfl
private theorem loopHdr_mark (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).mark = h.mark := by cases h; rfl
private theorem loopHdr_level (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).level = h.level := by cases h; rfl
private theorem loopHdr_reason (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).reason = h.reason := by cases h; rfl
private theorem loopHdr_trail (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).trail = h.trail := by cases h; rfl
private theorem loopHdr_tpos (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).trail_pos = h.trail_pos := by cases h; rfl
private theorem loopHdr_sstk (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).shrink_stk = h.shrink_stk := by cases h; rfl
private theorem loopHdr_arena (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).arena = h.arena := by cases h; rfl
private theorem loopHdr_wsort (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).wsort = h.wsort := by cases h; rfl
private theorem loopHdr_mclr (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).min_clr = h.min_clr := by cases h; rfl
private theorem loopHdr_cv (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).cur_vars = h.cur_vars := by cases h; rfl
private theorem loopHdr_mv (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).max_vars = h.max_vars := by cases h; rfl
private theorem loopHdr_cl (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).cur_level = h.cur_level := by cases h; rfl
private theorem loopHdr_te (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).trail_end = h.trail_end := by cases h; rfl
private theorem loopHdr_al (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).arena_len = h.arena_len := by cases h; rfl
private theorem loopHdr_ws2 (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).work_stk2 = h.work_stk2 := by cases h; rfl
private theorem loopHdr_mcl (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).min_clr_len = b.mcl := by cases h; rfl
private theorem loopHdr_mcf (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch) :
    (minShrinkLoopHdr h c b).min_clr_full = b.mcf := by cases h; rfl

private theorem loopHdr_dfs_compose (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (mcl' mcf' ticks' : BitVec 64) :
    minDfsHdrUpd (minShrinkLoopHdr h c b) mcl' mcf' ticks' =
      minShrinkLoopHdr h c { b with mcl := mcl', mcf := mcf', ticks := ticks' } := by
  cases h; rfl

private theorem loopHdr_set_resSz (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (ws' : List (BitVec 32)) (r' : BitVec 64) :
    (minShrinkLoopHdr h c b).set_res_sz r' =
      minShrinkLoopHdr h c { b with ws1 := ws', resSz := r' } := by
  cases h; rfl

private theorem loopHdr_markHdr (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (v : Nat) (tag : BitVec 8) :
    let st := minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks
    let h' := minMarkHdr st b.mrk v tag
    minMarkHdr (minShrinkLoopHdr h c b) b.mrk v tag =
      minShrinkLoopHdr h c
        { b with
          mrk := minMarkMrk st b.mrk v tag
          mclr := minMarkMclr st b.mrk b.mclr v tag
          mcl := h'.min_clr_len
          mcf := h'.min_clr_full } := by
  intro st h'
  have h1 : (minShrinkLoopHdr h c b).cur_vars = st.cur_vars := by cases h; rfl
  have h2 : (minShrinkLoopHdr h c b).min_clr_len = st.min_clr_len := by cases h; rfl
  dsimp only [minMarkHdr, h']
  rw [h1, h2]
  split
  · cases h; rfl
  · split
    · split <;> (cases h; rfl)
    · cases h; rfl

private theorem loopHdr_markMrk (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (v : Nat) (tag : BitVec 8) :
    minMarkMrk (minShrinkLoopHdr h c b) b.mrk v tag =
      minMarkMrk (minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks) b.mrk v tag := by
  have h1 : (minShrinkLoopHdr h c b).cur_vars =
      (minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks).cur_vars := by cases h; rfl
  dsimp only [minMarkMrk]; rw [h1]

private theorem loopHdr_markMclr (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (v : Nat) (tag : BitVec 8) :
    minMarkMclr (minShrinkLoopHdr h c b) b.mrk b.mclr v tag =
      minMarkMclr (minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks) b.mrk b.mclr v tag := by
  have h1 : (minShrinkLoopHdr h c b).cur_vars =
      (minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks).cur_vars := by cases h; rfl
  have h2 : (minShrinkLoopHdr h c b).min_clr_len =
      (minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks).min_clr_len := by cases h; rfl
  dsimp only [minMarkMclr]; rw [h1, h2]

private theorem loopHdr_bounds {b : MinShrinkScratch} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hlen : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10) (conf : BitVec 64) :
    MinBaseBounds (minShrinkLoopHdr h conf b) b.mrk b.mclr lvl rsns ws2 b.wsort ar trl vals :=
  ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le, hlen.mcl_le,
    by rw [hlen.mrk_len]; exact hbds.mrk_len, by rw [hlen.mclr_len]; exact hbds.mclr_len,
    hbds.lvl_len, hbds.rsns_len, hbds.ws2_len,
    by rw [hlen.wsort_len]; exact hbds.wsort_len, hbds.ar_len, hbds.trl_len, hbds.vals_len⟩

private theorem loopHdr_trailInv {F_cur} {h : FullHdr} {vals} {lvl rsns trl ar}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (conf : BitVec 64) (b : MinShrinkScratch) :
    MinTrailInv F_cur (minShrinkLoopHdr h conf b) vals lvl rsns trl ar :=
  { arena := by rw [loopHdr_cv, loopHdr_al]; exact htr.arena
    cur_level_le := by rw [loopHdr_cl, loopHdr_te]; exact htr.cur_level_le
    trail_lits_lt := by rw [loopHdr_te, loopHdr_cv]; exact htr.trail_lits_lt
    trail_vars_nodup := by rw [loopHdr_te]; exact htr.trail_vars_nodup
    vals_neg_iff := by rw [loopHdr_cv]; exact htr.vals_neg_iff
    trail_vals_true := by rw [loopHdr_te]; exact htr.trail_vals_true
    vals_pos_on_trail := by rw [loopHdr_cv, loopHdr_te]; exact htr.vals_pos_on_trail
    vals_lvl_le := by rw [loopHdr_cv, loopHdr_cl]; exact htr.vals_lvl_le
    vals_level0_sound := by rw [loopHdr_cv]; exact htr.vals_level0_sound
    reason_inv_below := by
      rw [loopHdr_te, loopHdr_cl, loopHdr_cv, loopHdr_al]; exact htr.reason_inv_below }

/-! ## 2. Loop AST Builders -/

public abbrev minShrinkMarkLoopExpr {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (h pTmp tlen : V i64) (k : Expr V C rs) : Expr V C rs :=
  .group (sig := [[i64]]) (fun Ls => .cons (fun i =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var tlen, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun off =>
       .let_ (Op.mk (.add i64) (.var pTmp, .var off.fst, ())) fun addr =>
       .load i32 (.var addr.fst) fun ld =>
       .let_ (Op.mk (.lshr i32) (.var ld, .imm 1, ())) fun sh =>
       .let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
       .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
         (.var h, .var sh.fst, .var t2.fst, ()) fun _ =>
       .let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
       .jump Ls.fst (.var i1.fst, ()))
      k) .nil) (fun Ls => .jump Ls.fst (.imm 0, ()))

public abbrev minShrinkAnaPushExpr {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (h pTmp cv beg : V i64) (Jout : C []) : Expr V C rs :=
  .let_ (Op.mk (.add i64) (.var h, .imm 848, ())) fun pWs1Addr =>
  .load i64 (.var pWs1Addr.fst) fun pWs1 =>
  .let_ (Op.mk (.mul i64) (.var beg, .imm 4, ())) fun boff =>
  .let_ (Op.mk (.add i64) (.var pTmp, .var boff.fst, ())) fun baddr =>
  .load i32 (.var baddr.fst) fun blit =>
  .let_ (Op.mk (.lshr i32) (.var blit, .imm 1, ())) fun uipv =>
  .group (sig := [[]]) (fun _Js => .cons (fun _ => .jump Jout ()) .nil) (fun Js =>
    .let_ (Op.mk (.zext 32 64) (.var uipv.fst, ())) fun uip64 =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var uip64.fst, .var cv, ())) fun hucv =>
    .jnz (.var hucv.fst)
      (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs1 =>
       .load i64 (.var prs1.fst) fun rsz1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var rsz1, .var cv, ())) fun hrc =>
       .jnz (.var hrc.fst)
         (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs2 =>
          .load i64 (.var prs2.fst) fun rsz2 =>
          .let_ (Op.mk (.mul i64) (.var rsz2, .imm 4, ())) fun roff =>
          .let_ (Op.mk (.add i64) (.var pWs1, .var roff.fst, ())) fun waddr =>
          .store (.var uipv.fst) (.var waddr.fst)
            (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs3 =>
             .load i64 (.var prs3.fst) fun rsz3 =>
             .let_ (Op.mk (.add i64) (.var rsz3, .imm 1, ())) fun rsz1p =>
             .let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs4 =>
             .store (.var rsz1p.fst) (.var prs4.fst) (.jump Js.fst ())))
         (.jump Js.fst ()))
      (.jump Js.fst ()))

public abbrev minShrinkMk2LoopExpr {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (h pTmp pLvl cv beg end_b : V i64) (Jout : C []) : Expr V C rs :=
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => .jump Jout ()) .nil) fun Jd =>
  .let_ (Op.mk (.add i64) (.var h, .imm 264, ())) fun pmd =>
  .load i64 (.var pmd.fst) fun md =>
  .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var md, .imm 0, ())) fun cmd =>
  .jnz (.var cmd.fst)
    (.group (sig := [[i64]]) (fun Lm => .cons (fun mk2 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var mk2.fst, .var end_b, ())) fun cmpm =>
      .jnz (.var cmpm.fst)
        (.let_ (Op.mk (.mul i64) (.var mk2.fst, .imm 4, ())) fun moff =>
         .let_ (Op.mk (.add i64) (.var pTmp, .var moff.fst, ())) fun maddr =>
         .load i32 (.var maddr.fst) fun mlit =>
         .let_ (Op.mk (.lshr i32) (.var mlit, .imm 1, ())) fun root_v =>
         .group (sig := [[]]) (fun _J => .cons (fun _ =>
           .let_ (Op.mk (.add i64) (.var mk2.fst, .imm 1, ())) fun mk21 =>
           .jump Lm.fst (.var mk21.fst, ())) .nil) fun Jn =>
         .let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_1 =>
         .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var rv64_1.fst, .var cv, ())) fun crv =>
         .jnz (.var crv.fst)
           (.let_ (Op.mk (.add i64) (.var h, .imm 88, ())) fun prsns =>
            .load i64 (.var prsns.fst) fun rsns_ptr =>
            .let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_2 =>
            .let_ (Op.mk (.mul i64) (.var rv64_2.fst, .imm 4, ())) fun roff =>
            .let_ (Op.mk (.add i64) (.var rsns_ptr, .var roff.fst, ())) fun raddr =>
            .load i32 (.var raddr.fst) fun rval =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rval, .imm 4294967295, ())) fun crsn =>
            .jnz (.var crsn.fst)
              (.let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_3 =>
               .let_ (Op.mk (.mul i64) (.var rv64_3.fst, .imm 4, ())) fun loff =>
               .let_ (Op.mk (.add i64) (.var pLvl, .var loff.fst, ())) fun laddr =>
               .load i32 (.var laddr.fst) fun rlvl =>
               .group (sig := [[]]) (fun _J2 => .cons (fun _ => .jump Jn.fst ()) .nil) fun J2 =>
               .group (sig := [[]]) (fun _Jor => .cons (fun _ =>
                 .group (sig := [[]]) (fun _J3 => .cons (fun _ => .jump J2.fst ()) .nil) fun J3 =>
                 .call "kissat_minimize_literal" (as := [i64, i32, .bool, .bool]) (bs := [.bool])
                   (.var h, .var mlit, .imm false, .imm true, ()) fun okd =>
                 .jnz (.var okd.fst)
                   (.let_ (Op.mk (.mul i64) (.var mk2.fst, .imm 4, ())) fun soff =>
                    .let_ (Op.mk (.add i64) (.var pTmp, .var soff.fst, ())) fun saddr =>
                    .store (@Arg.imm V i32 (4294967295 : BitVec 32)) (.var saddr.fst)
                      (.jump J3.fst ()))
                   (.jump J3.fst ())) .nil) fun Jor =>
               .let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_1 =>
               .let_ (Op.mk (.add i64) (.var h, .imm 768, ())) fun pmv =>
               .load i64 (.var pmv.fst) fun mv_val =>
               .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                 (.var rl64_1.fst, .var mv_val, ())) fun cmv =>
               .jnz (.var cmv.fst)
                 (.jump Jor.fst ())
                 (.let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_2 =>
                  .let_ (Op.mk (.add i64) (.var h, .imm 160, ())) fun pcl =>
                  .load i64 (.var pcl.fst) fun cl_val =>
                  .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                    (.var rl64_2.fst, .var cl_val, ())) fun ccl =>
                  .jnz (.var ccl.fst)
                    (.jump Jor.fst ())
                    (.let_ (Op.mk (.add i64) (.var h, .imm 856, ())) fun pws2 =>
                     .load i64 (.var pws2.fst) fun ws2_ptr =>
                     .let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_3 =>
                     .let_ (Op.mk (.mul i64) (.var rl64_3.fst, .imm 4, ())) fun uoff =>
                     .let_ (Op.mk (.add i64) (.var ws2_ptr, .var uoff.fst, ())) fun uaddr =>
                     .load i32 (.var uaddr.fst) fun uval =>
                     .let_ (Op.mk (.cmp .ugt i32 .bool rfl)
                       (.var uval, .imm 1, ())) fun cu =>
                     .jnz (.var cu.fst) (.jump Jor.fst ()) (.jump J2.fst ()))))
              (.jump Jn.fst ()))
           (.jump Jn.fst ()))
        (.jump Jd.fst ())) .nil)
      (fun Lm => .jump Lm.fst (.var beg, ())))
    (.jump Jd.fst ())

public abbrev minShrinkLoopExpr {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (h pTmp pLvl pTpos cv tlen : V i64) (k : Expr V C rs) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64]]) (fun Lbeg => .cons (fun beg =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var beg.fst, .var tlen, ())) fun cmpb =>
    .jnz (.var cmpb.fst)
      (.let_ (op64 (.mul i64) (.var beg.fst) (.imm 4)) fun bo1 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var bo1.fst)) fun ba1 =>
       .load i32 (.var ba1.fst) fun blit1 =>
       .let_ (Op.mk (.lshr i32) (.var blit1, .imm 1, ())) fun bv1 =>
       .let_ (Op.mk (.zext 32 64) (.var bv1.fst, ())) fun bv1_64 =>
       .let_ (op64 (.mul i64) (.var bv1_64.fst) (.imm 4)) fun lo1 =>
       .let_ (op64 (.add i64) (.var pLvl) (.var lo1.fst)) fun la1 =>
       .load i32 (.var la1.fst) fun blvl =>
       .let_ (op64 (.mul i64) (.var beg.fst) (.imm 4)) fun bo2 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var bo2.fst)) fun ba2 =>
       .load i32 (.var ba2.fst) fun blit2 =>
       .let_ (Op.mk (.lshr i32) (.var blit2, .imm 1, ())) fun bv2 =>
       .let_ (Op.mk (.zext 32 64) (.var bv2.fst, ())) fun bv2_64 =>
       .let_ (op64 (.mul i64) (.var bv2_64.fst) (.imm 4)) fun to1 =>
       .let_ (op64 (.add i64) (.var pTpos) (.var to1.fst)) fun ta1 =>
       .load i32 (.var ta1.fst) fun tpos0 =>
       .let_ (Op.mk (.zext 32 64) (.var tpos0, ())) fun max_tr0 =>
       .let_ (op64 (.add i64) (.var beg.fst) (.imm 1)) fun end_b0 =>
       .group (sig := [[i64, i64]]) (fun Lend => .cons (fun p30 =>
         .group (sig := [[]]) (fun _Jpost => .cons (fun _ =>
           .group (sig := [[]]) (fun _Jn => .cons (fun _ =>
             .jump Lbeg.fst (.var p30.snd.fst, ())) .nil) fun Jn =>
           .let_ (op64 (.sub i64) (.var p30.snd.fst) (.var beg.fst)) fun len_b =>
           .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var len_b.fst, .imm 2, ())) fun hge2 =>
           .jnz (.var hge2.fst)
             (.group (sig := [[]]) (fun _Jb => .cons (fun _ => .jump Jn.fst ()) .nil) fun Jb =>
              .call "kissat_shrink_block" (as := [i64, i64, i64, i32, i64])
                (bs := [.bool])
                (.var h, .var beg.fst, .var p30.snd.fst, .var blvl, .var p30.fst, ()) fun okb =>
              .jnz (.var okb.fst)
                (minShrinkAnaPushExpr h pTmp cv beg.fst Jb.fst)
                (minShrinkMk2LoopExpr h pTmp pLvl cv beg.fst p30.snd.fst Jb.fst))
             (.jump Jn.fst ())) .nil) fun Jp =>
         .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p30.snd.fst, .var tlen, ())) fun cmpe =>
         .jnz (.var cmpe.fst)
           (.let_ (op64 (.mul i64) (.var p30.snd.fst) (.imm 4)) fun eo1 =>
            .let_ (op64 (.add i64) (.var pTmp) (.var eo1.fst)) fun ea1 =>
            .load i32 (.var ea1.fst) fun elit1 =>
            .let_ (Op.mk (.lshr i32) (.var elit1, .imm 1, ())) fun ev1 =>
            .let_ (Op.mk (.zext 32 64) (.var ev1.fst, ())) fun ev1_64 =>
            .let_ (op64 (.mul i64) (.var ev1_64.fst) (.imm 4)) fun elo1 =>
            .let_ (op64 (.add i64) (.var pLvl) (.var elo1.fst)) fun ela1 =>
            .load i32 (.var ela1.fst) fun elvl =>
            .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var elvl, .var blvl, ())) fun heql =>
            .jnz (.var heql.fst)
              (.let_ (op64 (.mul i64) (.var p30.snd.fst) (.imm 4)) fun eo2 =>
               .let_ (op64 (.add i64) (.var pTmp) (.var eo2.fst)) fun ea2 =>
               .load i32 (.var ea2.fst) fun elit2 =>
               .let_ (Op.mk (.lshr i32) (.var elit2, .imm 1, ())) fun ev2 =>
               .let_ (Op.mk (.zext 32 64) (.var ev2.fst, ())) fun ev2_64 =>
               .let_ (op64 (.mul i64) (.var ev2_64.fst) (.imm 4)) fun eto1 =>
               .let_ (op64 (.add i64) (.var pTpos) (.var eto1.fst)) fun eta1 =>
               .load i32 (.var eta1.fst) fun etpos =>
               .let_ (Op.mk (.zext 32 64) (.var etpos, ())) fun tp =>
               .group (sig := [[i64]]) (fun _Jmx => .cons (fun mtr =>
                 .let_ (op64 (.add i64) (.var p30.snd.fst) (.imm 1)) fun e1 =>
                 .jump Lend.fst (.var mtr.fst, .var e1.fst, ())) .nil) fun Jm =>
               .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var tp.fst, .var p30.fst, ())) fun hgt =>
               .jnz (.var hgt.fst) (.jump Jm.fst (.var tp.fst, ()))
                 (.jump Jm.fst (.var p30.fst, ())))
              (.jump Jp.fst ()))
           (.jump Jp.fst ())) .nil)
         (fun Lend => .jump Lend.fst (.var max_tr0.fst, .var end_b0.fst, ())))
      k) .nil) (fun Lbeg => .jump Lbeg.fst (.imm 1, ()))

/-! ## 3. Initial Mark Loop, Push Helper & Fallback DFS Loop WPs -/

public theorem minShrink_mark_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {conf_bv ot_bv : BitVec 64} {orig_tlen : Nat}
    {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htmp_len : tmp_s.length = tmp0.length)
    (hot_bv : ot_bv.toNat = orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hlits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hno8 : ∀ w < h.cur_vars.toNat, (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hmin0 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      0 0#64 vals mrk0 mclr0 trl lvl rsns ar [])
    (hm : (Eq ((minShrinkLoopHdr h conf_bv
        ⟨tmp_s, mrk0, mclr0, sstk0, wsort0, ws10, 0#64, 0#64,
          h.search_ticks, h.res_sz⟩).At hp) ⋆
      array (t := i32) h.tmp_lits tmp_s ⋆ array (t := i8) h.mark mrk0 ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.wsort wsort0 ⋆
      array (t := i32) h.min_clr mclr0 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 ws10 ⋆ R) m)
    (hk : ∀ (b1 : MinShrinkScratch) m1,
      b1.tmp = tmp_s → b1.sstk = sstk0 → b1.wsort = wsort0 → b1.ws1 = ws10 →
      b1.ticks = h.search_ticks → b1.resSz = h.res_sz →
      b1.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 →
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        b1.mcl.toNat b1.mcf vals b1.mrk b1.mclr trl lvl rsns ar
        ((tmp_s.take orig_tlen).map BitVec.toNat) →
      (∀ w < h.cur_vars.toNat, (b1.mrk[w]?.getD 0#8 &&& 8#8) = 0#8) →
      (∀ w, h.cur_vars.toNat ≤ w → b1.mrk[w]? = mrk0[w]?) →
      (∀ j < orig_tlen, (b1.mrk[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) →
      (Eq ((minShrinkLoopHdr h conf_bv b1).At hp) ⋆
       array (t := i32) h.tmp_lits b1.tmp ⋆ array (t := i8) h.mark b1.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk b1.sstk ⋆ array (t := i32) h.wsort b1.wsort ⋆
       array (t := i32) h.min_clr b1.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 b1.ws1 ⋆ R) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (minShrinkMarkLoopExpr hp h.tmp_lits ot_bv k) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  let b0 : MinShrinkScratch := ⟨tmp_s, mrk0, mclr0, sstk0, wsort0, ws10, 0#64, 0#64,
    h.search_ticks, h.res_sz⟩
  have hb0_len : b0.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 :=
    ⟨htmp_len, rfl, rfl, Nat.zero_le _, rfl, rfl, rfl⟩
  dsimp only [minShrinkMarkLoopExpr]
  refine wp_loop_group (ts := [i64]) (fun n (i_bv, ()) m_i =>
      n = orig_tlen - i_bv.toNat ∧ i_bv.toNat ≤ orig_tlen ∧
      ∃ bi : MinShrinkScratch,
        bi.tmp = tmp_s ∧ bi.sstk = sstk0 ∧ bi.wsort = wsort0 ∧ bi.ws1 = ws10 ∧
        bi.ticks = h.search_ticks ∧ bi.resSz = h.res_sz ∧
        bi.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 ∧
        MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
          bi.mcl.toNat bi.mcf vals bi.mrk bi.mclr trl lvl rsns ar
          ((tmp_s.take i_bv.toNat).map BitVec.toNat) ∧
        (∀ w < h.cur_vars.toNat, (bi.mrk[w]?.getD 0#8 &&& 8#8) = 0#8) ∧
        (∀ w, h.cur_vars.toNat ≤ w → bi.mrk[w]? = mrk0[w]?) ∧
        (∀ j < i_bv.toNat, (bi.mrk[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
        (Eq ((minShrinkLoopHdr h conf_bv bi).At hp) ⋆
         array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i8) h.mark bi.mrk ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk bi.sstk ⋆ array (t := i32) h.wsort bi.wsort ⋆
         array (t := i32) h.min_clr bi.mclr ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.work_stk1 bi.ws1 ⋆ R) m_i) ?_ ?_
  · rintro L _n_i ⟨i_bv, ⟨⟩⟩ m_i hL ⟨rfl, hi_le, bi, hbt, hbs, hbw, hbw1, hbtk, hbr, hblen,
        hmin_i, hno8_i, hab_i, hdone_i, hm_i⟩
    rw [Blocks.get_here]
    have hLw : Unit → _ := fun () => hL; clear hL
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i_bv.toNat < orig_tlen := by
            have : i_bv.toNat < ot_bv.toNat := by assumption
            omega
          have hi4 : (i_bv * 4#64).toNat / 4 = i_bv.toNat := by bv_omega
          have hi_bd : (i_bv * 4#64).toNat / 4 < bi.tmp.length := by
            rw [hi4, hblen.tmp_len]; omega
          have hi_arr : i_bv.toNat < bi.tmp.length := by rw [hblen.tmp_len]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMm
              have hget_bi : bi.tmp[(i_bv * 4#64).toNat / 4]'hi_bd = bi.tmp[i_bv.toNat]'hi_arr := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem hi_bd,
                  ← List.getElem?_eq_getElem hi_arr, hi4]
              have hv_nat_eq : (bi.tmp[(i_bv * 4#64).toNat / 4]'hi_bd >>> 1).toNat =
                  (bi.tmp[i_bv.toNat]'hi_arr >>> 1).toNat :=
                congrArg (fun x : BitVec 32 => (x >>> 1).toNat) hget_bi
              have hm_cv_len : h.cur_vars.toNat ≤ bi.mrk.length := by
                rw [hblen.mrk_len]; exact le_trans hcv hbds.mrk_len
              have hmc_cv_len : h.cur_vars.toNat ≤ bi.mclr.length := by
                rw [hblen.mclr_len]; exact le_trans hcv hbds.mclr_len
              let h_cur := minShrinkLoopHdr h conf_bv bi
              refine ⟨h_cur, bi.mrk, bi.mclr,
                array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i32) h.level lvl ⋆
                array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
                array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.shrink_stk bi.sstk ⋆
                array (t := i32) h.wsort bi.wsort ⋆ array (t := i32) h.arena ar ⋆
                array (t := i32) h.work_stk1 bi.ws1 ⋆ R,
                by rw [loopHdr_cv]; exact lt_trans (lt_of_le_of_lt hcv hmv31) (by decide),
                by rw [loopHdr_cv]; exact hm_cv_len, by rw [loopHdr_cv]; exact hmc_cv_len,
                by rw [loopHdr_mark, loopHdr_mclr]; framecalc,
                fun m_1 hm_1 => ?_⟩
              have hstep := minShrink_mark_step hbds htr hblen htmp0_len hot_le hi_lt
                (by rw [hbt]; exact hlits) (by rw [hbt]; exact hmin_i) hno8_i hab_i
                (by rw [hbt]; exact hdone_i) (conf := conf_bv)
              obtain ⟨_hv_lt, hlen_mrk, hlen_mclr, hmcl_le, hmin', hno8', hab', hdone'⟩ := hstep
              let st := minDfsHdrUpd (h.set_conflicts conf_bv) bi.mcl bi.mcf bi.ticks
              let h'_st := minMarkHdr st bi.mrk (bi.tmp[i_bv.toNat]'hi_arr >>> 1).toNat 2#8
              let b' : MinShrinkScratch :=
                { bi with
                  mrk := minMarkMrk st bi.mrk (bi.tmp[i_bv.toNat]'hi_arr >>> 1).toNat 2#8
                  mclr := minMarkMclr st bi.mrk bi.mclr (bi.tmp[i_bv.toNat]'hi_arr >>> 1).toNat 2#8
                  mcl := h'_st.min_clr_len
                  mcf := h'_st.min_clr_full }
              rw [hv_nat_eq] at hm_1
              rw [loopHdr_mark, loopHdr_mclr, loopHdr_markHdr, loopHdr_markMrk, loopHdr_markMclr]
                at hm_1
              have hi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 := by bv_omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hLw () (orig_tlen - (i_bv.toNat + 1)) (i_bv + 1#64, ()) m_1 (by omega)
                    ⟨by rw [hi1], by rw [hi1]; omega, b', hbt, hbs, hbw, hbw1, hbtk, hbr,
                      ⟨by rw [hbt]; exact htmp_len, hlen_mrk, hlen_mclr, hmcl_le,
                        by rw [hbs], by rw [hbw], by rw [hbw1]⟩,
                      by rw [hi1, ← hbt]; exact hmin', hno8', hab',
                      by rw [hi1, ← hbt]; exact hdone', ?_⟩
                  dsimp only [b']; framecalc
      · ftactic =>
          have hi_eq : i_bv.toNat = orig_tlen := by
            have : ¬ (i_bv.toNat < ot_bv.toNat) := by assumption
            omega
          rw [hi_eq] at hmin_i hdone_i
          exact hk bi m_i hbt hbs hbw hbw1 hbtk hbr hblen hmin_i hno8_i hab_i hdone_i hm_i
  · intro L hL
    exact hL orig_tlen (0#64, ()) m ⟨rfl, Nat.zero_le _, b0, rfl, rfl, rfl, rfl, rfl, rfl,
      hb0_len,
      by dsimp only [b0]; rw [show (0#64).toNat = 0 from rfl, List.take_zero, List.map_nil]
         exact hmin0,
      hno8, fun _ _ => rfl, fun _ hj => by simp at hj, hm⟩

public theorem minShrink_ana_push_wp {Γ : Env} {h : FullHdr} {hp cv_bv beg_bv : BitVec 64}
    {lvl rsns trl tpos ar : List (BitVec 32)}
    {tmp0 : List (BitVec 32)} {_mrk0 : List (BitVec 8)}
    {_mclr0 _sstk0 _wsort0 ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {conf_bv : BitVec 64} {b : MinShrinkScratch}
    {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {Jout : Cont []}
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv31 : h.max_vars.toNat < 2 ^ 31)
    (htmp_len : b.tmp.length = tmp0.length) (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hws1_len : b.ws1.length = ws10.length) (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (hbeg_lt : beg_bv.toNat < orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hm : (Eq ((minShrinkLoopHdr h conf_bv b).At hp) ⋆
      array (t := i32) h.tmp_lits b.tmp ⋆ array (t := i8) h.mark b.mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.wsort b.wsort ⋆
      array (t := i32) h.min_clr b.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 b.ws1 ⋆ R) m)
    (hJ : ∀ (ws' : List (BitVec 32)) (resSz' : BitVec 64) m',
      ws'.length = ws10.length →
      (Eq ((minShrinkLoopHdr h conf_bv { b with ws1 := ws', resSz := resSz' }).At hp) ⋆
       array (t := i32) h.tmp_lits b.tmp ⋆ array (t := i8) h.mark b.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.wsort b.wsort ⋆
       array (t := i32) h.min_clr b.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 ws' ⋆ R) m' →
      wp Γ Q X (.jump Jout ()) m') :
    wp Γ Q X (minShrinkAnaPushExpr hp h.tmp_lits cv_bv beg_bv Jout) m := by
  have hbeg4 : (beg_bv * 4#64).toNat / 4 = beg_bv.toNat := by bv_omega
  have hbeg_bd : (beg_bv * 4#64).toNat / 4 < b.tmp.length := by
    rw [hbeg4, htmp_len]; omega
  dsimp only [minShrinkAnaPushExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun () m_j => ∃ ws' resSz',
        ws'.length = ws10.length ∧
        (Eq ((minShrinkLoopHdr h conf_bv { b with ws1 := ws', resSz := resSz' }).At hp) ⋆
         array (t := i32) h.tmp_lits b.tmp ⋆ array (t := i8) h.mark b.mrk ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.wsort b.wsort ⋆
         array (t := i32) h.min_clr b.mclr ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.work_stk1 ws' ⋆ R) m_j) ?_ ?_
      · rintro _ ⟨⟩ m_j ⟨ws', resSz', hwl, hm_j⟩
        rw [Blocks.get_here]; exact hJ ws' resSz' m_j hwl hm_j
      · intro Js hJs
        have hJsw : Unit → _ := fun () => hJs; clear hJs
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrs_cv : b.resSz.toNat < h.cur_vars.toNat := by
                have : b.resSz.toNat < cv_bv.toNat := by assumption
                omega
              have hrs4 : (b.resSz * 4#64).toNat / 4 = b.resSz.toNat := by bv_omega
              have hrs_bd : (b.resSz * 4#64).toNat / 4 < b.ws1.length := by
                rw [hrs4, hws1_len]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJsw () () _
                    ⟨b.ws1.set ((b.resSz * 4#64).toNat / 4)
                        (b.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1),
                      b.resSz + 1#64, by simp [hws1_len],
                      by rw [← loopHdr_set_resSz]; framecalc⟩
          · ftactic => exact hJsw () () m ⟨b.ws1, b.resSz, hws1_len, hm⟩
          · ftactic => exact hJsw () () m ⟨b.ws1, b.resSz, hws1_len, hm⟩

public theorem minShrink_mk2_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv beg_bv end_bv conf_bv : BitVec 64} {blvl : BitVec 32}
    {b : MinShrinkScratch}
    {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {Jout : Cont []}
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hs_nosent : ∀ k < orig_tlen, tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hblk_lvl : ∀ j, beg_bv.toNat ≤ j → j < end_bv.toNat →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg_bv.toNat end_bv.toNat beg_bv.toNat b)
    (hm : (Eq ((minShrinkLoopHdr h conf_bv b).At hp) ⋆
      array (t := i32) h.tmp_lits b.tmp ⋆ array (t := i8) h.mark b.mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort b.wsort ⋆
      array (t := i32) h.min_clr b.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 b.ws1 ⋆ R) m)
    (hJ : ∀ (b' : MinShrinkScratch) m',
      b'.sstk = b.sstk → b'.ws1 = b.ws1 → b'.resSz = b.resSz →
      MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
        orig_tlen blvl beg_bv.toNat end_bv.toNat end_bv.toNat b' →
      (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
       array (t := i32) h.tmp_lits b'.tmp ⋆ array (t := i8) h.mark b'.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk b'.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.wsort b'.wsort ⋆
       array (t := i32) h.min_clr b'.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m' →
      wp Γ Q X (.jump Jout ()) m') :
    wp Γ Q X (minShrinkMk2LoopExpr hp h.tmp_lits h.level cv_bv beg_bv end_bv Jout) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  dsimp only [minShrinkMk2LoopExpr]
  refine wp_join_group (ts := []) (fun () m_d =>
      ∃ b' : MinShrinkScratch,
        b'.sstk = b.sstk ∧ b'.ws1 = b.ws1 ∧ b'.resSz = b.resSz ∧
        MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
          orig_tlen blvl beg_bv.toNat end_bv.toNat end_bv.toNat b' ∧
        (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
         array (t := i32) h.tmp_lits b'.tmp ⋆ array (t := i8) h.mark b'.mrk ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk b'.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.wsort b'.wsort ⋆
         array (t := i32) h.min_clr b'.mclr ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_d)
    (fun _ ⟨⟩ m_d ⟨b', hbs', hbw1', hbr', hinv', hm'⟩ => by
      rw [Blocks.get_here]; exact hJ b' m_d hbs' hbw1' hbr' hinv' hm') ?_
  intro Jd hJd
  have hJdw : Unit → _ := fun () => hJd; clear hJd
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_group (ts := [i64]) (fun n (mk2_bv, ()) m_i =>
            n = end_bv.toNat - mk2_bv.toNat ∧ beg_bv.toNat ≤ mk2_bv.toNat ∧
            mk2_bv.toNat ≤ end_bv.toNat ∧
            ∃ bi : MinShrinkScratch,
              bi.sstk = b.sstk ∧ bi.ws1 = b.ws1 ∧ bi.resSz = b.resSz ∧
              MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
                orig_tlen blvl beg_bv.toNat end_bv.toNat mk2_bv.toNat bi ∧
              (Eq ((minShrinkLoopHdr h conf_bv bi).At hp) ⋆
               array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i8) h.mark bi.mrk ⋆
               array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
               array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
               array (t := i32) h.shrink_stk bi.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
               array (t := i32) h.wsort bi.wsort ⋆
               array (t := i32) h.min_clr bi.mclr ⋆ array (t := i32) h.arena ar ⋆
               array (t := i32) h.work_stk1 bi.ws1 ⋆ R) m_i) ?_ ?_
        · rintro Lm _n_i ⟨mk2_bv, ⟨⟩⟩ m_i hLm ⟨rfl, hbm, hme, bi, hbs, hbw1, hbr, hinv_i, hm_i⟩
          rw [Blocks.get_here]
          have hLmw : Unit → _ := fun () => hLm; clear hLm
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hmk_lt : mk2_bv.toNat < end_bv.toNat := by assumption
                have hel := hinv_i.end_le
                have hbg1 := hinv_i.beg_ge1
                have hmk4 : (mk2_bv * 4#64).toNat / 4 = mk2_bv.toNat := by bv_omega
                have hmk_bd : (mk2_bv * 4#64).toNat / 4 < bi.tmp.length := by
                  rw [hmk4, hinv_i.len.tmp_len]; omega
                have hmk_arr : mk2_bv.toNat < bi.tmp.length := by rw [hinv_i.len.tmp_len]; omega
                have hmk_eq_s : bi.tmp[mk2_bv.toNat]? = tmp_s[mk2_bv.toNat]? :=
                  hinv_i.tail_eq mk2_bv.toNat (le_refl _) (by omega)
                have hmk_ne : bi.tmp[mk2_bv.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                  rw [hmk_eq_s]; exact hs_nosent mk2_bv.toNat (by omega)
                obtain ⟨hl2v, hval_eq, _⟩ := hinv_i.kept_lits mk2_bv.toNat (by omega) hmk_ne
                have hlvl_bd := hinv_i.kept_lvls mk2_bv.toNat (by omega) (by omega) hmk_ne
                have hget : bi.tmp[mk2_bv.toNat]?.getD 0#32 = bi.tmp[mk2_bv.toNat]'hmk_arr := by
                  rw [List.getElem?_eq_getElem hmk_arr, Option.getD_some]
                rw [hget] at hl2v hval_eq hlvl_bd
                have hmlit_eq : bi.tmp[(mk2_bv * 4#64).toNat / 4]'hmk_bd =
                    bi.tmp[mk2_bv.toNat]'hmk_arr := by
                  rw [← Option.some_inj, ← List.getElem?_eq_getElem hmk_bd,
                    ← List.getElem?_eq_getElem hmk_arr, hmk4]
                have hskip_inv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0
                    wsort0 ar trl ws10 orig_tlen blvl beg_bv.toNat end_bv.toNat
                    (mk2_bv.toNat + 1) bi := by
                  have hstep0 := minDfs_step_false (ticks' := bi.ticks) hinv_i hmk_lt hblk_lvl
                    rfl rfl hinv_i.len.mcl_le rfl (fun _ _ h => h) (fun _ _ => rfl)
                    (fun _ _ => rfl) hinv_i.min_inv
                  have hbi_eq :
                      { bi with
                        mrk := bi.mrk, mclr := bi.mclr, wsort := bi.wsort,
                        mcl := bi.mcl, mcf := bi.mcf, ticks := bi.ticks } = bi := by
                    cases bi; rfl
                  rwa [hbi_eq] at hstep0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := []) (fun () m_n =>
                        ∃ b' : MinShrinkScratch,
                          b'.sstk = b.sstk ∧ b'.ws1 = b.ws1 ∧ b'.resSz = b.resSz ∧
                          MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0
                            ar trl ws10 orig_tlen blvl beg_bv.toNat end_bv.toNat
                            (mk2_bv.toNat + 1) b' ∧
                          (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
                           array (t := i32) h.tmp_lits b'.tmp ⋆ array (t := i8) h.mark b'.mrk ⋆
                           array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                           array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                           array (t := i32) h.shrink_stk b'.sstk ⋆
                           array (t := i32) h.work_stk2 ws2 ⋆
                           array (t := i32) h.wsort b'.wsort ⋆
                           array (t := i32) h.min_clr b'.mclr ⋆ array (t := i32) h.arena ar ⋆
                           array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_n) ?_ ?_
                    · rintro _ ⟨⟩ m_n ⟨b', hbs', hbw1', hbr', hinv', hm'⟩
                      rw [Blocks.get_here]
                      have hmk1 : (mk2_bv + 1#64).toNat = mk2_bv.toNat + 1 := by bv_omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hLmw () (end_bv.toNat - (mk2_bv.toNat + 1)) (mk2_bv + 1#64, ()) m_n
                            (by omega) ⟨by rw [hmk1], by rw [hmk1]; omega, by rw [hmk1]; omega,
                              b', hbs', hbw1', hbr', by rw [hmk1]; exact hinv', hm'⟩
                    · intro Jn hJn
                      have hJnw : Unit → _ := fun () => hJn; clear hJn
                      let root_v : BitVec 32 :=
                        bi.tmp[(mk2_bv * 4#64).toNat / 4]'hmk_bd >>> (1#32 : BitVec 32)
                      have hrv_lt : root_v.toNat < h.cur_vars.toNat := by
                        dsimp only [root_v]; rw [hmlit_eq, Common.bv32_lshr1_toNat]; omega
                      have hrv_rsn_bd :
                          ((bi.tmp[(mk2_bv * 4#64).toNat / 4]'hmk_bd >>>
                            (OfNat.ofNat 1 : BitVec 32)).setWidth 64 * 4#64).toNat / 4 <
                            rsns.length := by
                        change (root_v.setWidth 64 * 4#64).toNat / 4 < rsns.length
                        have := hbds.rsns_len; bv_omega
                      have hrv_lvl_bd :
                          ((bi.tmp[(mk2_bv * 4#64).toNat / 4]'hmk_bd >>>
                            (OfNat.ofNat 1 : BitVec 32)).setWidth 64 * 4#64).toNat / 4 <
                            lvl.length := by
                        change (root_v.setWidth 64 * 4#64).toNat / 4 < lvl.length
                        have := hbds.lvl_len; bv_omega
                      dsimp only [minShrinkLoopHdr, minDfsHdrUpd] at hm_i
                      have hpack : (Eq ((((((h.set_conflicts conf_bv).set_min_clr_len
                          bi.mcl).set_min_clr_full bi.mcf).set_search_ticks
                          bi.ticks).set_res_sz bi.resSz).At hp) ⋆
                          array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i8) h.mark bi.mrk ⋆
                          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                          array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                          array (t := i32) h.shrink_stk bi.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                          array (t := i32) h.wsort bi.wsort ⋆
                          array (t := i32) h.min_clr bi.mclr ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i32) h.work_stk1 bi.ws1 ⋆ R) =
                          (Eq ((minShrinkLoopHdr h conf_bv bi).At hp) ⋆
                          array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i8) h.mark bi.mrk ⋆
                          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                          array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                          array (t := i32) h.shrink_stk bi.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                          array (t := i32) h.wsort bi.wsort ⋆
                          array (t := i32) h.min_clr bi.mclr ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i32) h.work_stk1 bi.ws1 ⋆ R) := rfl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_group (ts := []) (fun () m_2 =>
                                ∃ b' : MinShrinkScratch,
                                  b'.sstk = b.sstk ∧ b'.ws1 = b.ws1 ∧ b'.resSz = b.resSz ∧
                                  MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0
                                    wsort0 ar trl ws10 orig_tlen blvl beg_bv.toNat end_bv.toNat
                                    (mk2_bv.toNat + 1) b' ∧
                                  (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
                                   array (t := i32) h.tmp_lits b'.tmp ⋆
                                   array (t := i8) h.mark b'.mrk ⋆
                                   array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                                   array (t := i32) h.trail trl ⋆
                                   array (t := i32) h.trail_pos tpos ⋆
                                   array (t := i32) h.shrink_stk b'.sstk ⋆
                                   array (t := i32) h.work_stk2 ws2 ⋆
                                   array (t := i32) h.wsort b'.wsort ⋆
                                   array (t := i32) h.min_clr b'.mclr ⋆
                                   array (t := i32) h.arena ar ⋆
                                   array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_2)
                              (fun _ ⟨⟩ m_2 h2 => by rw [Blocks.get_here]; exact hJnw () () m_2 h2)
                              ?_
                            intro J2 hJ2
                            have hJ2w : Unit → _ := fun () => hJ2; clear hJ2
                            refine wp_join_group (ts := []) (fun () m_or => m_or = m_i)
                              ?_ ?_
                            · rintro _ ⟨⟩ m_or rfl
                              rw [Blocks.get_here]
                              rw [hpack] at hm_i
                              refine wp_join_group (ts := []) (fun () m_3 =>
                                  ∃ b' : MinShrinkScratch,
                                    b'.sstk = b.sstk ∧ b'.ws1 = b.ws1 ∧ b'.resSz = b.resSz ∧
                                    MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns
                                      sstk0 wsort0 ar trl ws10 orig_tlen blvl beg_bv.toNat
                                      end_bv.toNat (mk2_bv.toNat + 1) b' ∧
                                    (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
                                     array (t := i32) h.tmp_lits b'.tmp ⋆
                                     array (t := i8) h.mark b'.mrk ⋆
                                     array (t := i32) h.level lvl ⋆
                                     array (t := i32) h.reason rsns ⋆
                                     array (t := i32) h.trail trl ⋆
                                     array (t := i32) h.trail_pos tpos ⋆
                                     array (t := i32) h.shrink_stk b'.sstk ⋆
                                     array (t := i32) h.work_stk2 ws2 ⋆
                                     array (t := i32) h.wsort b'.wsort ⋆
                                     array (t := i32) h.min_clr b'.mclr ⋆
                                     array (t := i32) h.arena ar ⋆
                                     array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_3)
                                (fun _ ⟨⟩ m_3 h3 => by
                                  rw [Blocks.get_here]; exact hJ2w () () m_3 h3) ?_
                              intro J3 hJ3
                              have hJ3w : Unit → _ := fun () => hJ3; clear hJ3
                              apply wp_call_of_spec
                              dsimp only [LeanQbe.T.vals, Arg.val]; apply hDfs
                              let h_cur := minShrinkLoopHdr h conf_bv bi
                              refine ⟨F_cur, h_cur, vals, bi.mrk, bi.mclr, lvl, rsns, ws2,
                                bi.wsort, ar, trl, activeTmpLits bi.tmp orig_tlen,
                                array (t := i32) h.tmp_lits bi.tmp ⋆ array (t := i32) h.trail trl ⋆
                                array (t := i32) h.trail_pos tpos ⋆
                                array (t := i32) h.shrink_stk bi.sstk ⋆
                                array (t := i32) h.work_stk1 bi.ws1 ⋆ R,
                                ⟨loopHdr_bounds hbds hinv_i.len conf_bv,
                                  loopHdr_trailInv htr conf_bv bi,
                                  by rw [loopHdr_cv, loopHdr_cl, loopHdr_te, loopHdr_al,
                                      loopHdr_mcl, loopHdr_mcf]; exact hinv_i.min_inv,
                                  by rw [loopHdr_cv, hmlit_eq]; exact hl2v,
                                  by rw [hmlit_eq]; exact hval_eq,
                                  by rw [loopHdr_cl, hmlit_eq]; exact hlvl_bd.2,
                                  fun v hv _ => by rw [loopHdr_cv] at hv; exact hinv_i.no8 v hv⟩,
                                by rw [hmlit_eq]; exact hlvl_bd.1,
                                by rw [loopHdr_reason, loopHdr_mark, loopHdr_level, loopHdr_arena,
                                    loopHdr_wsort, loopHdr_ws2, loopHdr_mclr]; framecalc,
                                fun ok_d mrk_d mclr_d wsort_d mcl_d mcf_d ticks_d m_d
                                  hpost_d hok_d hm_d => ?_⟩
                              rw [loopHdr_dfs_compose] at hm_d
                              rw [loopHdr_reason, loopHdr_mark, loopHdr_level, loopHdr_arena,
                                loopHdr_wsort, loopHdr_ws2, loopHdr_mclr] at hm_d
                              have hmrk_len_d : mrk_d.length = bi.mrk.length := hpost_d.mrk_len
                              have hmclr_len_d : mclr_d.length = bi.mclr.length := hpost_d.mclr_len
                              have hw_len_d : wsort_d.length = bi.wsort.length := hpost_d.wsort_len
                              have hmcl_le_d : mcl_d.toNat ≤ h.max_vars.toNat := hpost_d.mcl_le
                              have hab_d : ∀ w, h.cur_vars.toNat ≤ w → mrk_d[w]? = bi.mrk[w]? :=
                                fun w hw => hpost_d.mrk_hi_pres w (by rw [loopHdr_cv]; exact hw)
                              have hm2_d : ∀ w < h.cur_vars.toNat,
                                  (bi.mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
                                  (mrk_d[w]?.getD 0#8 &&& 2#8) ≠ 0#8 :=
                                fun w hw => hpost_d.bit2_mono w (by rw [loopHdr_cv]; exact hw)
                              have hbit8_d : ∀ w < h.cur_vars.toNat,
                                  (mrk_d[w]?.getD 0#8 &&& 8#8) = (bi.mrk[w]?.getD 0#8 &&& 8#8) :=
                                fun w hw => hpost_d.bit8_pres w (by rw [loopHdr_cv]; exact hw)
                              have hmin_d : MinMarkInv h.cur_vars.toNat h.cur_level.toNat
                                  h.trail_end.toNat h.arena_len.toNat mcl_d.toNat mcf_d vals mrk_d
                                  mclr_d trl lvl rsns ar (activeTmpLits bi.tmp orig_tlen) := by
                                have := hpost_d.min_inv
                                rwa [loopHdr_cv, loopHdr_cl, loopHdr_te, loopHdr_al] at this
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hok_true : ok_d = true := by assumption
                                    let bd : MinShrinkScratch :=
                                      { bi with
                                        mrk := mrk_d, mclr := mclr_d, wsort := wsort_d,
                                        mcl := mcl_d, mcf := mcf_d, ticks := ticks_d }
                                    have hroot_min : ∀ keep',
                                        (∀ l ∈ activeTmpLits bi.tmp orig_tlen,
                                          l = (bi.tmp[mk2_bv.toNat]?.getD 0#32).toNat ∨
                                          l ∈ keep') →
                                        MinMarkInv h.cur_vars.toNat h.cur_level.toNat
                                          h.trail_end.toNat h.arena_len.toNat mcl_d.toNat mcf_d
                                          vals mrk_d mclr_d trl lvl rsns ar keep' := by
                                      intro keep' hsub
                                      have := (hok_d hok_true).1 keep' fun l hl => by
                                        rcases hsub l hl with rfl | hmem
                                        · left; rw [hget]; exact congrArg BitVec.toNat hmlit_eq.symm
                                        · exact Or.inr hmem
                                      rwa [loopHdr_cv, loopHdr_cl, loopHdr_te, loopHdr_al] at this
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine hJ3w () () _
                                          ⟨{ bd with tmp := bi.tmp.set mk2_bv.toNat 0xFFFFFFFF#32 },
                                          hbs, hbw1, hbr,
                                          minDfs_step_true htmp0_len hcv hot_le htr hinv_i hmk_lt
                                            hmrk_len_d hmclr_len_d hmcl_le_d hw_len_d hm2_d hbit8_d
                                            hab_d hroot_min, ?_⟩
                                        dsimp only [bd]; rw [← hmk4]; framecalc
                                · ftactic =>
                                    exact hJ3w () () m_d ⟨{ bi with
                                        mrk := mrk_d, mclr := mclr_d, wsort := wsort_d,
                                        mcl := mcl_d, mcf := mcf_d, ticks := ticks_d },
                                      hbs, hbw1, hbr,
                                      minDfs_step_false hinv_i hmk_lt hblk_lvl hmrk_len_d
                                        hmclr_len_d hmcl_le_d hw_len_d hm2_d hbit8_d hab_d hmin_d,
                                      by framecalc⟩
                            · intro Jor hJor
                              let rlvl := lvl[((bi.tmp[(mk2_bv * 4#64).toNat / 4]'hmk_bd >>>
                                (OfNat.ofNat 1 : BitVec 32)).setWidth 64 *
                                4#64).toNat / 4]'hrv_lvl_bd
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic => rfl
                                · ftactic =>
                                    have hrl_mv : (rlvl.setWidth 64).toNat < h.max_vars.toNat := by
                                      dsimp only [rlvl]; grind
                                    have hrl_ws2 : (rlvl.setWidth 64 * 4#64).toNat / 4 <
                                        ws2.length := by
                                      have := hbds.ws2_len; bv_omega
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => rfl
                                      · ftactic =>
                                          rw [hpack] at hm_i
                                          exact hJ2w () () m_i ⟨bi, hbs, hbw1, hbr, hskip_inv, hm_i⟩
                        · ftactic =>
                            rw [hpack] at hm_i
                            exact hJnw () () m_i ⟨bi, hbs, hbw1, hbr, hskip_inv, hm_i⟩
                        · ftactic =>
                            rw [hpack] at hm_i
                            exact hJnw () () m_i ⟨bi, hbs, hbw1, hbr, hskip_inv, hm_i⟩
            · ftactic =>
                have hmeq : mk2_bv.toNat = end_bv.toNat := by
                  have : ¬ (mk2_bv.toNat < end_bv.toNat) := by assumption
                  omega
                rw [hmeq] at hinv_i
                exact hJdw () () m_i ⟨bi, hbs, hbw1, hbr, hinv_i, hm_i⟩
        · intro Lm hLm
          exact hLm (end_bv.toNat - beg_bv.toNat) (beg_bv, ()) m ⟨rfl, le_refl _, hinv.mk_end,
            b, rfl, rfl, rfl, hinv, hm⟩
    · ftactic =>
        refine hJdw () () m ⟨b, rfl, rfl, rfl, ?_, hm⟩
        exact ⟨hinv.beg_ge1, hinv.mk_end, le_refl _, hinv.end_le, hinv.len, hinv.tmp0_eq,
          fun j hj1 hj2 => hinv.tail_eq j (Nat.le_trans hinv.mk_end hj1) hj2,
          hinv.kept_lits, hinv.kept_lvls, hinv.kept_sorted, hinv.beg_bd,
          fun k hk1 hk2 _ => by
            rw [hinv.tail_eq k hk1 (Nat.lt_of_lt_of_le hk2 hinv.end_le)]
            exact hblk_lvl k hk1 hk2,
          hinv.nodup, hinv.min_inv, hinv.ent, hinv.no8, hinv.mrk_above⟩

/-! ## 4. Main Level-Block Grouping & Shrinking Loop WP -/

private theorem minShrink_block_step_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv beg_bv end_b max_tr conf_bv : BitVec 64} {blvl : BitVec 32}
    {bb : MinShrinkScratch}
    {rs : List Ty} {R : Mem 64 → Prop} {m_e : Mem 64} {Q : Post rs} {X : XPost} {Lbeg : Cont [i64]}
    (hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsstk0_len : h.max_vars.toNat ≤ sstk0.length)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (htpos0_len : h.max_vars.toNat ≤ tpos.length)
    (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hinv_b : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen beg_bv.toNat bb)
    (hb_ge1 : 1 ≤ beg_bv.toNat) (hbeg_lt : beg_bv.toNat < orig_tlen)
    (hbe_lt : beg_bv.toNat < end_b.toNat) (he_le : end_b.toNat ≤ orig_tlen)
    (hblvl_eq : (lvl[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk_lvl : ∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk_tr : ∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
      (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hend_strict : end_b.toNat < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hm_e : (Eq ((minShrinkLoopHdr h conf_bv bb).At hp) ⋆
      array (t := i32) h.tmp_lits bb.tmp ⋆ array (t := i8) h.mark bb.mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk bb.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort bb.wsort ⋆
      array (t := i32) h.min_clr bb.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 bb.ws1 ⋆ R) m_e)
    (hLbeg : ∀ n' (ys : Tup Val [i64]) m', n' < orig_tlen - beg_bv.toNat →
      (n' = orig_tlen - ys.1.toNat ∧ 1 ≤ ys.1.toNat ∧ ys.1.toNat ≤ orig_tlen ∧
        ∃ bb' : MinShrinkScratch,
          MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
            ws10 orig_tlen ys.1.toNat bb' ∧
          (Eq ((minShrinkLoopHdr h conf_bv bb').At hp) ⋆
           array (t := i32) h.tmp_lits bb'.tmp ⋆ array (t := i8) h.mark bb'.mrk ⋆
           array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
           array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
           array (t := i32) h.shrink_stk bb'.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
           array (t := i32) h.wsort bb'.wsort ⋆
           array (t := i32) h.min_clr bb'.mclr ⋆ array (t := i32) h.arena ar ⋆
           array (t := i32) h.work_stk1 bb'.ws1 ⋆ R) m') →
      Lbeg ys m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Jn => .cons (fun _ =>
          .jump Lbeg (.var end_b, ())) .nil) fun Jn =>
        .let_ (Op.mk (.sub i64) (.var end_b, .var beg_bv, ())) fun len_b =>
        .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var len_b.fst, .imm 2, ())) fun hge2 =>
        .jnz (.var hge2.fst)
          (.group (sig := [[]]) (fun _Jb => .cons (fun _ => .jump Jn.fst ()) .nil) fun Jb =>
           .call "kissat_shrink_block" (as := [i64, i64, i64, i32, i64])
             (bs := [.bool])
             (.var hp, .var beg_bv, .var end_b, .var blvl, .var max_tr, ()) fun okb =>
           .jnz (.var okb.fst)
             (minShrinkAnaPushExpr hp h.tmp_lits cv_bv beg_bv Jb.fst)
             (minShrinkMk2LoopExpr hp h.tmp_lits h.level cv_bv beg_bv end_b Jb.fst))
          (.jump Jn.fst ())) m_e := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have hs_nosent : ∀ k < orig_tlen, tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun k hk =>
    (hs_lits k hk).2.2
  have hLbegw : Unit → _ := fun () => hLbeg; clear hLbeg
  refine wp_join_group (ts := []) (fun () m_n =>
      ∃ b' : MinShrinkScratch,
        MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
          ws10 orig_tlen end_b.toNat b' ∧
        (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
         array (t := i32) h.tmp_lits b'.tmp ⋆ array (t := i8) h.mark b'.mrk ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk b'.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.wsort b'.wsort ⋆
         array (t := i32) h.min_clr b'.mclr ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_n) ?_ ?_
  · rintro _ ⟨⟩ m_n ⟨b', hinv', hm'⟩
    rw [Blocks.get_here]
    exact hLbegw () (orig_tlen - end_b.toNat) (end_b, ()) m_n (by omega)
      ⟨rfl, by dsimp; omega, he_le, b', hinv', hm'⟩
  · intro Jn hJn
    have hJnw : Unit → _ := fun () => hJn; clear hJn
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := []) (fun () m_j =>
              ∃ b' : MinShrinkScratch,
                MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
                  ws10 orig_tlen end_b.toNat b' ∧
                (Eq ((minShrinkLoopHdr h conf_bv b').At hp) ⋆
                 array (t := i32) h.tmp_lits b'.tmp ⋆ array (t := i8) h.mark b'.mrk ⋆
                 array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                 array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                 array (t := i32) h.shrink_stk b'.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.wsort b'.wsort ⋆
                 array (t := i32) h.min_clr b'.mclr ⋆ array (t := i32) h.arena ar ⋆
                 array (t := i32) h.work_stk1 b'.ws1 ⋆ R) m_j) ?_ ?_
          · rintro _ ⟨⟩ m_j ⟨b', hinv', hm'⟩
            rw [Blocks.get_here]; exact hJnw () () m_j ⟨b', hinv', hm'⟩
          · intro Jb hJb
            have hJbw : Unit → _ := fun () => hJb; clear hJb
            have hbeg_lvl_rng := hs_lvls beg_bv.toNat hb_ge1 hbeg_lt
            rw [hblvl_eq] at hbeg_lvl_rng
            let h_cur := minShrinkLoopHdr h conf_bv bb
            apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hSB
            refine ⟨F_cur, h_cur, orig_tlen, vals, bb.mrk, bb.tmp, bb.mclr, lvl, rsns, bb.sstk,
              ws2, bb.wsort, ar, trl, tpos,
              array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.work_stk1 bb.ws1 ⋆ R,
              ⟨loopHdr_bounds hbds hinv_b.len conf_bv,
                by rw [loopHdr_mv, hinv_b.len.sstk_len]; exact hsstk0_len,
                by rw [loopHdr_mv, hinv_b.len.tmp_len]; exact htmp0_len,
                by rw [loopHdr_mv]; exact htpos0_len, loopHdr_trailInv htr conf_bv bb,
                by rw [loopHdr_te]; exact htpos_inv,
                by rw [loopHdr_cv, loopHdr_cl, loopHdr_te, loopHdr_al, loopHdr_mcl,
                    loopHdr_mcf]; exact hinv_b.min_inv,
                fun v hv => by rw [loopHdr_cv] at hv; exact hinv_b.no8 v hv,
                hb_ge1, hbe_lt, he_le, by rw [loopHdr_cv]; exact hot_le,
                ⟨hbeg_lvl_rng.1, by rw [loopHdr_cl]; exact hbeg_lvl_rng.2⟩,
                fun j hj1 hj2 => by
                  dsimp only
                  have heq := hinv_b.tail_eq j (by omega) (by omega)
                  have hls := hs_lits j (by omega)
                  refine ⟨by rw [heq, loopHdr_cv]; exact hls.1, by rw [heq]; exact hls.2.1,
                    by rw [heq]; exact hblk_lvl j hj1 hj2, by rw [heq]; exact hblk_tr j hj1 hj2⟩,
                fun k hk hne => by
                  have hk' := hinv_b.kept_lits k hk hne
                  exact ⟨by rw [loopHdr_cv]; exact hk'.1, hk'.2.1, hk'.2.2⟩⟩,
              by rw [loopHdr_tmp, loopHdr_mark, loopHdr_level, loopHdr_reason, loopHdr_trail,
                  loopHdr_sstk, loopHdr_ws2, loopHdr_arena, loopHdr_wsort, loopHdr_mclr]; framecalc,
              fun ok_s mrk' tmp' mclr' sstk' wsort' mcl' mcf' ticks' m_s
                hpost_s hm_s => ?_⟩
            rw [loopHdr_dfs_compose] at hm_s
            rw [loopHdr_tmp, loopHdr_mark, loopHdr_level, loopHdr_reason, loopHdr_trail,
              loopHdr_sstk, loopHdr_ws2, loopHdr_arena, loopHdr_wsort, loopHdr_mclr] at hm_s
            let bs : MinShrinkScratch :=
              { bb with
                tmp := tmp', mrk := mrk', mclr := mclr', sstk := sstk',
                wsort := wsort', mcl := mcl', mcf := mcf', ticks := ticks' }
            have hbs_len : bs.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 :=
              ⟨hpost_s.tmp_len.trans hinv_b.len.tmp_len,
               hpost_s.mrk_len.trans hinv_b.len.mrk_len,
               hpost_s.mclr_len.trans hinv_b.len.mclr_len,
               by have := hpost_s.mcl_le; rwa [loopHdr_mv] at this,
               hpost_s.sstk_len.trans hinv_b.len.sstk_len,
               hpost_s.wsort_len.trans hinv_b.len.wsort_len,
               hinv_b.len.ws1_len⟩
            have hmin_s : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat
                h.arena_len.toNat mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar
                (activeTmpLits tmp' orig_tlen) := by
              have := hpost_s.min_inv; rwa [loopHdr_cv, loopHdr_cl, loopHdr_te, loopHdr_al] at this
            have hab_s : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = bb.mrk[w]? :=
              fun w hw => hpost_s.mrk_hi_pres w (by rw [loopHdr_cv]; exact hw)
            have hno8_s : ∀ w < h.cur_vars.toNat, (mrk'[w]?.getD 0#8 &&& 8#8) = 0#8 :=
              fun w hw => hpost_s.no_bit8 w (by rw [loopHdr_cv]; exact hw)
            have hkept_s : ∀ k < orig_tlen, tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
                let l := (tmp'[k]?.getD 0#32).toNat
                l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
                (mrk'[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := fun k hk hne => by
              have := hpost_s.keep_ok k hk hne
              rwa [loopHdr_cv] at this
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbeg4 : (beg_bv * 4#64).toNat / 4 = beg_bv.toNat := by bv_omega
                  have hbeg_bd : (beg_bv * 4#64).toNat / 4 < bs.tmp.length := by
                    rw [hbeg4, hbs_len.tmp_len]; omega
                  have hhdr_bs : minShrinkLoopHdr h conf_bv bs = minShrinkLoopHdr h conf_bv
                      { bb with mcl := mcl', mcf := mcf', ticks := ticks' } := by cases h; rfl
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := []) (fun () m_j => ∃ ws' resSz',
                        ws'.length = ws10.length ∧
                        (Eq ((minShrinkLoopHdr h conf_bv
                          { bs with ws1 := ws', resSz := resSz' }).At hp) ⋆
                         array (t := i32) h.tmp_lits bs.tmp ⋆ array (t := i8) h.mark bs.mrk ⋆
                         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                         array (t := i32) h.shrink_stk bs.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                         array (t := i32) h.wsort bs.wsort ⋆
                         array (t := i32) h.min_clr bs.mclr ⋆ array (t := i32) h.arena ar ⋆
                         array (t := i32) h.work_stk1 ws' ⋆ R) m_j) ?_ ?_
                      · rintro _ ⟨⟩ m_j ⟨ws', resSz', hwl', hm_j⟩
                        rw [Blocks.get_here]
                        exact hJbw () () m_j ⟨{ bs with ws1 := ws', resSz := resSz' },
                          minShrink_block_step hinv_b hbe_lt he_le hs0_lvl hs_lvls hs_sorted
                            hblk_lvl hend_strict { hbs_len with ws1_len := hwl' }
                            hmin_s hab_s hno8_s
                            hpost_s.outside_tmp_eq hpost_s.blk_lvl_ok hpost_s.nodup_pres
                            hpost_s.entails_pres hkept_s, hm_j⟩
                      · intro Js hJs
                        have hJsw : Unit → _ := fun () => hJs; clear hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hrs_cv : bs.resSz.toNat < h.cur_vars.toNat := by
                                have : bs.resSz.toNat < cv_bv.toNat := by assumption
                                omega
                              have hrs4 : (bs.resSz * 4#64).toNat / 4 = bs.resSz.toNat := by
                                bv_omega
                              have hrs_bd : (bs.resSz * 4#64).toNat / 4 < bs.ws1.length := by
                                rw [hrs4, hbs_len.ws1_len]; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine hJsw () () _ ⟨bs.ws1.set ((bs.resSz * 4#64).toNat / 4)
                                      (bs.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1),
                                    bs.resSz + 1#64, by simp [hbs_len.ws1_len], ?_⟩
                                  rw [← loopHdr_set_resSz, hhdr_bs]
                                  framecalc
                          · ftactic =>
                              exact hJsw () () m_s ⟨bs.ws1, bs.resSz, hbs_len.ws1_len,
                                by rw [hhdr_bs]; framecalc⟩
                          · ftactic =>
                              exact hJsw () () m_s ⟨bs.ws1, bs.resSz, hbs_len.ws1_len,
                                by rw [hhdr_bs]; framecalc⟩
              · ftactic =>
                  have hok_false : ok_s = false := by
                    first | assumption | exact Bool.eq_false_iff.mpr (by assumption)
                  have htmp_eq : tmp' = bb.tmp := hpost_s.false_tmp_eq hok_false
                  have hinv_b' : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns
                      sstk0 wsort0 ar trl ws10 orig_tlen beg_bv.toNat bs :=
                    { beg_ge1 := hinv_b.beg_ge1
                      beg_le := hinv_b.beg_le
                      len := hbs_len
                      tmp0_eq := by dsimp only [bs]; rw [htmp_eq]; exact hinv_b.tmp0_eq
                      tail_eq := fun j hj1 hj2 => by
                        dsimp only [bs]; rw [htmp_eq]; exact hinv_b.tail_eq j hj1 hj2
                      kept_lits := hkept_s
                      kept_lvls := fun k hk1 hk2 hne => by
                        dsimp only [bs] at hne ⊢; rw [htmp_eq] at hne ⊢
                        exact hinv_b.kept_lvls k hk1 hk2 hne
                      kept_sorted := fun i j hi hij hj hni hnj => by
                        dsimp only [bs] at hni hnj ⊢; rw [htmp_eq] at hni hnj ⊢
                        exact hinv_b.kept_sorted i j hi hij hj hni hnj
                      beg_bd := fun hlt k hk1 hk2 hne => by
                        dsimp only [bs] at hne ⊢; rw [htmp_eq] at hne ⊢
                        exact hinv_b.beg_bd hlt k hk1 hk2 hne
                      nodup := by dsimp only [bs]; rw [htmp_eq]; exact hinv_b.nodup
                      min_inv := hmin_s
                      ent := by dsimp only [bs]; rw [htmp_eq]; exact hinv_b.ent
                      no8 := hno8_s
                      mrk_above := fun w hw => (hab_s w hw).trans (hinv_b.mrk_above w hw) }
                  have hdfs_init := minDfs_init hinv_b' hbe_lt he_le hblk_lvl
                  refine minShrink_mk2_loop_wp hDfs hbds htmp0_len hcv_bv hot_le htr hs_nosent
                    hblk_lvl hdfs_init (by framecalc) fun b' m_d _ _ _ hdfs_d hm_d => ?_
                  exact hJbw () () m_d ⟨b', minDfs_to_loop hdfs_d hend_strict, hm_d⟩
      · ftactic =>
          exact hJnw () () m_e ⟨bb, minShrink_block_no_shrink hinv_b hbe_lt he_le hs0_lvl hs_lvls
            hs_sorted hblk_lvl hend_strict, hm_e⟩

public theorem minShrink_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv ot_bv conf_bv : BitVec 64}
    {b1 : MinShrinkScratch} {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsstk0_len : h.max_vars.toNat ≤ sstk0.length)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length) (htpos0_len : h.max_vars.toNat ≤ tpos.length)
    (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat) (hot_bv : ot_bv.toNat = orig_tlen)
    (hot_pos : 1 ≤ orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hinv1 : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen 1 b1)
    (hm : (Eq ((minShrinkLoopHdr h conf_bv b1).At hp) ⋆
      array (t := i32) h.tmp_lits b1.tmp ⋆ array (t := i8) h.mark b1.mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk b1.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort b1.wsort ⋆
      array (t := i32) h.min_clr b1.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 b1.ws1 ⋆ R) m)
    (hk : ∀ (bf : MinShrinkScratch) m_f,
      MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
        ws10 orig_tlen orig_tlen bf →
      (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
       array (t := i32) h.tmp_lits bf.tmp ⋆ array (t := i8) h.mark bf.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk bf.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.wsort bf.wsort ⋆
       array (t := i32) h.min_clr bf.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 bf.ws1 ⋆ R) m_f →
      wp Γ Q X k m_f) :
    wp Γ Q X (minShrinkLoopExpr hp h.tmp_lits h.level h.trail_pos cv_bv ot_bv k) m := by
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  dsimp only [minShrinkLoopExpr]
  refine wp_loop_group (ts := [i64]) (fun n (beg_bv, ()) m_b =>
      n = orig_tlen - beg_bv.toNat ∧ 1 ≤ beg_bv.toNat ∧ beg_bv.toNat ≤ orig_tlen ∧
      ∃ bb : MinShrinkScratch,
        MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
          ws10 orig_tlen beg_bv.toNat bb ∧
        (Eq ((minShrinkLoopHdr h conf_bv bb).At hp) ⋆
         array (t := i32) h.tmp_lits bb.tmp ⋆ array (t := i8) h.mark bb.mrk ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk bb.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.wsort bb.wsort ⋆
         array (t := i32) h.min_clr bb.mclr ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.work_stk1 bb.ws1 ⋆ R) m_b) ?_ ?_
  · rintro Lbeg _n_b ⟨beg_bv, ⟨⟩⟩ m_b hLbeg ⟨rfl, hb_ge1, hb_le, bb, hinv_b, hm_b⟩
    rw [Blocks.get_here]
    have hLbegw : Unit → _ := fun () => hLbeg; clear hLbeg
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbeg_lt : beg_bv.toNat < orig_tlen := by
            have : beg_bv.toNat < ot_bv.toNat := by assumption
            omega
          have hbeg4 : (beg_bv * 4#64).toNat / 4 = beg_bv.toNat := by bv_omega
          have hbeg_bd : (beg_bv * 4#64).toNat / 4 < bb.tmp.length := by
            rw [hbeg4, hinv_b.len.tmp_len]; omega
          have hbeg_arr : beg_bv.toNat < bb.tmp.length := by rw [hinv_b.len.tmp_len]; omega
          have hbeg_eq : bb.tmp[beg_bv.toNat]? = tmp_s[beg_bv.toNat]? :=
            hinv_b.tail_eq beg_bv.toNat (le_refl _) hbeg_lt
          have hbeg_v_lt : (bb.tmp[beg_bv.toNat]'hbeg_arr >>> 1).toNat < h.cur_vars.toNat := by
            have hl := (hs_lits beg_bv.toNat hbeg_lt).1
            rw [← hbeg_eq, List.getElem?_eq_getElem hbeg_arr, Option.getD_some] at hl
            rw [Common.bv32_shr1_toNat]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have hblit_eq : bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd =
                  bb.tmp[beg_bv.toNat]'hbeg_arr := by congr 1
              have hbv_idx : (bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1).toNat =
                  (tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2 := by
                rw [hblit_eq, Common.bv32_shr1_toNat,
                  ← Option.getD_some (b := 0#32) (a := bb.tmp[beg_bv.toNat]'hbeg_arr),
                  ← List.getElem?_eq_getElem hbeg_arr, hbeg_eq]
              have hbv1_lt : (tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                have := (hs_lits beg_bv.toNat hbeg_lt).1; omega
              have hlvl_bd : (bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1).toNat <
                  lvl.length := by
                rw [hbv_idx]; exact lt_of_lt_of_le hbv1_lt (le_trans hcv hbds.lvl_len)
              have htp_bd : (bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1).toNat <
                  tpos.length := by
                rw [hbv_idx]; exact lt_of_lt_of_le hbv1_lt (le_trans hcv htpos0_len)
              sym =>
                fsteps_nogrp
                ftactic =>
                  let blvl := lvl[(bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1).toNat]'hlvl_bd
                  let tpos0 := tpos[(bb.tmp[(beg_bv * 4#64).toNat / 4]'hbeg_bd >>> 1).toNat]'htp_bd
                  have hblvl_eq :
                      (lvl[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
                        blvl.toNat := ms_get_div2_toNat hbv_idx.symm hlvl_bd
                  have htpos0_eq :
                      (tpos[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
                        (tpos0.setWidth 64).toNat := ms_get_div2_zext64 hbv_idx.symm htp_bd
                  refine wp_loop_group (ts := [i64, i64]) (fun n_e (max_tr, end_b, ()) m_e =>
                      n_e = orig_tlen - end_b.toNat ∧ m_e = m_b ∧
                      beg_bv.toNat < end_b.toNat ∧ end_b.toNat ≤ orig_tlen ∧
                      (∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
                        (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat) ∧
                      (∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
                        (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ max_tr.toNat))
                    ?_ ?_
                  · rintro Lend _n_e ⟨max_tr, end_b, ⟨⟩⟩ m_e hLend
                      ⟨rfl, hm_eq, hbe_lt, he_le, hblk_lvl, hblk_tr⟩
                    rw [Blocks.get_here]
                    have hm_e : (Eq ((minShrinkLoopHdr h conf_bv bb).At hp) ⋆
                        array (t := i32) h.tmp_lits bb.tmp ⋆ array (t := i8) h.mark bb.mrk ⋆
                        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                        array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
                        array (t := i32) h.shrink_stk bb.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
                        array (t := i32) h.wsort bb.wsort ⋆
                        array (t := i32) h.min_clr bb.mclr ⋆ array (t := i32) h.arena ar ⋆
                        array (t := i32) h.work_stk1 bb.ws1 ⋆ R) m_e := hm_eq ▸ hm_b
                    have hLendw : Unit → _ := fun () => hLend; clear hLend
                    refine wp_join_group (ts := []) (fun () m_p =>
                        m_p = m_e ∧ (end_b.toNat < orig_tlen → blvl.toNat <
                          (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat))
                      ?_ ?_
                    · rintro _ ⟨⟩ m_p ⟨rfl, hend_strict⟩
                      rw [Blocks.get_here]
                      dsimp only
                      exact minShrink_block_step_wp hSB hDfs hbds hsstk0_len htmp0_len htpos0_len
                        hws10_len htr htpos_inv hcv_bv hot_le hs0_lvl hs_lits hs_lvls hs_sorted
                        hinv_b hb_ge1 hbeg_lt hbe_lt he_le hblvl_eq hblk_lvl hblk_tr hend_strict
                        hm_e (fun n' ys m' hn' hy => hLbegw () n' ys m' hn' hy)
                    · intro Jp hJp
                      have hJpw : Unit → _ := fun () => hJp; clear hJp
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have he_lt : end_b.toNat < orig_tlen := by
                              have : end_b.toNat < ot_bv.toNat := by assumption
                              omega
                            have he4 : (end_b * 4#64).toNat / 4 = end_b.toNat := by bv_omega
                            have he_bd : (end_b * 4#64).toNat / 4 < bb.tmp.length := by
                              rw [he4, hinv_b.len.tmp_len]; omega
                            have he_arr : end_b.toNat < bb.tmp.length := by
                              rw [hinv_b.len.tmp_len]; omega
                            have he_eq : bb.tmp[end_b.toNat]? = tmp_s[end_b.toNat]? :=
                              hinv_b.tail_eq end_b.toNat (by omega) he_lt
                            have he_v_lt : (tmp_s[end_b.toNat]?.getD 0#32).toNat / 2 <
                                h.cur_vars.toNat := by
                              have hl := (hs_lits end_b.toNat he_lt).1; omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have helit_eq : bb.tmp[(end_b * 4#64).toNat / 4]'he_bd =
                                    bb.tmp[end_b.toNat]'he_arr := by congr 1
                                have hev_idx :
                                    (bb.tmp[(end_b * 4#64).toNat / 4]'he_bd >>> 1).toNat =
                                      (tmp_s[end_b.toNat]?.getD 0#32).toNat / 2 := by
                                  rw [helit_eq, Common.bv32_shr1_toNat,
                                    ← Option.getD_some (b := 0#32)
                                      (a := bb.tmp[end_b.toNat]'he_arr),
                                    ← List.getElem?_eq_getElem he_arr, he_eq]
                                have helvl_bd :
                                    (bb.tmp[(end_b * 4#64).toNat / 4]'he_bd >>> 1).toNat <
                                      lvl.length := by
                                  rw [hev_idx]
                                  exact lt_of_lt_of_le he_v_lt (le_trans hcv hbds.lvl_len)
                                have hetp_bd :
                                    (bb.tmp[(end_b * 4#64).toNat / 4]'he_bd >>> 1).toNat <
                                      tpos.length := by
                                  rw [hev_idx]
                                  exact lt_of_lt_of_le he_v_lt (le_trans hcv htpos0_len)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hl_eq :
                                          (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD
                                            0#32).toNat = blvl.toNat := by
                                        rw [ms_get_div2_toNat hev_idx.symm helvl_bd]
                                        exact congrArg BitVec.toNat (by assumption : _ = blvl)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          let tp32 := tpos[(bb.tmp[(end_b * 4#64).toNat /
                                            4]'he_bd >>> 1).toNat]'hetp_bd
                                          have htp_eq :
                                              (tpos[(tmp_s[end_b.toNat]?.getD 0#32).toNat /
                                                2]?.getD 0#32).toNat =
                                                (tp32.setWidth 64).toNat :=
                                            ms_get_div2_zext64 hev_idx.symm hetp_bd
                                          refine wp_join_group (ts := [i64]) (fun (mtr, ()) m_m =>
                                              m_m = m_e ∧
                                              (∀ j, beg_bv.toNat ≤ j → j < end_b.toNat + 1 →
                                                (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD
                                                  0#32).toNat ≤ mtr.toNat)) ?_ ?_
                                          · rintro _ ⟨mtr, ⟨⟩⟩ m_m ⟨rfl, htr'⟩
                                            rw [Blocks.get_here]
                                            have he1 : (end_b + 1#64).toNat = end_b.toNat + 1 := by
                                              bv_omega
                                            exact hLendw () (orig_tlen - (end_b.toNat + 1))
                                              (mtr, end_b + 1#64, ()) m_m (by omega)
                                              ⟨by rw [he1], hm_eq, by rw [he1]; omega,
                                                by rw [he1]; omega,
                                                fun j hj1 hj2 => by
                                                  by_cases hje : j = end_b.toNat
                                                  · subst j; exact hl_eq
                                                  · exact hblk_lvl j hj1 (by omega),
                                                by rw [he1]; exact htr'⟩
                                          · intro Jm hJm
                                            have hJmw : Unit → _ := fun () => hJm; clear hJm
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have htp_gt : max_tr.toNat <
                                                      (tp32.setWidth 64).toNat :=
                                                    ms_bv32_lt_zext64 (by congr 2) (by assumption)
                                                  exact hJmw () (tp32.setWidth 64, ()) m_e ⟨rfl,
                                                    fun j hj1 hj2 => by
                                                      by_cases hje : j = end_b.toNat
                                                      · subst j; rw [htp_eq]; exact le_refl _
                                                      · have := hblk_tr j hj1 (by omega); omega⟩
                                              · ftactic =>
                                                  have htp_le : (tp32.setWidth 64).toNat ≤
                                                      max_tr.toNat :=
                                                    ms_bv32_zext64_le (by congr 2) (by assumption)
                                                  exact hJmw () (max_tr, ()) m_e ⟨rfl,
                                                    fun j hj1 hj2 => by
                                                      by_cases hje : j = end_b.toNat
                                                      · subst j; rw [htp_eq]; exact htp_le
                                                      · exact hblk_tr j hj1 (by omega)⟩
                                  · ftactic =>
                                      have hl_ne :
                                          (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD
                                            0#32).toNat ≠ blvl.toNat := by
                                        rw [ms_get_div2_toNat hev_idx.symm helvl_bd]
                                        exact fun h =>
                                          (by assumption : _ ≠ blvl) (BitVec.eq_of_toNat_eq h)
                                      exact hJpw () () m_e ⟨rfl, fun _ => by
                                        have hle_s := hs_sorted beg_bv.toNat end_b.toNat hb_ge1
                                          (by omega) he_lt
                                        rw [hblvl_eq] at hle_s; omega⟩
                        · ftactic =>
                            have he_ge : orig_tlen ≤ end_b.toNat := by
                              have : ¬ (end_b.toNat < ot_bv.toNat) := by assumption
                              omega
                            exact hJpw () () m_e ⟨rfl, fun hlt => absurd hlt (Nat.not_lt.mpr he_ge)⟩
                  · intro Lend hLend
                    have hb1 : (beg_bv + 1#64).toNat = beg_bv.toNat + 1 := by bv_omega
                    exact hLend (orig_tlen - (beg_bv.toNat + 1))
                      (tpos0.setWidth 64, beg_bv + 1#64, ())
                      m_b ⟨by rw [hb1], rfl, by rw [hb1]; omega, by rw [hb1]; omega,
                        fun j hj1 hj2 => by
                          have hjb : j = beg_bv.toNat := by omega
                          subst j; exact hblvl_eq,
                        fun j hj1 hj2 => by
                          have hjb : j = beg_bv.toNat := by omega
                          subst j; rw [htpos0_eq]; exact le_refl _⟩
      · ftactic =>
          have hbeq : beg_bv.toNat = orig_tlen := by
            have : ¬ (beg_bv.toNat < ot_bv.toNat) := by assumption
            omega
          rw [hbeq] at hinv_b
          exact hk bb m_b hinv_b hm_b
  · intro Lbeg hLbeg
    exact hLbeg (orig_tlen - 1) (1#64, ()) m ⟨rfl, le_refl _, hot_pos, b1, hinv1, hm⟩
