/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_pick_random
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Compaction & Queue-Shuffle Phases of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.FcShrinkCompact`)

Proves `shrink_compact_wp` (core-clause compaction loop, footer updates, and `< 2` guard)
and `shrink_qshuffle_wp` (random variable queue shuffle loop) over `[0 .. m8PosMask)` and
`[4132 .. fkhGenLo)` footprint preservation (`ShrinkInv`) and `FidK6BufOk`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev shrinkScrOffPtr (scrPtr : BitVec 64) (off : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (off, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p2.fst, ())) fun p3 =>
  k (Arg.var p3.fst)

public noncomputable abbrev shrinkScrImmPtr (scrPtr : BitVec 64) (imm : BitVec 32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  shrinkScrOffPtr scrPtr (Arg.imm imm) k

public noncomputable abbrev shrinkShiftLoopExpr (scrPtr : BitVec 64)
    (o_arena sz src_off dst_off : BitVec 32) (J_after : Cont []) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var dst_off, Arg.var src_off, ()))
    fun p_ne =>
  Expr.jnz (Arg.var p_ne.fst)
    (Expr.group (fun Js_1 : Tup Cont [[i32]] => Blocks.cons (fun pj : Tup Val [i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pj.fst, Arg.var sz, ()))
        fun p_lt =>
      Expr.jnz (Arg.var p_lt.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun p1 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p1.fst, Arg.var pj.fst, ())) fun p2 =>
        shrinkScrOffPtr scrPtr (Arg.var p2.fst) fun p_dst =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var src_off, ())) fun p3 =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p3.fst, Arg.var pj.fst, ())) fun p4 =>
          shrinkScrOffPtr scrPtr (Arg.var p4.fst) fun p_src =>
            Expr.load i32 p_src fun v =>
            Expr.store (t := i32) (Arg.var v) p_dst
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pj.fst, Arg.imm 1, ())) fun pj1 =>
              Expr.jump Js_1.fst (Arg.var pj1.fst, ())))
        (Expr.jump J_after ())) Blocks.nil)
    fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ()))
    (Expr.jump J_after ())

public noncomputable abbrev shrinkScrAddPtr (scrPtr : BitVec 64) (a b : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.add i32) (a, b, ())) fun sum =>
  shrinkScrOffPtr scrPtr (Arg.var sum.fst) k

public noncomputable abbrev shrinkCompactClsExpr (hp scrPtr : BitVec 64)
    (o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (new_nc dst_off nunits sz aux : BitVec 32)
    (J_step : Cont [i32, i32, i32]) : Expr Val Cont [Ty.bool] :=
  shrinkScrAddPtr scrPtr (Arg.var o_cl_off) (Arg.var new_nc) fun p_off =>
  Expr.store (t := i32) (Arg.var dst_off) p_off
    (shrinkScrAddPtr scrPtr (Arg.var o_cl_meta) (Arg.var new_nc) fun p_meta =>
    Expr.store (t := i32) (Arg.var sz) p_meta
      (shrinkScrAddPtr scrPtr (Arg.var o_cl_aux) (Arg.var new_nc) fun p_aux =>
      Expr.store (t := i32) (Arg.var aux) p_aux
        (Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun p_nu : Tup Val [i32] =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var new_nc, Arg.imm 1, ())) fun p_nc1 =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var dst_off, Arg.var sz, ())) fun p_do1 =>
          Expr.jump J_step (Arg.var p_nc1.fst, Arg.var p_do1.fst, Arg.var p_nu.fst, ()))
          Blocks.nil)
        fun Js_2 =>
        Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var sz, Arg.imm 0, ())) fun p_z =>
        Expr.jnz (Arg.var p_z.fst)
          (Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
            Expr.jump Js_2.fst (Arg.var nunits, ())) Blocks.nil)
          fun Js_3 =>
          shrinkScrImmPtr scrPtr 4199 fun p_e =>
          Expr.load i32 p_e fun ld_e =>
          Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var ld_e, Arg.imm 4294967295, ()))
            fun p_eq =>
          Expr.jnz (Arg.var p_eq.fst)
            (shrinkScrImmPtr scrPtr 4199 fun p_e2 =>
            Expr.store (t := i32) (Arg.var new_nc) p_e2 (Expr.jump Js_3.fst ()))
            (Expr.jump Js_3.fst ()))
          (Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun p_nu : Tup Val [i32] =>
            Expr.jump Js_2.fst (Arg.var p_nu.fst, ())) Blocks.nil)
          fun Js_3 =>
          Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var sz, Arg.imm 1, ())) fun p_o =>
          Expr.jnz (Arg.var p_o.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_units, Arg.var nunits, ())) fun p1 =>
            shrinkScrOffPtr scrPtr (Arg.var p1.fst) fun p_u =>
            Expr.store (t := i32) (Arg.var new_nc) p_u
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nunits, Arg.imm 1, ())) fun p_nu1 =>
              Expr.jump Js_3.fst (Arg.var p_nu1.fst, ())))
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun p1 =>
            shrinkScrOffPtr scrPtr (Arg.var p1.fst) fun p_l0 =>
            Expr.load i32 p_l0 fun l0 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun p2 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p2.fst, Arg.imm 1, ())) fun p3 =>
            shrinkScrOffPtr scrPtr (Arg.var p3.fst) fun p_l1 =>
            Expr.load i32 p_l1 fun l1 =>
            Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch"
              (Arg.var hp, Arg.var new_nc, Arg.var l0, Arg.var l1, Arg.var sz, ()) fun _ =>
            Expr.jump Js_3.fst (Arg.var nunits, ()))))))

public noncomputable abbrev shrinkCompactExpr (hp scrPtr : BitVec 64)
    (onc acap o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (cont : BitVec 32 → BitVec 32 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js : Tup Cont [[i32, i32, i32, i32]] =>
    Blocks.cons (fun p : Tup Val [i32, i32, i32, i32] =>
      let new_nc := p.fst; let dst_off := p.snd.fst
      let nunits := p.snd.snd.fst; let cid := p.snd.snd.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var cid, Arg.var onc, ())) fun p_lt =>
      Expr.jnz (Arg.var p_lt.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var cid, ())) fun p_m1 =>
        shrinkScrOffPtr scrPtr (Arg.var p_m1.fst) fun p_m2 =>
        Expr.load i32 p_m2 fun cm =>
        Expr.group (fun _ : Tup Cont [[i32, i32, i32]] =>
          Blocks.cons (fun p_s : Tup Val [i32, i32, i32] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var cid, Arg.imm 1, ())) fun p_c1 =>
            Expr.jump Js.fst (Arg.var p_s.fst, Arg.var p_s.snd.fst,
              Arg.var p_s.snd.snd.fst, Arg.var p_c1.fst, ())) Blocks.nil)
        fun Js_step =>
        Expr.let_ (Op.mk (OpCode.and i32) (Arg.var cm, Arg.imm 2147483648, ())) fun p_b =>
        Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_b.fst, Arg.imm 0, ()))
          fun p_core =>
        Expr.jnz (Arg.var p_core.fst)
          (Expr.let_ (Op.mk (OpCode.and i32) (Arg.var cm, Arg.imm 65535, ())) fun p_sz =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var cid, ())) fun p_o1 =>
          shrinkScrOffPtr scrPtr (Arg.var p_o1.fst) fun p_o2 =>
          Expr.load i32 p_o2 fun src_off =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var cid, ())) fun p_a1 =>
          shrinkScrOffPtr scrPtr (Arg.var p_a1.fst) fun p_a2 =>
          Expr.load i32 p_a2 fun aux =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var src_off, Arg.var p_sz.fst, ())) fun p_se =>
          Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var p_se.fst, Arg.var acap, ()))
            fun p_b1 =>
          Expr.jnz (Arg.var p_b1.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var dst_off, Arg.var p_sz.fst, ()))
              fun p_de =>
            Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var p_de.fst, Arg.var acap, ()))
              fun p_b2 =>
            Expr.jnz (Arg.var p_b2.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
                shrinkCompactClsExpr hp scrPtr o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
                  new_nc dst_off nunits p_sz.fst aux Js_step.fst) Blocks.nil)
              fun Js_sh =>
              shrinkShiftLoopExpr scrPtr o_arena p_sz.fst src_off dst_off Js_sh.fst)))
          (Expr.jump Js_step.fst (Arg.var new_nc, Arg.var dst_off, Arg.var nunits, ())))
        (shrinkScrImmPtr scrPtr 4193 fun p_nc =>
        Expr.store (t := i32) (Arg.var new_nc) p_nc
          (shrinkScrImmPtr scrPtr 4194 fun p_onc =>
          Expr.store (t := i32) (Arg.var new_nc) p_onc
            (shrinkScrImmPtr scrPtr 4206 fun p_al =>
            Expr.store (t := i32) (Arg.var dst_off) p_al
              (shrinkScrImmPtr scrPtr 4211 fun p_nu =>
              Expr.store (t := i32) (Arg.var nunits) p_nu
                (Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var new_nc, Arg.imm 2, ()))
                  fun p_lt2 =>
                Expr.jnz (Arg.var p_lt2.fst) (Expr.ret (Arg.imm false, ()))
                  (cont dst_off nunits))))))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ())

public noncomputable abbrev shrinkQShuffleAppendExpr (scrPtr : BitVec 64)
    (nv o_qprev o_qnext o_qst idx qs : BitVec 32) (Js : Cont [i32]) :
    Expr Val Cont [Ty.bool] :=
  shrinkScrImmPtr scrPtr 4201 fun p_ql =>
  Expr.load i32 p_ql fun ol =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qprev, Arg.var idx, ())) fun p3 =>
  shrinkScrOffPtr scrPtr (Arg.var p3.fst) fun p_qp =>
  Expr.store (t := i32) (Arg.var ol) p_qp
    (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qnext, Arg.var idx, ())) fun p4 =>
    shrinkScrOffPtr scrPtr (Arg.var p4.fst) fun p_qn =>
    Expr.store (t := i32) (Arg.imm 4294967295) p_qn
      (Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        shrinkScrImmPtr scrPtr 4201 fun p_ql2 =>
        Expr.store (t := i32) (Arg.var idx) p_ql2
          (shrinkScrImmPtr scrPtr 4203 fun p_qs =>
          Expr.load i32 p_qs fun qst0 =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var qst0, Arg.imm 1, ())) fun qst =>
          shrinkScrImmPtr scrPtr 4203 fun p_qs2 =>
          Expr.store (t := i32) (Arg.var qst.fst) p_qs2
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qst, Arg.var idx, ())) fun p5 =>
            shrinkScrOffPtr scrPtr (Arg.var p5.fst) fun p_st =>
            Expr.store (t := i32) (Arg.var qst.fst) p_st
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var qs, Arg.imm 1, ())) fun p1 =>
              Expr.jump Js (Arg.var p1.fst, ()))))) Blocks.nil)
      fun J3 =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var ol, Arg.var nv, ()))
        fun p_ol =>
      Expr.jnz (Arg.var p_ol.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qnext, Arg.var ol, ())) fun p5 =>
        shrinkScrOffPtr scrPtr (Arg.var p5.fst) fun p_on =>
        Expr.store (t := i32) (Arg.var idx) p_on (Expr.jump J3.fst ()))
        (shrinkScrImmPtr scrPtr 4200 fun p_qf =>
        Expr.store (t := i32) (Arg.var idx) p_qf (Expr.jump J3.fst ()))))

public noncomputable abbrev shrinkQShuffleExpr (hp scrPtr : BitVec 64)
    (nv o_qprev o_qnext o_qst : BitVec 32) (cont : Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var nv, ())) fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst)
      (Expr.call (as := [i64, i32]) (bs := [i32])
        "kissat_def_pick_random" (Arg.var hp, Arg.var nv, ()) fun r_idx =>
      let idx := r_idx.fst
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qprev, Arg.var idx, ())) fun p1 =>
      shrinkScrOffPtr scrPtr (Arg.var p1.fst) fun p_pv =>
      Expr.load i32 p_pv fun pv =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qnext, Arg.var idx, ())) fun p2 =>
      shrinkScrOffPtr scrPtr (Arg.var p2.fst) fun p_nx =>
      Expr.load i32 p_nx fun nx =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
          shrinkQShuffleAppendExpr scrPtr nv o_qprev o_qnext o_qst idx p.fst Js.fst) Blocks.nil)
        fun J2 =>
        Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var nx, Arg.var nv, ())) fun p_nx =>
        Expr.jnz (Arg.var p_nx.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qprev, Arg.var nx, ())) fun p3 =>
          shrinkScrOffPtr scrPtr (Arg.var p3.fst) fun p_np =>
          Expr.store (t := i32) (Arg.var pv) p_np (Expr.jump J2.fst ()))
          (shrinkScrImmPtr scrPtr 4201 fun p_ql =>
          Expr.store (t := i32) (Arg.var pv) p_ql (Expr.jump J2.fst ()))) Blocks.nil)
      fun J1 =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pv, Arg.var nv, ())) fun p_pv =>
      Expr.jnz (Arg.var p_pv.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_qnext, Arg.var pv, ())) fun p3 =>
        shrinkScrOffPtr scrPtr (Arg.var p3.fst) fun p_pn =>
        Expr.store (t := i32) (Arg.var nx) p_pn (Expr.jump J1.fst ()))
        (shrinkScrImmPtr scrPtr 4200 fun p_qf =>
        Expr.store (t := i32) (Arg.var nx) p_qf (Expr.jump J1.fst ())))
      (shrinkScrImmPtr scrPtr 4202 fun p_qs =>
      shrinkScrImmPtr scrPtr 4201 fun p_ql =>
      Expr.load i32 p_ql fun ql =>
      Expr.store (t := i32) (Arg.var ql) p_qs cont)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-! ## 2. Compaction Phase WP (`shrink_compact_wp`) -/

private theorem shrinkInv_set_hdr {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {idx : Nat} (hs : ShrinkInv scr0 scr mv acap) (hlt : idx < scr.length)
    (hok : fkhGenLo ≤ idx ∧ idx ≠ fkhMaxV ∧ idx ≠ fkhAcap := by decide) :
    ShrinkInv scr0 (scr.set idx v) mv acap :=
  shrinkInv_set hs hlt (Or.inr hok)

private theorem shrink_shift_loop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap o_arena sz src_off dst_off : BitVec 32}
    {new_nc : Nat} {J_after : Cont []}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hsok : ShrinkInv scr0 scr_in mv acap)
    (hcl : CompactClOk scr_pre scr_in mv acap new_nc dst_off.toNat)
    (hlen : 4224 + 47 * mv.toNat + acap.toNat ≤ scr_in.length)
    (hlt : scr_in.length < 2 ^ 30)
    (hsrc_fit : src_off.toNat + sz.toNat ≤ acap.toNat)
    (hdst_fit : dst_off.toNat + sz.toNat ≤ acap.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hAfter : ∀ scr' m', scr'.length = scr_in.length → ShrinkInv scr0 scr' mv acap →
      CompactClOk scr_pre scr' mv acap new_nc dst_off.toNat →
      (∀ idx, idx < 4224 + 47 * mv.toNat + dst_off.toNat → scr'[idx]? = scr_in[idx]?) →
      (∀ k, dst_off.toNat + sz.toNat ≤ k →
        scr'[4224 + 47 * mv.toNat + k]? = scr_in[4224 + 47 * mv.toNat + k]?) →
      (dst_off.toNat ≤ src_off.toNat →
        (∀ k, dst_off.toNat ≤ k → k < src_off.toNat + sz.toNat →
          scr_in[4224 + 47 * mv.toNat + k]? = scr_pre[4224 + 47 * mv.toNat + k]?) →
        ∀ m < sz.toNat, scr'[4224 + 47 * mv.toNat + dst_off.toNat + m]? =
          scr_pre[4224 + 47 * mv.toNat + src_off.toNat + m]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → J_after () m') :
    wp Γ Q X (shrinkShiftLoopExpr h.scratch_buf o_arena sz src_off dst_off J_after) m_in := by
  refine scr_jnz_ne (fun hne_ds => ?_)
    (fun heq_ds => head_wp_jump rfl rfl (hAfter scr_in m_in rfl hsok hcl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ htail m hm => by
        rw [heq_ds]
        have heq : 4224 + 47 * mv.toNat + src_off.toNat + m =
            4224 + 47 * mv.toNat + (src_off.toNat + m) := by omega
        rw [heq, htail _ (by rw [heq_ds]; omega) (by omega)]) hm))
  refine wp_while_state (fun j : BitVec 32 => (j, ())) (fun j => sz.toNat - j.toNat)
    (fun j m1 => ∃ scr1 : List (BitVec 32), j.toNat ≤ sz.toNat ∧
      scr1.length = scr_in.length ∧ ShrinkInv scr0 scr1 mv acap ∧
      CompactClOk scr_pre scr1 mv acap new_nc dst_off.toNat ∧
      (∀ idx, idx < 4224 + 47 * mv.toNat + dst_off.toNat → scr1[idx]? = scr_in[idx]?) ∧
      (∀ k, dst_off.toNat + j.toNat ≤ k →
        scr1[4224 + 47 * mv.toNat + k]? = scr_in[4224 + 47 * mv.toNat + k]?) ∧
      (dst_off.toNat ≤ src_off.toNat →
        (∀ k, dst_off.toNat ≤ k → k < src_off.toNat + sz.toNat →
          scr_in[4224 + 47 * mv.toNat + k]? = scr_pre[4224 + 47 * mv.toNat + k]?) →
        ∀ m < j.toNat, scr1[4224 + 47 * mv.toNat + dst_off.toNat + m]? =
          scr_pre[4224 + 47 * mv.toNat + src_off.toNat + m]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, rfl, hsok, hcl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ hm => absurd hm (Nat.not_lt_zero _), hm⟩))
    ?_
  rintro _ j m1 ⟨scr1, hj_le, hl1, hs1, hcl1, hlo1, hhi1, hcp1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  refine scr_jnz_ult (fun hj_lt => ?_)
    (fun hj_ge => head_wp_jump rfl rfl (hAfter scr1 m1 hl1 hs1 hcl1 hlo1
      (fun k hk => hhi1 k (by omega))
      (fun hle htail m hm => hcp1 hle htail m (by omega)) hm1))
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
  have hfit1 : 4224 + 47 * mv.toNat + acap.toNat ≤ scr1.length := hl1 ▸ hlen
  have hlt1 : scr1.length < 2 ^ 30 := hl1 ▸ hlt
  have hdst_j : 4224 + 47 * mv.toNat + dst_off.toNat + j.toNat < scr1.length :=
    scr_ar2_lt (by omega) hfit1
  have hsrc_j : 4224 + 47 * mv.toNat + src_off.toNat + j.toNat < scr1.length :=
    scr_ar2_lt (by omega) hfit1
  refine scr_add2_ptr_wp (scr_base_add2_lt ho_ar hdst_j hlt1) ?_; dsimp only
  refine scr_add2_load_wp (scr_base_add2_lt ho_ar hsrc_j hlt1) hsrc_j hm1 ?_
  refine scr_store_at_wp hdst_j hm1 fun m' hm' => ?_
  refine head_wp_add (va := j) (vb := 1#32) rfl rfl ?_; dsimp only
  exact head_wp_jump rfl rfl (ih (j + 1#32) m' (by rw [hj1]; omega)
    ⟨_, by rw [hj1]; omega, by rw [List.length_set, hl1],
      shrinkInv_k_ge hs1 hdst_j scr_ge4224_2,
      compactClOk_set_arena hcl1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
      fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hlo1 idx hi,
      fun k hk => by rw [hj1] at hk; rw [List.getElem?_set_ne (by omega)]; exact hhi1 k (by omega),
      fun hle htail m hm => by
        rw [hj1] at hm
        by_cases hmj : m = j.toNat
        · subst hmj
          rw [List.getElem?_set_self hdst_j, ← List.getElem?_eq_getElem hsrc_j]
          have hlt_ds : dst_off.toNat < src_off.toNat := by
            have : dst_off.toNat ≠ src_off.toNat := fun h => hne_ds (BitVec.eq_of_toNat_eq h)
            omega
          have heq : 4224 + 47 * mv.toNat + src_off.toNat + j.toNat =
              4224 + 47 * mv.toNat + (src_off.toNat + j.toNat) := by omega
          rw [heq, hhi1 (src_off.toNat + j.toNat) (by omega),
            htail (src_off.toNat + j.toNat) (by omega) (by omega)]
        · rw [List.getElem?_set_ne (by omega)]; exact hcp1 hle htail m (by omega),
      hm'⟩)

private theorem shrink_compact_cls_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64}
    {mv nv onc acap o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {new_nc dst_off nunits sz aux : BitVec 32} {cid : Nat} {J_step : Cont [i32, i32, i32]}
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hmv0 : scr0[fkhMaxV]? = some mv) (hnv0 : scr0[fkhNv]? = some nv)
    (ho_off : o_cl_off.toNat = 4224 + 29 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (ho_units : o_cl_units.toNat = 4224 + 41 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_pre : FidK6BufOk scr_pre)
    (hmv_pre : scr_pre[fkhMaxV]? = some mv) (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hsok : ShrinkInv scr0 scr_in mv acap)
    (hcl : CompactClOk scr_pre scr_in mv acap new_nc.toNat dst_off.toNat)
    (hlen : scr_in.length = scr_pre.length)
    (hfit_len : 4224 + 47 * mv.toNat + acap.toNat ≤ scr_in.length)
    (hlt : scr_in.length < 2 ^ 30)
    (hnc_lt : new_nc.toNat < 4 * mv.toNat)
    (hnc_pre_lt : new_nc.toNat < (scr_pre[fkhNc]?.getD 0#32).toNat)
    (hnu_le : nunits.toNat ≤ new_nc.toNat)
    (hsz_lt : sz.toNat < 65536) (hdst_fit : dst_off.toNat + sz.toNat ≤ acap.toNat)
    (hsem3 : DefK6Inv scr0 →
      let scr3 := ((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
        (4224 + 33 * mv.toNat + new_nc.toNat) sz).set (4224 + 37 * mv.toNat + new_nc.toNat) aux
      CompactSem scr0 scr_pre scr3 mv.toNat nv.toNat onc.toNat
        (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) nunits.toNat (cid + 1) ∧
      (∃ chs, DefK6WatchesOkWith scr3 chs ∧ ∀ w ∈ chs.flatten, w < 2 * new_nc.toNat) ∧
      (dk6Off scr3 new_nc.toNat = dst_off.toNat ∧ dk6Sz scr3 new_nc.toNat = sz.toNat ∧
        ∀ m < sz.toNat, dk6Lit scr3 new_nc.toNat m < 2 * nv.toNat))
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hStep : ∀ (nunits' : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      nunits'.toNat ≤ new_nc.toNat + 1 → scr'.length = scr_in.length →
      scr'[fkhNv]? = scr_in[fkhNv]? →
      ShrinkInv scr0 scr' mv acap →
      CompactClOk scr_pre scr' mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) →
      (DefK6Inv scr0 → CompactSem scr0 scr_pre scr' mv.toNat nv.toNat onc.toNat
        (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) nunits'.toNat (cid + 1)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      J_step ((new_nc + 1#32), (dst_off + sz), nunits', ()) m') :
    wp Γ Q X (shrinkCompactClsExpr hp h.scratch_buf o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      new_nc dst_off nunits sz aux J_step) m_in := by
  have hi29 := scr_reg_lt_ac 29 4 hnc_lt hfit_len
  have hi33 := scr_reg_lt_ac 33 4 hnc_lt hfit_len
  have hi37 := scr_reg_lt_ac 37 4 hnc_lt hfit_len
  refine scr_off_store_wp (scr_base_add_lt ho_off hi29 hlt) hi29 hm fun _ hm1 => ?_
  refine scr_off_store_wp (scr_base_add_lt ho_meta hi33 hlt)
    (scr_len_set_lt hi33) hm1 fun _ hm2 => ?_
  refine scr_off_store_wp (scr_base_add_lt ho_aux hi37 hlt)
    (scr_len_set_lt (scr_len_set_lt hi37)) hm2 fun m3 hm3 => ?_
  let scr3 := ((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
    (4224 + 33 * mv.toNat + new_nc.toNat) sz).set (4224 + 37 * mv.toNat + new_nc.toNat) aux
  change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3 at hm3
  have hlen3 : scr3.length = scr_in.length := by dsimp only [scr3]; simp only [List.length_set]
  have hfit3 : 4224 + 47 * mv.toNat + acap.toNat ≤ scr3.length := hlen3 ▸ hfit_len
  have hlt3 : scr3.length < 2 ^ 30 := hlen3 ▸ hlt
  have hcl3 := compactClOk_step (aux := aux) hcl hmv_lo hfit_len hnc_lt rfl hsz_lt hdst_fit
  have hsok3 : ShrinkInv scr0 scr3 mv acap :=
    shrinkInv_k_ge (shrinkInv_k_ge (shrinkInv_k_ge hsok hi29 scr_ge4224)
      (scr_len_set_lt hi33) scr_ge4224) (scr_len_set_lt (scr_len_set_lt hi37)) scr_ge4224
  have hmv0_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv0, Option.getD_some]
  have hnv0_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat := by rw [hnv0, Option.getD_some]
  have hnv3 : scr3[fkhNv]? = scr_in[fkhNv]? := by
    dsimp only [scr3]
    rw [List.getElem?_set_ne (by unfold fkhNv; omega),
      List.getElem?_set_ne (by unfold fkhNv; omega),
      List.getElem?_set_ne (by unfold fkhNv; omega)]
  refine wp_join_group (ts := [i32])
    (fun pnu m1 => ∃ scr1 : List (BitVec 32), pnu.fst.toNat ≤ new_nc.toNat + 1 ∧
      scr1.length = scr_in.length ∧ scr1[fkhNv]? = scr_in[fkhNv]? ∧ ShrinkInv scr0 scr1 mv acap ∧
      CompactClOk scr_pre scr1 mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
      (DefK6Inv scr0 → CompactSem scr0 scr_pre scr1 mv.toNat nv.toNat onc.toNat
        (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) pnu.fst.toNat (cid + 1)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ pnu m1 ⟨scr1, hnu1, hl1, hnv1, hs1, hcl1, hsem1, hm1⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      exact head_wp_jump rfl rfl (hStep pnu.fst scr1 m1 hnu1 hl1 hnv1 hs1 hcl1 hsem1 hm1))
    (fun _ hJs2 => ?_)
  refine scr_jnz_eq_imm (fun hsz0 => ?_) (fun hsz_nz => ?_)
  · refine wp_join0
      (fun m1 => ∃ scr1 : List (BitVec 32), scr1.length = scr_in.length ∧
        scr1[fkhNv]? = scr_in[fkhNv]? ∧ ShrinkInv scr0 scr1 mv acap ∧
        CompactClOk scr_pre scr1 mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
        (DefK6Inv scr0 → CompactSem scr0 scr_pre scr1 mv.toNat nv.toNat onc.toNat
          (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) nunits.toNat (cid + 1)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
      (fun _ m1 ⟨scr1, hl1, hnv1, hs1, hcl1, hsem1, hm1⟩ => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJs2 (nunits, ()) m1 ⟨scr1, Nat.le_succ_of_le hnu_le,
          hl1, hnv1, hs1, hcl1, hsem1, hm1⟩))
      (fun _ hJ3 => ?_)
    have h4199 : 4199 < scr3.length := scr_hdr_lt hfit3
    refine scr_imm_load_wp (n := 4199) rfl h4199 hm3 ?_
    refine scr_jnz_eq_imm (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ3 m3 ⟨scr3, hlen3, hnv3,
      hsok3, hcl3, fun hinv0 => (hsem3 hinv0).1, hm3⟩))
    refine scr_imm_store_wp (n := 4199) rfl h4199 hm3 fun m4 hm4 =>
      head_wp_jump rfl rfl (hJ3 m4 ⟨_, by rw [List.length_set, hlen3],
        by rw [List.getElem?_set_ne (by decide), hnv3],
        shrinkInv_set_hdr hsok3 h4199, compactClOk_set_4199 hcl3,
        fun hinv0 => compactSem_set_incons (by omega) hmv0_n (hsem3 hinv0).1 rfl
          (by rw [(hsem3 hinv0).2.2.2.1, hsz0]; rfl), hm4⟩)
  · refine wp_join_group (ts := [i32])
      (fun pnu m1 => ∃ scr1 : List (BitVec 32), pnu.fst.toNat ≤ new_nc.toNat + 1 ∧
        scr1.length = scr_in.length ∧ scr1[fkhNv]? = scr_in[fkhNv]? ∧ ShrinkInv scr0 scr1 mv acap ∧
        CompactClOk scr_pre scr1 mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
        (DefK6Inv scr0 → CompactSem scr0 scr_pre scr1 mv.toNat nv.toNat onc.toNat
          (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) pnu.fst.toNat (cid + 1)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
      (fun _ pnu m1 ⟨scr1, hnu1, hl1, hnv1, hs1, hcl1, hsem1, hm1⟩ => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs2 pnu m1 ⟨scr1, hnu1, hl1, hnv1, hs1,
          hcl1, hsem1, hm1⟩))
      (fun _ hJ3 => ?_)
    refine scr_jnz_eq_imm (fun hsz1 => ?_) (fun hsz_n1 => ?_)
    · have hnu_lt : nunits.toNat < 4 * mv.toNat := Nat.lt_of_le_of_lt hnu_le hnc_lt
      have hnu1 : (nunits + 1#32).toNat = nunits.toNat + 1 := scr_bv32_add1 (by omega)
      have hi41 := scr_reg_lt_ac 41 4 hnu_lt hfit3
      refine scr_off_store_wp (scr_base_add_lt ho_units hi41 hlt3) hi41 hm3 fun m4 hm4 => ?_
      refine head_wp_add (va := nunits) (vb := 1#32) rfl rfl ?_; dsimp only
      have hnc3_4 : (scr3[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
        rw [hcl3.2.2.2.1]; have := hok_pre.2.2.2.2.1; rwa [hmv_pre, Option.getD_some] at this
      exact head_wp_jump rfl rfl (hJ3 (nunits + 1#32, ()) m4
        ⟨_, by dsimp only; rw [hnu1]; exact Nat.succ_le_succ hnu_le, by rw [List.length_set, hlen3],
          by rw [List.getElem?_set_ne (by unfold fkhNv; omega), hnv3],
          shrinkInv_k_ge hsok3 hi41 scr_ge4224,
          compactClOk_set_units hcl3 (Nat.le_add_right _ _),
          fun hinv0 => by
            dsimp only; rw [hnu1]
            exact compactSem_set_unit hmv_lo hnv_le hmv0_n hnv0_n hnc3_4 hnc_lt hnu_lt hi41
              (hsem3 hinv0).1 rfl (by rw [(hsem3 hinv0).2.2.2.1, hsz1]; rfl), hm4⟩)
    · have hsz_ge2 : 2 ≤ sz.toNat := scr_bv32_ge2_of_ne hsz_nz hsz_n1
      have h1 : (1 : BitVec 32).toNat = 1 := rfl
      have hd0 : 4224 + 47 * mv.toNat + dst_off.toNat < scr3.length := scr_ar_lt (by omega) hfit3
      have hd1 : 4224 + 47 * mv.toNat + dst_off.toNat + (1 : BitVec 32).toNat < scr3.length :=
        scr_ar2_lt (by omega) hfit3
      refine scr_off_load_wp (scr_base_add_lt ho_ar hd0 hlt3) hd0 hm3 ?_
      refine scr_add2_imm_load_wp (scr_base_add2_lt ho_ar hd1 hlt3) hd1 hm3 ?_
      have hok3 : FidK6BufOk scr3 := shrink_bufOk_of_compact hok_pre hmv_pre hac_pre hcl3
        (by rw [hlen3, hlen])
      refine wp_call_of_spec _ _ (hWatch (hp, new_nc, _, _, sz, ()) _ _ X ?_)
      refine ⟨h, scr3, R, hok3, hm3, fun scr' m' hl' hpres hwpost hm' => ?_⟩
      have hpres' : ∀ idx < scr3.length, (idx < 4224 + 11 * mv.toNat ∨
          (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
          4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr3[idx]? := by
        intro idx hix hdisj
        rw [hcl3.2.2.1, Option.getD_some] at hpres
        exact hpres idx hix (by rcases hdisj with _ | ⟨_, _⟩ | _ <;> omega)
      refine head_wp_jump rfl rfl (hJ3 (nunits, ()) m' ⟨scr', Nat.le_succ_of_le hnu_le,
        hl'.trans hlen3,
        by rw [hpres' fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega)), hnv3],
        shrinkInv_of_watch hsok3 hl' hpres' (by rw [← hsok3.1, hlen3]; omega),
        compactClOk_of_watch hcl3 hl' (Nat.le_trans (Nat.le_add_right _ _) hfit3) hpres',
        fun hinv0 => ?_, hm'⟩)
      have ⟨hcs3, hw3, hoff3, hsz3, hlits3⟩ := hsem3 hinv0
      have hl0_eq : (scr3[4224 + 47 * mv.toNat + dst_off.toNat]'hd0).toNat =
          dk6Lit scr3 new_nc.toNat 0 := by
        dsimp only [dk6Lit]; rw [hcl3.2.2.1, Option.getD_some, hoff3, Nat.add_zero,
          List.getElem?_eq_getElem hd0, Option.getD_some]
      have hd1' : 4224 + 47 * mv.toNat + dst_off.toNat + 1 < scr3.length := by omega
      have hl1_eq : (scr3[4224 + 47 * mv.toNat + dst_off.toNat + 1]'hd1).toNat =
          dk6Lit scr3 new_nc.toNat 1 := by
        dsimp only [dk6Lit]; rw [hcl3.2.2.1, Option.getD_some, hoff3,
          List.getElem?_eq_getElem hd1', Option.getD_some]
      have hfit_al : 4224 + 47 * mv.toNat + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr3.length := by
        have := hok_pre.2.2.2.2.2.1; rw [hac_pre, Option.getD_some] at this; omega
      exact compactSem_of_watch hmv_lo hnv_le hmv0_n hnv0_n hfit_al
        (by rw [hcl3.2.2.2.1]; exact hnc_pre_lt) hnc_lt
        (Nat.le_of_lt (Nat.lt_of_le_of_lt hnu_le hnc_lt)) rfl hsz_ge2 hsz3.symm
        (by rw [hl0_eq]; exact hlits3 0 (by omega)) (by rw [hl1_eq]; exact hlits3 1 (by omega))
        hl0_eq hl1_eq hcs3 hw3 hpres' hwpost

public theorem shrink_compact_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre : List (BitVec 32)} {R : Mem 64 → Prop} {m_pre : Mem 64}
    {hp : BitVec 64}
    {mv nv onc acap o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {cont : BitVec 32 → BitVec 32 → Expr Val Cont [Ty.bool]}
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (honc_2mv : onc.toNat ≤ 2 * mv.toNat)
    (honc_le : onc.toNat ≤ (scr_pre[fkhNc]?.getD 0#32).toNat)
    (hmv0 : scr0[fkhMaxV]? = some mv) (hnv0 : scr0[fkhNv]? = some nv)
    (honc0 : scr0[fkhOrigNc]? = some onc)
    (ho_off : o_cl_off.toNat = 4224 + 29 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (ho_units : o_cl_units.toNat = 4224 + 41 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_pre : FidK6BufOk scr_pre)
    (hmv_pre : scr_pre[fkhMaxV]? = some mv) (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hsok_pre : ShrinkInv scr0 scr_pre mv acap)
    (hsem_pre : DefK6Inv scr0 →
      DefK6ClausesOk scr_pre ∧
      (scr_pre[fkhMaxV]? = scr0[fkhMaxV]? ∧ scr_pre[fkhOrigNc]? = scr0[fkhOrigNc]? ∧
        (∀ c < onc.toNat,
          scr_pre[4224 + 29 * mv.toNat + c]? = scr0[4224 + 29 * mv.toNat + c]? ∧
          scr_pre[4224 + 33 * mv.toNat + c]? = scr0[4224 + 33 * mv.toNat + c]? ∧
          scr_pre[4224 + 37 * mv.toNat + c]? = scr0[4224 + 37 * mv.toNat + c]?) ∧
        (∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
          scr_pre[4224 + 47 * mv.toNat + k]? = scr0[4224 + 47 * mv.toNat + k]?)) ∧
      scr_pre[fkhAlen]? = scr0[fkhAlen]? ∧
      CompactSem scr0 scr_pre scr_pre mv.toNat nv.toNat onc.toNat 0 0 0 0)
    (hm_pre : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_pre ⋆ R) m_pre)
    (hFalse : ∀ scr' m', ShrinkInv scr0 scr' mv acap →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (false, ()) m')
    (hCont : ∀ dst_off nunits scr' m', dst_off.toNat ≤ acap.toNat → nunits.toNat ≤ 4 * mv.toNat →
      (∃ onc' : BitVec 32, onc'.toNat ≤ 4 * mv.toNat ∧
        scr'[fkhNc]? = some onc' ∧ scr'[fkhOrigNc]? = some onc') →
      scr'[fkhNv]? = scr_pre[fkhNv]? →
      scr'[fkhAlen]? = some dst_off → scr'[fkhNunits]? = some nunits →
      FidK6BufOk scr' → ShrinkInv scr0 scr' mv acap →
      (DefK6Inv scr0 → DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X (cont dst_off nunits) m') :
    wp Γ Q X (shrinkCompactExpr hp h.scratch_buf onc acap
      o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena cont) m_pre := by
  have honc : onc.toNat ≤ 4 * mv.toNat := by omega
  have hfit_pre := fidK6BufOk_fit hok_pre
  have hlt_pre := fidK6BufOk_len_lt hok_pre
  rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hfit_pre
  have hmv0_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv0, Option.getD_some]
  have hnv0_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat := by rw [hnv0, Option.getD_some]
  have honc0_n : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc.toNat := by rw [honc0, Option.getD_some]
  refine wp_while_state (ts := [i32, i32, i32, i32])
    (fun st : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
    (fun st => onc.toNat - st.2.2.2.toNat)
    (fun st m1 => ∃ scr1 : List (BitVec 32),
      st.1.toNat ≤ st.2.2.2.toNat ∧ st.2.2.2.toNat ≤ onc.toNat ∧
      st.2.2.1.toNat ≤ st.1.toNat ∧ scr1.length = scr_pre.length ∧
      scr1[fkhNv]? = scr_pre[fkhNv]? ∧
      ShrinkInv scr0 scr1 mv acap ∧
      CompactClOk scr_pre scr1 mv acap st.1.toNat st.2.1.toNat ∧
      (DefK6Inv scr0 → CompactSem scr0 scr_pre scr1 mv.toNat nv.toNat onc.toNat
        st.1.toNat st.2.1.toNat st.2.2.1.toNat st.2.2.2.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL (0#32, 0#32, 0#32, 0#32) m_pre ⟨scr_pre, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, rfl, rfl, hsok_pre, compactClOk_init hok_pre hmv_pre hac_pre,
      fun hinv0 => (hsem_pre hinv0).2.2.2, hm_pre⟩)) ?_
  rintro _ ⟨new_nc, dst_off, nunits, cid⟩ m1
    ⟨scr1, hnc_cid, hcid_le, hnu_le, hl1, hnv1, hs1, hcl1, hsem1, hm1⟩ ih
  dsimp only at hnc_cid hcid_le hnu_le hcl1 hsem1 ih
  rw [Blocks.get_here]; dsimp only
  refine scr_jnz_ult (fun hcid_lt => ?_) (fun hcid_ge => ?_)
  · refine scr_off_load_wp (scr_base_add ho_meta (by omega)) (by omega) hm1 ?_
    refine wp_join_group (ts := [i32, i32, i32])
      (fun ps m2 => ∃ scr2 : List (BitVec 32),
        ps.fst.toNat ≤ cid.toNat + 1 ∧ ps.snd.snd.fst.toNat ≤ ps.fst.toNat ∧
        scr2.length = scr_pre.length ∧ scr2[fkhNv]? = scr_pre[fkhNv]? ∧
        ShrinkInv scr0 scr2 mv acap ∧
        CompactClOk scr_pre scr2 mv acap ps.fst.toNat ps.snd.fst.toNat ∧
        (DefK6Inv scr0 → CompactSem scr0 scr_pre scr2 mv.toNat nv.toNat onc.toNat
          ps.fst.toNat ps.snd.fst.toNat ps.snd.snd.fst.toNat (cid.toNat + 1)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
      (fun _ ps m2 ⟨scr2, hp1, hpnu, hl2, hnv2, hs2, hcl2, hsem2, hm2⟩ => by
        rw [Blocks.get_here]
        have hc1 : (cid + 1#32).toNat = cid.toNat + 1 := scr_bv32_add1 (by omega)
        refine head_wp_add (va := cid) (vb := 1#32) rfl rfl ?_; dsimp only
        exact head_wp_jump rfl rfl (ih (ps.fst, ps.snd.fst, ps.snd.snd.fst, cid + 1#32) m2
          (by dsimp only; rw [hc1]; omega)
          ⟨scr2, by dsimp only; rw [hc1]; omega, by dsimp only; rw [hc1]; omega,
            hpnu, hl2, hnv2, hs2, hcl2, by dsimp only; rw [hc1]; exact hsem2, hm2⟩))
      (fun _ hJstep => ?_)
    refine scr_jnz_and_ne0 (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJstep (new_nc, dst_off, nunits, ()) m1
        ⟨scr1, by dsimp only; omega, hnu_le, hl1, hnv1, hs1, hcl1, fun hinv0 => by
          have ⟨hcl_p, hpre_eq, _, _⟩ := hsem_pre hinv0
          exact compactSem_skip hcl_p (by rw [hpre_eq.2.1, honc0_n]) (hsem1 hinv0) hcid_lt, hm1⟩))
    refine head_wp_and (va := scr1[4224 + 33 * mv.toNat + cid.toNat]'(by omega))
      (vb := 65535#32) rfl rfl ?_; dsimp only
    let sz := scr1[4224 + 33 * mv.toNat + cid.toNat]'(by omega) &&& 65535#32
    have hsz_and : sz.toNat < 65536 := scr_bv32_and_ffff_lt _
    refine scr_off_load_wp (scr_base_add ho_off (by omega)) (by omega) hm1 ?_
    refine scr_off_load_wp (scr_base_add ho_aux (by omega)) (by omega) hm1 ?_
    refine head_wp_add rfl rfl ?_; dsimp only
    refine scr_jnz_ugt (fun _ => head_wp_ret rfl (hFalse scr1 m1 hs1 hm1)) (fun _ => ?_)
    refine head_wp_add (va := dst_off) (vb := sz) rfl rfl ?_; dsimp only
    refine scr_jnz_ugt (fun _ => head_wp_ret rfl (hFalse scr1 m1 hs1 hm1)) (fun hdst_not => ?_)
    have hcid_eqs := hcl1.2.2.2.2.2.2.2 cid.toNat hnc_cid (by omega)
    have hsrc_eq_pre : (scr1[4224 + 29 * mv.toNat + cid.toNat]'(by omega)).toNat =
        dk6Off scr_pre cid.toNat := by
      dsimp only [dk6Off]; rw [hmv_pre, Option.getD_some, ← hcid_eqs.1, scr_getElem_getD (by omega)]
    have hsz_eq_pre : sz.toNat = dk6Sz scr_pre cid.toNat := by
      dsimp only [sz, dk6Sz, dk6Meta]
      rw [hmv_pre, Option.getD_some, ← hcid_eqs.2.1, scr_getElem_getD (by omega)]
    have haux_eq_pre : (scr1[4224 + 37 * mv.toNat + cid.toNat]'(by omega)).toNat =
        dk6Aux scr_pre cid.toNat := by
      dsimp only [dk6Aux]
      rw [hmv_pre, Option.getD_some, ← hcid_eqs.2.2, scr_getElem_getD (by omega)]
    have hsrc_le : (scr1[4224 + 29 * mv.toNat + cid.toNat]'(by omega)).toNat +
        sz.toNat ≤ acap.toNat := by
      have hp0 := hok_pre.2.2.2.2.2.2 cid.toNat (by omega)
      rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hp0
      rw [scr_getElem_getD (by omega), hcid_eqs.1]
      dsimp only [sz]; rw [scr_getElem_getD (by omega), hcid_eqs.2.1]; exact hp0.1
    have hdst_le : dst_off.toNat + sz.toNat ≤ acap.toNat := by
      have hd_ac := hcl1.2.1
      rw [scr_bv32_add (by omega)] at hdst_not; exact hdst_not
    refine wp_join0
      (fun m2 => ∃ scr2 : List (BitVec 32), scr2.length = scr_pre.length ∧
        ShrinkInv scr0 scr2 mv acap ∧
        CompactClOk scr_pre scr2 mv acap new_nc.toNat dst_off.toNat ∧
        (∀ idx, idx < 4224 + 47 * mv.toNat + dst_off.toNat → scr2[idx]? = scr1[idx]?) ∧
        (∀ k, dst_off.toNat + sz.toNat ≤ k →
          scr2[4224 + 47 * mv.toNat + k]? = scr1[4224 + 47 * mv.toNat + k]?) ∧
        (DefK6Inv scr0 → ∀ m < dk6Sz scr_pre cid.toNat,
          scr2[4224 + 47 * mv.toNat + dst_off.toNat + m]? =
            scr_pre[4224 + 47 * mv.toNat + dk6Off scr_pre cid.toNat + m]?) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
      (fun _ m2 ⟨scr2, hl2, hs2, hcl2, hlo2, hhi2, hcp2, hm2⟩ => by
        rw [Blocks.get_here]
        exact shrink_compact_cls_wp (nv := nv) (onc := onc) (new_nc := new_nc)
          (dst_off := dst_off) (nunits := nunits) (cid := cid.toNat)
          hWatch hmv_lo hmv_hi hnv_le hmv0 hnv0 ho_off ho_meta ho_aux ho_units ho_ar
          hok_pre hmv_pre hac_pre hs2 hcl2 hl2 (by omega) (by omega) (by omega) (by omega)
          hnu_le hsz_and hdst_le
          (fun hinv0 => by
            have ⟨hcl_p, hpre_eq, hpre_al, _⟩ := hsem_pre hinv0
            have hfit_al :
                4224 + 47 * mv.toNat + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr2.length := by
              have := hok_pre.2.2.2.2.2.1; rw [hac_pre, Option.getD_some] at this; omega
            have hres := compactSem_after_cls hinv0 hcl_p hmv0_n hnv0_n honc0_n hpre_eq hpre_al
              hmv_lo (by omega) (by omega) hcid_lt hnc_cid hfit_al (hsem1 hinv0) hlo2 hhi2
              (hcp2 hinv0) rfl hsz_eq_pre hsz_and haux_eq_pre rfl
            exact ⟨⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
              hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.1,
              hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.1,
              hres.2.2.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              let ⟨chs, hch, hwl⟩ := hres.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              ⟨chs, hch, fun w hw => Nat.lt_trans (hwl w hw) (by omega)⟩⟩,
              hres.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
          hm2
          (fun nunits' scr3 m3 hnu3 hl3 hnv3 hs3 hcl3 hsem3 hm3 =>
            hJstep (new_nc + 1#32, dst_off + sz, nunits', ()) m3 ⟨scr3, by
              dsimp only; rw [scr_bv32_add1 (by omega)]; omega, by
              dsimp only; rw [scr_bv32_add1 (by omega)]; exact hnu3, hl3.trans hl2,
              by rw [hnv3, hlo2 fkhNv (by unfold fkhNv; omega), hnv1], hs3, by
              dsimp only; rw [scr_bv32_add1 (by omega), scr_bv32_add (by omega)]; exact hcl3,
              by dsimp only; rw [scr_bv32_add1 (by omega), scr_bv32_add (by omega)]; exact hsem3,
              hm3⟩))
      (fun _ hJsh =>
        shrink_shift_loop_wp hmv_lo hmv_hi ho_ar hs1 hcl1 (by omega) (by omega) hsrc_le hdst_le
          hm1 fun scr2 m2 hl2 hs2 hcl2 hlo2 hhi2 hcp2 hm2 => hJsh m2 ⟨scr2, hl2.trans hl1, hs2,
            hcl2, hlo2, hhi2, fun hinv0 m hm => by
              have hcs1 := hsem1 hinv0
              have ⟨hcl_p, hpre_eq, _, _⟩ := hsem_pre hinv0
              have hcid_nc_p : cid.toNat < (scr_pre[fkhNc]?.getD 0#32).toNat := by
                have := hcl_p.2.1; rw [hpre_eq.2.1, honc0_n] at this; omega
              have hcid_end := (hcl_p.2.2.1 cid.toNat hcid_nc_p).1
              have hcid_sz_al : dk6Off scr_pre cid.toNat + dk6Sz scr_pre cid.toNat ≤
                  (scr_pre[fkhAlen]?.getD 0#32).toNat := by
                unfold dk6End at hcid_end; split at hcid_end <;> omega
              rw [← hsrc_eq_pre]
              exact hcp2 (by rw [hsrc_eq_pre]; exact hcs1.2.2.2.2.2.2.2.1 hcid_lt)
                (fun k hk1 hk2 => hcs1.2.2.2.2.2.2.2.2.2.1 k hk1
                  (by rw [hsrc_eq_pre, hsz_eq_pre] at hk2; omega))
                m (by rw [hsz_eq_pre]; exact hm),
            hm2⟩)
  · have hcid_eq : cid.toNat = onc.toNat := by omega
    have hfit1 : 4224 + 47 * mv.toNat + acap.toNat ≤ scr1.length := hl1 ▸ hfit_pre
    have h4193 : 4193 < scr1.length := scr_hdr_lt hfit1
    have h4194 : 4194 < scr1.length := scr_hdr_lt hfit1
    have h4206 : 4206 < scr1.length := scr_hdr_lt hfit1
    have h4211 : 4211 < scr1.length := scr_hdr_lt hfit1
    refine scr_imm_store_wp (n := 4193) rfl h4193 hm1 fun _ hmf1 => ?_
    refine scr_imm_store_wp (n := 4194) rfl (scr_len_set_lt h4194) hmf1 fun _ hmf2 => ?_
    refine scr_imm_store_wp (n := 4206) rfl
      (scr_len_set_lt (scr_len_set_lt h4206)) hmf2 fun _ hmf3 => ?_
    refine scr_imm_store_wp (n := 4211) rfl
      (scr_len_set_lt (scr_len_set_lt (scr_len_set_lt h4211))) hmf3 fun mf hmf => ?_
    have hfin := shrink_bufOk_of_finish_compact (nu_v := nunits) hok_pre hmv_pre hac_pre hcl1 hl1
    have hs_f : ShrinkInv scr0
        ((((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set 4211 nunits) mv acap :=
      shrinkInv_set_hdr (shrinkInv_set_hdr (shrinkInv_set_hdr (shrinkInv_set_hdr hs1 h4193)
        (scr_len_set_lt h4194)) (scr_len_set_lt (scr_len_set_lt h4206)))
        (scr_len_set_lt (scr_len_set_lt (scr_len_set_lt h4211)))
    refine scr_jnz_ult_imm (fun _ => head_wp_ret rfl (hFalse _ mf hs_f hmf)) (fun _ => ?_)
    have hdo_le := hcl1.2.1; have hnc_4 := hcl1.1
    let scr_f := (((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set 4211 nunits
    have hnv_f : scr_f[fkhNv]? = scr_pre[fkhNv]? := by
      dsimp only [scr_f]; unfold fkhNv
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
      exact hnv1
    have hal_f : scr_f[fkhAlen]? = some dst_off := by
      dsimp only [scr_f]; unfold fkhAlen; rw [List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; exact h4206)]
    have hnu_f : scr_f[fkhNunits]? = some nunits := by
      dsimp only [scr_f]; unfold fkhNunits; rw [List.getElem?_set_self (by simp; exact h4211)]
    exact hCont dst_off nunits _ mf hdo_le (Nat.le_trans hnu_le hnc_4)
      ⟨new_nc, hnc_4, hfin.2.2.2.1, hfin.2.2.2.2⟩ hnv_f hal_f hnu_f hfin.1 hs_f
      (fun hinv0 => compactSem_finish hinv0 hmv0_n hnv0_n honc0_n honc_2mv (by omega) hnu_le
        hfin.1 (hcid_eq ▸ hsem1 hinv0) rfl) hmf

/-! ## 3. Queue-Shuffle Phase WP (`shrink_qshuffle_wp`) -/

private theorem shrink_qshuffle_append_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in scr4 : List (BitVec 32)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {hp : BitVec 64} {mv nv o_qprev o_qnext o_qst idx qs : BitVec 32} {Js : Cont [i32]}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hidx_nv : idx.toNat < nv.toNat)
    (ho_qp : o_qprev.toNat = 4224 + 2 * mv.toNat)
    (ho_qn : o_qnext.toNat = 4224 + 3 * mv.toNat)
    (ho_qs : o_qst.toNat = 4224 + 4 * mv.toNat)
    (hok4 : FidK6BufOk scr4) (hmv4 : scr4[fkhMaxV]? = some mv)
    (hac4 : scr4[fkhAcap]? = scr_in[fkhAcap]?) (hnc4 : scr4[fkhNc]? = scr_in[fkhNc]?)
    (honc4 : scr4[fkhOrigNc]? = scr_in[fkhOrigNc]?)
    (hnv4 : scr4[fkhNv]? = scr_in[fkhNv]?)
    (hal4 : scr4[fkhAlen]? = scr_in[fkhAlen]?) (hnu4 : scr4[fkhNunits]? = scr_in[fkhNunits]?)
    (hs4 : ShrinkInv scr0 scr4 mv (scr_in[fkhAcap]?.getD 0#32))
    (hsem4 : DefK6Inv scr0 → DefK6Inv scr4 ∧ DefK6OrigSubset scr0 scr4)
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
    (hStep : ∀ scr' m', FidK6BufOk scr' → scr'[fkhMaxV]? = some mv →
      scr'[fkhAcap]? = scr_in[fkhAcap]? → scr'[fkhNc]? = scr_in[fkhNc]? →
      scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? → scr'[fkhNv]? = scr_in[fkhNv]? →
      scr'[fkhAlen]? = scr_in[fkhAlen]? → scr'[fkhNunits]? = scr_in[fkhNunits]? →
      ShrinkInv scr0 scr' mv (scr_in[fkhAcap]?.getD 0#32) →
      (DefK6Inv scr0 → DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Js (qs + 1#32, ()) m') :
    wp Γ Q X (shrinkQShuffleAppendExpr h.scratch_buf nv o_qprev o_qnext o_qst idx qs Js) m4 := by
  have hfit4 := fidK6BufOk_fit hok4
  have hlt4 := fidK6BufOk_len_lt hok4
  rw [hmv4, hac4, Option.getD_some] at hfit4
  have hidx_mv : idx.toNat < 1 * mv.toNat := by
    rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le hidx_nv hnv_le
  have h4201 : 4201 < scr4.length := scr_hdr_lt hfit4
  have hi_qp := scr_reg_lt_ac 2 1 hidx_mv hfit4
  have hi_qn := scr_reg_lt_ac 3 1 hidx_mv hfit4
  refine scr_imm_load_wp (n := 4201) rfl h4201 hm4 ?_
  generalize scr4[4201]'h4201 = ol
  refine scr_off_store_wp (scr_base_add_lt ho_qp hi_qp hlt4) hi_qp hm4 fun _ hm4p => ?_
  refine scr_off_store_imm_wp (scr_base_add_lt ho_qn hi_qn hlt4)
    (scr_len_set_lt hi_qn) hm4p fun m4n hm4n => ?_
  have hb4p := shrink_bufOk_set_outside (idx := 4224 + 2 * mv.toNat + idx.toNat) (v := ol)
    hok4 hmv4 rfl (Or.inr (Or.inl (scr_in_lo29 2 1 hidx_mv)))
  have hs4p := shrinkInv_k_ge (idx := 4224 + 2 * mv.toNat + idx.toNat) (v := ol)
    hs4 hi_qp scr_ge4224
  have hb4n := shrink_bufOk_set_outside (idx := 4224 + 3 * mv.toNat + idx.toNat)
    (v := (4294967295 : BitVec 32)) hb4p.1 hb4p.2.1 rfl (Or.inr (Or.inl (scr_in_lo29 3 1 hidx_mv)))
  have hs4n := shrinkInv_k_ge (idx := 4224 + 3 * mv.toNat + idx.toNat)
    (v := (4294967295 : BitVec 32)) hs4p (scr_len_set_lt hi_qn) scr_ge4224
  let scr4n := (scr4.set (4224 + 2 * mv.toNat + idx.toNat) ol).set
    (4224 + 3 * mv.toNat + idx.toNat) (4294967295 : BitVec 32)
  have hsem4n : DefK6Inv scr0 → DefK6Inv scr4n ∧ DefK6OrigSubset scr0 scr4n := fun hinv0 => by
    have ⟨hi4, hs4'⟩ := hsem4 hinv0
    have ⟨hip, hsp⟩ := dk6_inv_origSubset_of_set_irrel hi4 hs4' hb4p.1
      (Or.inr (Or.inr (Or.inl (by rw [hmv4, Option.getD_some]; omega))))
    exact dk6_inv_origSubset_of_set_irrel hip hsp hb4n.1
      (Or.inr (Or.inr (Or.inl (by rw [hb4p.2.1, Option.getD_some]; omega))))
  have hnv4n : scr4n[fkhNv]? = scr_in[fkhNv]? := by
    dsimp only [scr4n]
    rw [List.getElem?_set_ne (by unfold fkhNv; omega),
      List.getElem?_set_ne (by unfold fkhNv; omega), hnv4]
  have hal4n : scr4n[fkhAlen]? = scr_in[fkhAlen]? := by
    dsimp only [scr4n]
    rw [List.getElem?_set_ne (by unfold fkhAlen; omega),
      List.getElem?_set_ne (by unfold fkhAlen; omega), hal4]
  have hnu4n : scr4n[fkhNunits]? = scr_in[fkhNunits]? := by
    dsimp only [scr4n]
    rw [List.getElem?_set_ne (by unfold fkhNunits; omega),
      List.getElem?_set_ne (by unfold fkhNunits; omega), hnu4]
  refine wp_join0
    (fun m5 => ∃ scr5 : List (BitVec 32), FidK6BufOk scr5 ∧
      scr5[fkhMaxV]? = some mv ∧ scr5[fkhAcap]? = scr_in[fkhAcap]? ∧
      scr5[fkhNc]? = scr_in[fkhNc]? ∧ scr5[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      scr5[fkhNv]? = scr_in[fkhNv]? ∧
      scr5[fkhAlen]? = scr_in[fkhAlen]? ∧ scr5[fkhNunits]? = scr_in[fkhNunits]? ∧
      ShrinkInv scr0 scr5 mv (scr_in[fkhAcap]?.getD 0#32) ∧
      (DefK6Inv scr0 → DefK6Inv scr5 ∧ DefK6OrigSubset scr0 scr5) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr5 ⋆ R) m5)
    (fun _ m5 ⟨scr5, hok5, hmv5, hac5, hnc5, honc5, hnv5, hal5, hnu5, hs5, hsem5, hm5⟩ => by
      rw [Blocks.get_here]
      have hfit5 := fidK6BufOk_fit hok5
      have hlt5 := fidK6BufOk_len_lt hok5
      rw [hmv5, hac5, Option.getD_some] at hfit5
      have h5_4201 : 4201 < scr5.length := scr_hdr_lt hfit5
      have h5_4203 : 4203 < scr5.length := scr_hdr_lt hfit5
      have hi_qs := scr_reg_lt_ac 4 1 hidx_mv hfit5
      refine scr_imm_store_wp (n := 4201) rfl h5_4201 hm5 fun _ hm5a => ?_
      refine scr_imm_load_wp (n := 4203) rfl (scr_len_set_lt h5_4203) hm5a ?_
      generalize (scr5.set 4201 idx)[4203]'(scr_len_set_lt h5_4203) = st
      refine head_wp_add (va := st) (vb := 1#32) rfl rfl ?_; dsimp only
      refine scr_imm_store_wp (n := 4203) rfl (scr_len_set_lt h5_4203) hm5a fun _ hm5b => ?_
      refine scr_off_store_wp (scr_base_add_lt ho_qs hi_qs hlt5)
        (scr_len_set_lt (scr_len_set_lt hi_qs)) hm5b fun m5c hm5c => ?_
      refine head_wp_add (va := qs) (vb := 1#32) rfl rfl ?_; dsimp only
      have hb5a := shrink_bufOk_set_outside (idx := 4201) (v := idx) hok5 hmv5 rfl
        (Or.inl ⟨by decide, by decide⟩)
      have hb5b := shrink_bufOk_set_outside (idx := 4203) (v := st + 1#32) hb5a.1 hb5a.2.1 rfl
        (Or.inl ⟨by decide, by decide⟩)
      have hb5c := shrink_bufOk_set_outside (idx := 4224 + 4 * mv.toNat + idx.toNat)
        (v := st + 1#32) hb5b.1 hb5b.2.1 rfl (Or.inr (Or.inl (scr_in_lo29 4 1 hidx_mv)))
      have hs5a := shrinkInv_set_hdr (idx := 4201) (v := idx) hs5 h5_4201
      have hs5b := shrinkInv_set_hdr (idx := 4203) (v := st + 1#32) hs5a (scr_len_set_lt h5_4203)
      have hs5c := shrinkInv_k_ge (idx := 4224 + 4 * mv.toNat + idx.toNat) (v := st + 1#32)
        hs5b (scr_len_set_lt (scr_len_set_lt hi_qs)) scr_ge4224
      exact head_wp_jump rfl rfl (hStep _ m5c hb5c.1 hb5c.2.1
        (by rw [hb5c.2.2.1, hb5b.2.2.1, hb5a.2.2.1, hac5])
        (by rw [hb5c.2.2.2.1, hb5b.2.2.2.1, hb5a.2.2.2.1, hnc5])
        (by rw [hb5c.2.2.2.2, hb5b.2.2.2.2, hb5a.2.2.2.2, honc5])
        (by rw [List.getElem?_set_ne (by unfold fkhNv; omega),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), hnv5])
        (by rw [List.getElem?_set_ne (by unfold fkhAlen; omega),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), hal5])
        (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), hnu5])
        hs5c (fun hinv0 => by
          have ⟨h5i, h5s⟩ := hsem5 hinv0
          have ⟨hai, has⟩ := dk6_inv_origSubset_of_set_irrel h5i h5s hb5a.1
            (Or.inr (Or.inl ⟨by decide, by decide⟩))
          have ⟨hbi, hbs⟩ := dk6_inv_origSubset_of_set_irrel hai has hb5b.1
            (Or.inr (Or.inl ⟨by decide, by decide⟩))
          exact dk6_inv_origSubset_of_set_irrel hbi hbs hb5c.1
            (Or.inr (Or.inr (Or.inl (by rw [hb5b.2.1, Option.getD_some]; omega))))) hm5c))
    (fun _ hJ3 => ?_)
  refine scr_jnz_ult (fun hol_lt => ?_) (fun _ => ?_)
  · have hol_mv : ol.toNat < 1 * mv.toNat := by
      rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le hol_lt hnv_le
    have hi_ol := scr_reg_lt_ac 3 1 hol_mv hfit4
    refine scr_off_store_wp (scr_base_add_lt ho_qn hi_ol hlt4)
      (scr_len_set_lt (scr_len_set_lt hi_ol)) hm4n fun m5 hm5 => ?_
    have hb5 := shrink_bufOk_set_outside (idx := 4224 + 3 * mv.toNat + ol.toNat) (v := idx)
      hb4n.1 hb4n.2.1 rfl (Or.inr (Or.inl (scr_in_lo29 3 1 hol_mv)))
    have hs5 := shrinkInv_k_ge (idx := 4224 + 3 * mv.toNat + ol.toNat) (v := idx)
      hs4n (scr_len_set_lt (scr_len_set_lt hi_ol)) scr_ge4224
    exact head_wp_jump rfl rfl (hJ3 m5 ⟨_, hb5.1, hb5.2.1,
      by rw [hb5.2.2.1, hb4n.2.2.1, hb4p.2.2.1, hac4],
      by rw [hb5.2.2.2.1, hb4n.2.2.2.1, hb4p.2.2.2.1, hnc4],
      by rw [hb5.2.2.2.2, hb4n.2.2.2.2, hb4p.2.2.2.2, honc4],
      by rw [List.getElem?_set_ne (by unfold fkhNv; omega), hnv4n],
      by rw [List.getElem?_set_ne (by unfold fkhAlen; omega), hal4n],
      by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), hnu4n], hs5,
      fun hinv0 => let ⟨hi, hs⟩ := hsem4n hinv0
        dk6_inv_origSubset_of_set_irrel hi hs hb5.1
          (Or.inr (Or.inr (Or.inl (by rw [hb4n.2.1, Option.getD_some]; omega)))), hm5⟩)
  · have h4200 : 4200 < scr4.length := scr_hdr_lt hfit4
    refine scr_imm_store_wp (n := 4200) rfl
      (scr_len_set_lt (scr_len_set_lt h4200)) hm4n fun m5 hm5 => ?_
    have hb5 := shrink_bufOk_set_outside (idx := 4200) (v := idx) hb4n.1 hb4n.2.1 rfl
      (Or.inl ⟨by decide, by decide⟩)
    have hs5 := shrinkInv_set_hdr (idx := 4200) (v := idx) hs4n
      (scr_len_set_lt (scr_len_set_lt h4200))
    exact head_wp_jump rfl rfl (hJ3 m5 ⟨_, hb5.1, hb5.2.1,
      by rw [hb5.2.2.1, hb4n.2.2.1, hb4p.2.2.1, hac4],
      by rw [hb5.2.2.2.1, hb4n.2.2.2.1, hb4p.2.2.2.1, hnc4],
      by rw [hb5.2.2.2.2, hb4n.2.2.2.2, hb4p.2.2.2.2, honc4],
      by rw [List.getElem?_set_ne (by decide), hnv4n],
      by rw [List.getElem?_set_ne (by decide), hal4n],
      by rw [List.getElem?_set_ne (by decide), hnu4n], hs5,
      fun hinv0 => let ⟨hi, hs⟩ := hsem4n hinv0
        dk6_inv_origSubset_of_set_irrel hi hs hb5.1 (Or.inr (Or.inl ⟨by decide, by decide⟩)), hm5⟩)

public theorem shrink_qshuffle_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv nv o_qprev o_qnext o_qst : BitVec 32}
    {cont : Expr Val Cont [Ty.bool]}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_pos : 0 < nv.toNat) (hnv_le : nv.toNat ≤ mv.toNat)
    (ho_qp : o_qprev.toNat = 4224 + 2 * mv.toNat)
    (ho_qn : o_qnext.toNat = 4224 + 3 * mv.toNat)
    (ho_qs : o_qst.toNat = 4224 + 4 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hsok_in : ShrinkInv scr0 scr_in mv (scr_in[fkhAcap]?.getD 0#32))
    (hsem_in : DefK6Inv scr0 → DefK6Inv scr_in ∧ DefK6OrigSubset scr0 scr_in)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv →
      scr'[fkhAcap]? = scr_in[fkhAcap]? →
      scr'[fkhNc]? = scr_in[fkhNc]? →
      scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      scr'[fkhNv]? = scr_in[fkhNv]? →
      scr'[fkhAlen]? = scr_in[fkhAlen]? →
      scr'[fkhNunits]? = scr_in[fkhNunits]? →
      ShrinkInv scr0 scr' mv (scr_in[fkhAcap]?.getD 0#32) →
      (DefK6Inv scr0 → DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (shrinkQShuffleExpr hp h.scratch_buf nv o_qprev o_qnext o_qst cont) m_in := by
  have hfit_in := fidK6BufOk_fit hok_in
  have hlt_in := fidK6BufOk_len_lt hok_in
  rw [hmv_in, Option.getD_some] at hfit_in
  refine wp_while_state (fun qs : BitVec 32 => (qs, ())) (fun qs => nv.toNat - qs.toNat)
    (fun qs m1 => ∃ scr1 : List (BitVec 32), qs.toNat ≤ nv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧
      scr1[fkhAcap]? = scr_in[fkhAcap]? ∧ scr1[fkhNc]? = scr_in[fkhNc]? ∧
      scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧ scr1[fkhNv]? = scr_in[fkhNv]? ∧
      scr1[fkhAlen]? = scr_in[fkhAlen]? ∧ scr1[fkhNunits]? = scr_in[fkhNunits]? ∧
      ShrinkInv scr0 scr1 mv (scr_in[fkhAcap]?.getD 0#32) ∧
      (DefK6Inv scr0 → DefK6Inv scr1 ∧ DefK6OrigSubset scr0 scr1) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      rfl, rfl, rfl, rfl, rfl, rfl, hsok_in, hsem_in, hm_in⟩)) ?_
  rintro _ qs m1 ⟨scr1, hqs_le, hok1, hmv1, hac1, hnc1, honc1, hnv1, hal1, hnu1, hs1, hsem1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hqs_lt => ?_) (fun _ => ?_)
  · refine wp_call_of_spec _ _ (hRand (hp, nv, ()) m1 _ X ?_)
    refine ⟨h, scr1, R, by unfold fidK6Base; omega, hm1,
      fun idx scr2 m2 hl2 hpres2 _ hidx_lt hm2 => ?_⟩
    dsimp only
    have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
    have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
    have hsem2 : DefK6Inv scr0 → DefK6Inv scr2 ∧ DefK6OrigSubset scr0 scr2 := fun hinv0 =>
      let ⟨hi, hs⟩ := hsem1 hinv0; dk6_inv_origSubset_of_pickRandom hi hs hb2.1 hpres2
    have hnv2 : scr2[fkhNv]? = scr_in[fkhNv]? := by
      rw [hpres2 fkhNv (by unfold fkhNv; omega) (Or.inr (by decide)), hnv1]
    have hal2 : scr2[fkhAlen]? = scr_in[fkhAlen]? := by
      rw [hpres2 fkhAlen (by unfold fkhAlen; omega) (Or.inr (by decide)), hal1]
    have hnu2 : scr2[fkhNunits]? = scr_in[fkhNunits]? := by
      rw [hpres2 fkhNunits (by unfold fkhNunits; omega) (Or.inr (by decide)), hnu1]
    have hidx_nv : idx.toNat < nv.toNat := hidx_lt hnv_pos
    have hfit2 := fidK6BufOk_fit hb2.1
    have hlt2 := fidK6BufOk_len_lt hb2.1
    rw [hb2.2.1, hb2.2.2.1, Option.getD_some] at hfit2
    have hidx_mv : idx.toNat < 1 * mv.toNat := by
      rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le hidx_nv hnv_le
    have hi_qp2 := scr_reg_lt_ac 2 1 hidx_mv hfit2
    have hi_qn2 := scr_reg_lt_ac 3 1 hidx_mv hfit2
    refine scr_off_load_wp (scr_base_add_lt ho_qp hi_qp2 hlt2) hi_qp2 hm2 ?_
    generalize scr2[4224 + 2 * mv.toNat + idx.toNat]'hi_qp2 = pv
    refine scr_off_load_wp (scr_base_add_lt ho_qn hi_qn2 hlt2) hi_qn2 hm2 ?_
    generalize scr2[4224 + 3 * mv.toNat + idx.toNat]'hi_qn2 = nx
    refine wp_join0
      (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
        scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = scr_in[fkhAcap]? ∧
        scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
        scr3[fkhNv]? = scr_in[fkhNv]? ∧
        scr3[fkhAlen]? = scr_in[fkhAlen]? ∧ scr3[fkhNunits]? = scr_in[fkhNunits]? ∧
        ShrinkInv scr0 scr3 mv (scr_in[fkhAcap]?.getD 0#32) ∧
        (DefK6Inv scr0 → DefK6Inv scr3 ∧ DefK6OrigSubset scr0 scr3) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
      (fun _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hnv3, hal3, hnu3, hs3, hsem3, hm3⟩ => by
        rw [Blocks.get_here]
        have hfit3 := fidK6BufOk_fit hok3
        have hlt3 := fidK6BufOk_len_lt hok3
        rw [hmv3, hac3, Option.getD_some] at hfit3
        refine wp_join0
          (fun m4 => ∃ scr4 : List (BitVec 32), FidK6BufOk scr4 ∧
            scr4[fkhMaxV]? = some mv ∧ scr4[fkhAcap]? = scr_in[fkhAcap]? ∧
            scr4[fkhNc]? = scr_in[fkhNc]? ∧ scr4[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
            scr4[fkhNv]? = scr_in[fkhNv]? ∧
            scr4[fkhAlen]? = scr_in[fkhAlen]? ∧ scr4[fkhNunits]? = scr_in[fkhNunits]? ∧
            ShrinkInv scr0 scr4 mv (scr_in[fkhAcap]?.getD 0#32) ∧
            (DefK6Inv scr0 → DefK6Inv scr4 ∧ DefK6OrigSubset scr0 scr4) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
          (fun _ m4 ⟨scr4, hok4, hmv4, hac4, hnc4, honc4, hnv4, hal4, hnu4, hs4, hsem4, hm4⟩ => by
            rw [Blocks.get_here]
            exact shrink_qshuffle_append_wp hmv_lo hmv_hi hnv_le hidx_nv
              ho_qp ho_qn ho_qs hok4 hmv4 hac4 hnc4 honc4 hnv4 hal4 hnu4 hs4 hsem4 hm4
              (fun scr' m' hok' hmv' hac' hnc' honc' hnv' hal' hnu' hs' hsem' hm' =>
                ih (qs + 1#32) m' (by rw [scr_bv32_add1 (by omega)]; omega)
                  ⟨scr', by rw [scr_bv32_add1 (by omega)]; omega,
                    hok', hmv', hac', hnc', honc', hnv', hal', hnu', hs', hsem', hm'⟩))
          (fun _ hJ2 => ?_)
        refine scr_jnz_ult (fun hnx_lt => ?_) (fun _ => ?_)
        · have hnx_mv : nx.toNat < 1 * mv.toNat := by
            rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le hnx_lt hnv_le
          have hi_nx := scr_reg_lt_ac 2 1 hnx_mv hfit3
          refine scr_off_store_wp (scr_base_add_lt ho_qp hi_nx hlt3) hi_nx hm3 fun m4 hm4 => ?_
          have hb4 := shrink_bufOk_set_outside (idx := 4224 + 2 * mv.toNat + nx.toNat) (v := pv)
            hok3 hmv3 rfl (Or.inr (Or.inl (scr_in_lo29 2 1 hnx_mv)))
          have hs4 := shrinkInv_k_ge (idx := 4224 + 2 * mv.toNat + nx.toNat) (v := pv)
            hs3 hi_nx scr_ge4224
          exact head_wp_jump rfl rfl (hJ2 m4 ⟨_, hb4.1, hb4.2.1, by rw [hb4.2.2.1, hac3],
            by rw [hb4.2.2.2.1, hnc3], by rw [hb4.2.2.2.2, honc3],
            by rw [List.getElem?_set_ne (by unfold fkhNv; omega), hnv3],
            by rw [List.getElem?_set_ne (by unfold fkhAlen; omega), hal3],
            by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), hnu3], hs4,
            fun hinv0 => let ⟨hi, hs⟩ := hsem3 hinv0
              dk6_inv_origSubset_of_set_irrel hi hs hb4.1
                (Or.inr (Or.inr (Or.inl (by rw [hmv3, Option.getD_some]; omega)))), hm4⟩)
        · have h3_4201 : 4201 < scr3.length := scr_hdr_lt hfit3
          refine scr_imm_store_wp (n := 4201) rfl h3_4201 hm3 fun m4 hm4 => ?_
          have hb4 := shrink_bufOk_set_outside (idx := 4201) (v := pv) hok3 hmv3 rfl
            (Or.inl ⟨by decide, by decide⟩)
          have hs4 := shrinkInv_set_hdr (idx := 4201) (v := pv) hs3 h3_4201
          exact head_wp_jump rfl rfl (hJ2 m4 ⟨_, hb4.1, hb4.2.1, by rw [hb4.2.2.1, hac3],
            by rw [hb4.2.2.2.1, hnc3], by rw [hb4.2.2.2.2, honc3],
            by rw [List.getElem?_set_ne (by decide), hnv3],
            by rw [List.getElem?_set_ne (by decide), hal3],
            by rw [List.getElem?_set_ne (by decide), hnu3], hs4,
            fun hinv0 => let ⟨hi, hs⟩ := hsem3 hinv0
              dk6_inv_origSubset_of_set_irrel hi hs hb4.1 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
            hm4⟩))
      (fun _ hJ1 => ?_)
    refine scr_jnz_ult (fun hpv_lt => ?_) (fun _ => ?_)
    · have hpv_mv : pv.toNat < 1 * mv.toNat := by
        rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le hpv_lt hnv_le
      have hi_pv := scr_reg_lt_ac 3 1 hpv_mv hfit2
      refine scr_off_store_wp (scr_base_add_lt ho_qn hi_pv hlt2) hi_pv hm2 fun m3 hm3 => ?_
      have hb3 := shrink_bufOk_set_outside (idx := 4224 + 3 * mv.toNat + pv.toNat) (v := nx)
        hb2.1 hb2.2.1 rfl (Or.inr (Or.inl (scr_in_lo29 3 1 hpv_mv)))
      have hs3 := shrinkInv_k_ge (idx := 4224 + 3 * mv.toNat + pv.toNat) (v := nx)
        hs2 hi_pv scr_ge4224
      exact head_wp_jump rfl rfl (hJ1 m3 ⟨_, hb3.1, hb3.2.1,
        by rw [hb3.2.2.1, hb2.2.2.1, hac1], by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1],
        by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1],
        by rw [List.getElem?_set_ne (by unfold fkhNv; omega), hnv2],
        by rw [List.getElem?_set_ne (by unfold fkhAlen; omega), hal2],
        by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), hnu2], hs3,
        fun hinv0 => let ⟨hi, hs⟩ := hsem2 hinv0
          dk6_inv_origSubset_of_set_irrel hi hs hb3.1
            (Or.inr (Or.inr (Or.inl (by rw [hb2.2.1, Option.getD_some]; omega)))), hm3⟩)
    · have h2_4200 : 4200 < scr2.length := scr_hdr_lt hfit2
      refine scr_imm_store_wp (n := 4200) rfl h2_4200 hm2 fun m3 hm3 => ?_
      have hb3 := shrink_bufOk_set_outside (idx := 4200) (v := nx) hb2.1 hb2.2.1 rfl
        (Or.inl ⟨by decide, by decide⟩)
      have hs3 := shrinkInv_set_hdr (idx := 4200) (v := nx) hs2 h2_4200
      exact head_wp_jump rfl rfl (hJ1 m3 ⟨_, hb3.1, hb3.2.1,
        by rw [hb3.2.2.1, hb2.2.2.1, hac1], by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1],
        by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1],
        by rw [List.getElem?_set_ne (by decide), hnv2],
        by rw [List.getElem?_set_ne (by decide), hal2],
        by rw [List.getElem?_set_ne (by decide), hnu2], hs3,
        fun hinv0 => let ⟨hi, hs⟩ := hsem2 hinv0
          dk6_inv_origSubset_of_set_irrel hi hs hb3.1 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
        hm3⟩)
  · have h1_4201 : 4201 < scr1.length := scr_hdr_lt hfit1
    have h1_4202 : 4202 < scr1.length := scr_hdr_lt hfit1
    refine scr_imm_ptr_wp (n := 4202) rfl ?_; dsimp only
    refine scr_imm_load_wp (n := 4201) rfl h1_4201 hm1 ?_
    generalize scr1[4201]'h1_4201 = last
    refine scr_store_at_wp h1_4202 hm1 fun m2 hm2 => ?_
    have hb2 := shrink_bufOk_set_outside (idx := 4202) (v := last) hok1 hmv1 rfl
      (Or.inl ⟨by decide, by decide⟩)
    have hs2 := shrinkInv_set_hdr (idx := 4202) (v := last) hs1 h1_4202
    exact hCont _ m2 hb2.1 hb2.2.1 (by rw [hb2.2.2.1, hac1])
      (by rw [hb2.2.2.2.1, hnc1]) (by rw [hb2.2.2.2.2, honc1])
      (by rw [List.getElem?_set_ne (by decide), hnv1])
      (by rw [List.getElem?_set_ne (by decide), hal1])
      (by rw [List.getElem?_set_ne (by decide), hnu1]) hs2
      (fun hinv0 => let ⟨hi, hs⟩ := hsem1 hinv0
        dk6_inv_origSubset_of_set_irrel hi hs hb2.1 (Or.inr (Or.inl ⟨by decide, by decide⟩))) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Definition
