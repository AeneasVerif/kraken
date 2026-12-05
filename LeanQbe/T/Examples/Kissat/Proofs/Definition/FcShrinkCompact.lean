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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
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

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

private theorem scr_getElem_eq {scr : List (BitVec 32)} {i j : Nat}
    (hij : i = j) (hj : j < scr.length) :
    scr[i]'(hij ▸ hj) = scr[j]?.getD 0#32 := by
  subst hij
  rw [List.getElem?_eq_getElem hj, Option.getD_some]

private theorem mem_set_congr {h : FullHdr} {hp buf : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {scr₁ scr₂ : List (BitVec 32)} {i₁ i₂ : Nat} {v₁ v₂ : BitVec 32}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) buf (scr₁.set i₁ v₁) ⋆ R)) m)
    (hs : scr₁ = scr₂) (hi : i₁ = i₂) (hv : v₁ = v₂) :
    (Eq (h.At hp) ⋆ array (t := i32) buf (scr₂.set i₂ v₂) ⋆ R) m := by
  subst hs; subst hi; subst hv; simpa only [sep_assoc] using hm

/-! ## 1. C0 Expression Abbreviations -/

public abbrev shrinkScrOffPtr (scrPtr : BitVec 64) (off : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (off, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p2.fst, ())) fun p3 =>
  k (Arg.var p3.fst)

public abbrev shrinkScrImmPtr (scrPtr : BitVec 64) (imm : BitVec 32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  shrinkScrOffPtr scrPtr (Arg.imm imm) k

public abbrev shrinkShiftLoopExpr (scrPtr : BitVec 64)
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

public abbrev shrinkScrAddPtr (scrPtr : BitVec 64) (a b : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.add i32) (a, b, ())) fun sum =>
  shrinkScrOffPtr scrPtr (Arg.var sum.fst) k

public abbrev shrinkCompactClsExpr (hp scrPtr : BitVec 64)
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

public abbrev shrinkCompactExpr (hp scrPtr : BitVec 64)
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

public abbrev shrinkQShuffleAppendExpr (scrPtr : BitVec 64)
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

public abbrev shrinkQShuffleExpr (hp scrPtr : BitVec 64)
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

private theorem shrink_shift_loop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap o_arena sz src_off dst_off : BitVec 32}
    {new_nc : Nat} {J_after : Cont []}
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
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
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → J_after () m') :
    wp Γ Q X (shrinkShiftLoopExpr h.scratch_buf o_arena sz src_off dst_off J_after) m_in := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_state (fun j : BitVec 32 => (j, ())) (fun j => sz.toNat - j.toNat)
          (fun j m1 => ∃ scr1 : List (BitVec 32), j.toNat ≤ sz.toNat ∧
            scr1.length = scr_in.length ∧ ShrinkInv scr0 scr1 mv acap ∧
            CompactClOk scr_pre scr1 mv acap new_nc dst_off.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
        · intro L hL
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨scr_in, Nat.zero_le _, rfl, hsok, hcl, hm⟩
        · rintro L j m1 ⟨scr1, hj_le, hl1, hs1, hcl1, hm1⟩ ih
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
                change sz.toNat - (j + 1#32).toNat < sz.toNat - j.toNat
                rw [hj1]; omega
            · ftactic =>
                have hj_lt : j.toNat < sz.toNat := by assumption
                have h_dst_sum : dst_off.toNat + j.toNat < 2 ^ 30 := by omega
                have h_src_sum : src_off.toNat + j.toNat < 2 ^ 30 := by omega
                have ho_dst : (o_arena + dst_off + j).toNat =
                    4224 + 47 * mv.toNat + dst_off.toNat + j.toNat := by
                  rw [BitVec.toNat_add, BitVec.toNat_add, ho_ar,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have ho_src : (o_arena + src_off + j).toNat =
                    4224 + 47 * mv.toNat + src_off.toNat + j.toNat := by
                  rw [BitVec.toNat_add, BitVec.toNat_add, ho_ar,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hl_src : 4224 + 47 * mv.toNat + src_off.toNat + j.toNat < scr1.length := by
                  omega
                have hl_dst : 4224 + 47 * mv.toNat + dst_off.toNat + j.toNat < scr1.length := by
                  omega
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
                have hv_src : scr1[(o_arena + src_off + j).toNat] =
                    scr1[4224 + 47 * mv.toNat + src_off.toNat + j.toNat]?.getD 0#32 :=
                  scr_getElem_eq ho_src hl_src
                subst_vars
                refine ⟨_, by change (j + 1#32).toNat ≤ sz.toNat; rw [hj1]; omega,
                  by rw [List.length_set, hl1],
                  shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + j.toNat)
                    (v := scr1[4224 + 47 * mv.toNat + src_off.toNat + j.toNat]?.getD 0#32)
                    hs1 (by omega) (by omega),
                  compactClOk_set_arena (idx := 4224 + 47 * mv.toNat + dst_off.toNat + j.toNat)
                    (v := scr1[4224 + 47 * mv.toNat + src_off.toNat + j.toNat]?.getD 0#32)
                    hcl1 (by omega),
                  by apply mem_set_congr
                     · assumption
                     · rfl
                     · exact ho_dst
                     · exact hv_src⟩
            · ftactic => exact hAfter scr1 m1 hl1 hs1 hcl1 hm1
    · ftactic => exact hAfter scr_in m_in rfl hsok hcl hm

private theorem shrink_compact_cls_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64}
    {mv acap o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {new_nc dst_off nunits sz aux : BitVec 32} {J_step : Cont [i32, i32, i32]}
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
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
    (hnu_le : nunits.toNat ≤ new_nc.toNat)
    (hsz_lt : sz.toNat < 65536) (hdst_fit : dst_off.toNat + sz.toNat ≤ acap.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hStep : ∀ (nunits' : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      nunits'.toNat ≤ new_nc.toNat + 1 → scr'.length = scr_in.length →
      ShrinkInv scr0 scr' mv acap →
      CompactClOk scr_pre scr' mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      J_step ((new_nc + 1#32), (dst_off + sz), nunits', ()) m') :
    wp Γ Q X (shrinkCompactClsExpr hp h.scratch_buf o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      new_nc dst_off nunits sz aux J_step) m_in := by
  have ha_of : (o_cl_off + new_nc).toNat = 4224 + 29 * mv.toNat + new_nc.toNat := by
    rw [BitVec.toNat_add, ho_off, Nat.mod_eq_of_lt (by omega)]
  have ha_mt : (o_cl_meta + new_nc).toNat = 4224 + 33 * mv.toNat + new_nc.toNat := by
    rw [BitVec.toNat_add, ho_meta, Nat.mod_eq_of_lt (by omega)]
  have ha_ax : (o_cl_aux + new_nc).toNat = 4224 + 37 * mv.toNat + new_nc.toNat := by
    rw [BitVec.toNat_add, ho_aux, Nat.mod_eq_of_lt (by omega)]
  have hi_of : (BitVec.setWidth 64 (o_cl_off + new_nc) * 4#64).toNat / 4 =
      4224 + 29 * mv.toNat + new_nc.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_of]; omega), ha_of]
  have hi_mt : (BitVec.setWidth 64 (o_cl_meta + new_nc) * 4#64).toNat / 4 =
      4224 + 33 * mv.toNat + new_nc.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_mt]; omega), ha_mt]
  have hi_ax : (BitVec.setWidth 64 (o_cl_aux + new_nc) * 4#64).toNat / 4 =
      4224 + 37 * mv.toNat + new_nc.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_ax]; omega), ha_ax]
  sym =>
    fsteps_nogrp
    ftactic =>
      subst_vars
      simp only [ha_of, ha_mt, ha_ax] at *
      have hcl3 := compactClOk_step (aux := aux) hcl hmv_lo (by omega) hnc_lt rfl hsz_lt hdst_fit
      have hsok3 : ShrinkInv scr0 (((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
          (4224 + 33 * mv.toNat + new_nc.toNat) sz).set
          (4224 + 37 * mv.toNat + new_nc.toNat) aux) mv acap :=
        shrinkInv_k_ge (shrinkInv_k_ge (shrinkInv_k_ge hsok (by omega) (by omega))
          (by rw [List.length_set]; omega) (by omega))
          (by rw [List.length_set, List.length_set]; omega) (by omega)
      have hlen3 : (((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
          (4224 + 33 * mv.toNat + new_nc.toNat) sz).set
          (4224 + 37 * mv.toNat + new_nc.toNat) aux).length = scr_in.length := by
        simp only [List.length_set]
      refine wp_join_group (ts := [i32])
        (fun pnu m1 => ∃ scr1 : List (BitVec 32), pnu.fst.toNat ≤ new_nc.toNat + 1 ∧
          scr1.length = scr_in.length ∧ ShrinkInv scr0 scr1 mv acap ∧
          CompactClOk scr_pre scr1 mv acap (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
        (fun _ pnu m1 ⟨scr1, hnu1, hl1, hs1, hcl1, hm1⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              have hdo_eq : (dst_off + sz).toNat = dst_off.toNat + sz.toNat := by grind
              exact hStep pnu.fst scr1 m1 hnu1 hl1 hs1 hcl1 hm1)
        (fun Js2 hJs2 => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join0
                  (fun m1 => ∃ scr1 : List (BitVec 32), scr1.length = scr_in.length ∧
                    ShrinkInv scr0 scr1 mv acap ∧
                    CompactClOk scr_pre scr1 mv acap
                      (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
                  (fun _ m1 ⟨scr1, hl1, hs1, hcl1, hm1⟩ => by
                    rw [Blocks.get_here]
                    exact hJs2 (nunits, ()) m1 ⟨scr1, by dsimp only; omega, hl1, hs1, hcl1, hm1⟩)
                  (fun J3 hJ3 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          subst_vars
                          refine ⟨_, by rw [List.length_set, hlen3],
                            shrinkInv_set (idx := 4199) (v := new_nc) hsok3 (by rw [hlen3]; omega)
                              (Or.inr ⟨by unfold fkhGenLo; omega,
                                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩),
                            compactClOk_set_4199 (v := new_nc) hcl3,
                            by simp only [sep_assoc] at *; assumption⟩
                      · ftactic => exact ⟨_, hlen3, hsok3, hcl3,
                          by simp only [sep_assoc] at *; assumption⟩)
            · ftactic =>
                refine wp_join_group (ts := [i32])
                  (fun pnu m1 => ∃ scr1 : List (BitVec 32), pnu.fst.toNat ≤ new_nc.toNat + 1 ∧
                    scr1.length = scr_in.length ∧ ShrinkInv scr0 scr1 mv acap ∧
                    CompactClOk scr_pre scr1 mv acap
                      (new_nc.toNat + 1) (dst_off.toNat + sz.toNat) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
                  (fun _ pnu m1 ⟨scr1, hnu1, hl1, hs1, hcl1, hm1⟩ => by
                    rw [Blocks.get_here]; exact hJs2 pnu m1 ⟨scr1, hnu1, hl1, hs1, hcl1, hm1⟩)
                  (fun J3 hJ3 => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have ha_u : (o_cl_units + nunits).toNat =
                              4224 + 41 * mv.toNat + nunits.toNat := by
                            rw [BitVec.toNat_add, ho_units, Nat.mod_eq_of_lt (by omega)]
                          have hi_u : (BitVec.setWidth 64 (o_cl_units + nunits) * 4#64).toNat / 4 =
                              4224 + 41 * mv.toNat + nunits.toNat := by
                            rw [shrink_idx_div4 _ (by rw [ha_u]; omega), ha_u]
                          have hl_u : 4224 + 41 * mv.toNat + nunits.toNat <
                              (((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
                                (4224 + 33 * mv.toNat + new_nc.toNat) sz).set
                                (4224 + 37 * mv.toNat + new_nc.toNat) aux).length := by
                            rw [hlen3]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              subst_vars
                              have hnu1 : (nunits + 1#32).toNat = nunits.toNat + 1 := by grind
                              exact
                                ⟨_, (by
                                    change (nunits + 1#32).toNat ≤ new_nc.toNat + 1
                                    rw [hnu1]; omega),
                                  by rw [List.length_set, hlen3],
                                  shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + nunits.toNat)
                                    (v := new_nc) hsok3 (by rw [hlen3]; omega) (by omega),
                                  compactClOk_set_units (idx := 4224 + 41 * mv.toNat + nunits.toNat)
                                    (v := new_nc) hcl3 (by omega),
                                  by apply mem_set_congr
                                     · assumption
                                     · rfl
                                     · exact ha_u
                                     · rfl⟩
                      · ftactic =>
                          have hsz_nz : sz ≠ 0#32 := by assumption
                          have hsz_n1 : sz ≠ 1#32 := by assumption
                          have hsz_ge2 : 2 ≤ sz.toNat := by grind
                          have ha_l0 : (o_arena + dst_off).toNat =
                              4224 + 47 * mv.toNat + dst_off.toNat := by
                            rw [BitVec.toNat_add, ho_ar, Nat.mod_eq_of_lt (by omega)]
                          have ha_l1 : (o_arena + dst_off + 1#32).toNat =
                              4224 + 47 * mv.toNat + dst_off.toNat + 1 := by
                            rw [BitVec.toNat_add, ha_l0,
                              show (1#32 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hi_l0 : (BitVec.setWidth 64 (o_arena + dst_off) * 4#64).toNat / 4 =
                              4224 + 47 * mv.toNat + dst_off.toNat := by
                            rw [shrink_idx_div4 _ (by rw [ha_l0]; omega), ha_l0]
                          have hi_l1 :
                              (BitVec.setWidth 64 (o_arena + dst_off + 1#32) * 4#64).toNat / 4 =
                              4224 + 47 * mv.toNat + dst_off.toNat + 1 := by
                            rw [shrink_idx_div4 _ (by rw [ha_l1]; omega), ha_l1]
                          let scr3 :=
                            ((scr_in.set (4224 + 29 * mv.toNat + new_nc.toNat) dst_off).set
                              (4224 + 33 * mv.toNat + new_nc.toNat) sz).set
                              (4224 + 37 * mv.toNat + new_nc.toNat) aux
                          have hl_l0 : 4224 + 47 * mv.toNat + dst_off.toNat < scr3.length := by
                            dsimp only [scr3]; rw [hlen3]; omega
                          have hl_l1 : 4224 + 47 * mv.toNat + dst_off.toNat + 1 < scr3.length := by
                            dsimp only [scr3]; rw [hlen3]; omega
                          have hok3 : FidK6BufOk scr3 :=
                            shrink_bufOk_of_compact hok_pre hmv_pre hac_pre hcl3
                              (by dsimp only [scr3]; rw [hlen3, hlen])
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_call_of_spec _ _
                                (hWatch (hp, new_nc, _, _, sz, ()) _ _ X ?_)
                              refine ⟨h, scr3, R, hok3, by framecalc,
                                fun scr' m' hl' hpres hm' => ?_⟩
                              have hm'1 : (Eq (h.At hp) ⋆
                                  array (t := i32) h.scratch_buf scr' ⋆ R) m' := by framecalc
                              have hfit_m : 4224 + 47 * mv.toNat ≤ scr3.length := by
                                dsimp only [scr3]; rw [hlen3]; omega
                              have hpres' : ∀ idx < scr3.length, (idx < 4224 + 11 * mv.toNat ∨
                                  (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
                                  4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr3[idx]? := by
                                intro idx hix hdisj
                                rw [hcl3.2.2.1, Option.getD_some] at hpres
                                exact hpres idx hix (by rcases hdisj with _ | ⟨_, _⟩ | _ <;> omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨scr', by omega, hl'.trans hlen3,
                                    shrinkInv_of_watch hsok3 hl' hpres'
                                      (by rw [← hsok3.1, hlen3]; omega),
                                    compactClOk_of_watch hcl3 hl' hfit_m hpres', hm'1⟩))

public theorem shrink_compact_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_pre : List (BitVec 32)} {R : Mem 64 → Prop} {m_pre : Mem 64}
    {hp : BitVec 64}
    {mv onc acap o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {cont : BitVec 32 → BitVec 32 → Expr Val Cont [Ty.bool]}
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (honc : onc.toNat ≤ 4 * mv.toNat)
    (honc_le : onc.toNat ≤ (scr_pre[fkhNc]?.getD 0#32).toNat)
    (ho_off : o_cl_off.toNat = 4224 + 29 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (ho_units : o_cl_units.toNat = 4224 + 41 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_pre : FidK6BufOk scr_pre)
    (hmv_pre : scr_pre[fkhMaxV]? = some mv) (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hsok_pre : ShrinkInv scr0 scr_pre mv acap)
    (hm_pre : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_pre ⋆ R) m_pre)
    (hFalse : ∀ scr' m', ShrinkInv scr0 scr' mv acap →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (false, ()) m')
    (hCont : ∀ dst_off nunits scr' m', dst_off.toNat ≤ acap.toNat → nunits.toNat ≤ 4 * mv.toNat →
      (∃ onc' : BitVec 32, onc'.toNat ≤ 4 * mv.toNat ∧
        scr'[fkhNc]? = some onc' ∧ scr'[fkhOrigNc]? = some onc') →
      FidK6BufOk scr' → ShrinkInv scr0 scr' mv acap →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X (cont dst_off nunits) m') :
    wp Γ Q X (shrinkCompactExpr hp h.scratch_buf onc acap
      o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena cont) m_pre := by
  have hfit_pre := fidK6BufOk_fit hok_pre
  have hlt_pre := fidK6BufOk_len_lt hok_pre
  rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hfit_pre
  refine wp_while_state (ts := [i32, i32, i32, i32])
    (fun st : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
    (fun st => onc.toNat - st.2.2.2.toNat)
    (fun st m1 => ∃ scr1 : List (BitVec 32),
      st.1.toNat ≤ st.2.2.2.toNat ∧ st.2.2.2.toNat ≤ onc.toNat ∧
      st.2.2.1.toNat ≤ st.1.toNat ∧ scr1.length = scr_pre.length ∧
      ShrinkInv scr0 scr1 mv acap ∧
      CompactClOk scr_pre scr1 mv acap st.1.toNat st.2.1.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
  · intro L hL
    sym =>
      fsteps_nogrp
      ftactic => exact hL (0#32, 0#32, 0#32, 0#32) m_pre ⟨scr_pre, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, rfl,
        hsok_pre, compactClOk_init hok_pre hmv_pre hac_pre, hm_pre⟩
  · rintro L ⟨new_nc, dst_off, nunits, cid⟩ m1
      ⟨scr1, hnc_cid, hcid_le, hnu_le, hl1, hs1, hcl1, hm1⟩ ih
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcid_lt : cid.toNat < onc.toNat := by assumption
          have ha_m : (o_cl_meta + cid).toNat = 4224 + 33 * mv.toNat + cid.toNat := by
            rw [BitVec.toNat_add, ho_meta, Nat.mod_eq_of_lt (by omega)]
          have hi_m : (BitVec.setWidth 64 (o_cl_meta + cid) * 4#64).toNat / 4 =
              4224 + 33 * mv.toNat + cid.toNat := by
            rw [shrink_idx_div4 _ (by rw [ha_m]; omega), ha_m]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i32, i32, i32])
                (fun ps m2 => ∃ scr2 : List (BitVec 32),
                  ps.fst.toNat ≤ cid.toNat + 1 ∧ ps.snd.snd.fst.toNat ≤ ps.fst.toNat ∧
                  scr2.length = scr_pre.length ∧ ShrinkInv scr0 scr2 mv acap ∧
                  CompactClOk scr_pre scr2 mv acap ps.fst.toNat ps.snd.fst.toNat ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
                (fun _ ps m2 ⟨scr2, hp1, hpnu, hl2, hs2, hcl2, hm2⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hc1 : (cid + 1#32).toNat = cid.toNat + 1 := by grind
                      dsimp only at ih hnc_cid hcid_le hnu_le hcl1
                      exact ih (ps.fst, ps.snd.fst, ps.snd.snd.fst, cid + 1#32) m2
                        (by change onc.toNat - (cid + 1#32).toNat < onc.toNat - cid.toNat
                            rw [hc1]; omega)
                        ⟨scr2, by change _ ≤ (cid + 1#32).toNat; rw [hc1]; omega,
                          by change (cid + 1#32).toNat ≤ _; rw [hc1]; omega,
                          hpnu, hl2, hs2, hcl2, hm2⟩)
                (fun Jstep hJstep => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hFalse scr1 m1 hs1 hm1
                    · ftactic => exact hFalse scr1 m1 hs1 hm1
                    · ftactic =>
                        dsimp only at ih hnc_cid hcid_le hnu_le hcl1
                        have ha_o : (o_cl_off + cid).toNat = 4224 + 29 * mv.toNat + cid.toNat := by
                          rw [BitVec.toNat_add, ho_off, Nat.mod_eq_of_lt (by omega)]
                        have hl_o0 : 4224 + 29 * mv.toNat + cid.toNat < scr1.length := by omega
                        have hl_m0 : 4224 + 33 * mv.toNat + cid.toNat < scr1.length := by omega
                        have hl_o_bv : (o_cl_off + cid).toNat < scr1.length := by
                          rw [ha_o]; exact hl_o0
                        have hl_m_bv : (o_cl_meta + cid).toNat < scr1.length := by
                          rw [ha_m]; exact hl_m0
                        let cm := scr1[4224 + 33 * mv.toNat + cid.toNat]?.getD 0#32
                        have hcm_eq : scr1[(o_cl_meta.toNat + cid.toNat) % 2 ^ 32] = cm :=
                          scr_getElem_eq
                            (by rw [← BitVec.toNat_add]; exact ha_m) hl_m0
                        have hcm_bv : scr1[(o_cl_meta + cid).toNat] = cm :=
                          scr_getElem_eq ha_m hl_m0
                        have hco : scr1[(o_cl_off + cid).toNat] =
                            scr1[4224 + 29 * mv.toNat + cid.toNat]?.getD 0#32 :=
                          scr_getElem_eq ha_o hl_o0
                        have hsrc_le : scr1[(o_cl_off + cid).toNat].toNat +
                            (scr1[(o_cl_meta + cid).toNat] &&& 65535#32).toNat ≤ acap.toNat := by
                          have h1 := (hcl1.2.2.2.2.2.2.2 cid.toNat hnc_cid (by omega)).1
                          have h2 := (hcl1.2.2.2.2.2.2.2 cid.toNat hnc_cid (by omega)).2.1
                          have hp0 := hok_pre.2.2.2.2.2.2 cid.toNat (by omega)
                          rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hp0
                          rw [hco, hcm_bv]
                          dsimp only [cm]
                          rw [h1, h2]
                          exact hp0.1
                        have hdst_le : dst_off.toNat +
                            (scr1[(o_cl_meta + cid).toNat] &&& 65535#32).toNat ≤ acap.toNat := by
                          have hnot : ¬ acap.toNat <
                              (dst_off.toNat + (scr1[(o_cl_meta.toNat + cid.toNat) % 2 ^ 32] &&&
                                65535#32).toNat) % 2 ^ 32 := by assumption
                          rw [hcm_eq] at hnot
                          have hsz_and : (cm &&& 65535#32).toNat < 65536 := by
                            rw [shrink_and_16_toNat]; exact Nat.mod_lt _ (by decide)
                          have hd_ac := hcl1.2.1
                          rw [hcm_bv]
                          omega
                        have hsz_and :
                            (scr1[(o_cl_meta + cid).toNat] &&& 65535#32).toNat < 65536 := by
                          rw [shrink_and_16_toNat]; exact Nat.mod_lt _ (by decide)
                        refine wp_join0
                          (fun m2 => ∃ scr2 : List (BitVec 32), scr2.length = scr_pre.length ∧
                            ShrinkInv scr0 scr2 mv acap ∧
                            CompactClOk scr_pre scr2 mv acap new_nc.toNat dst_off.toNat ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2) ?_ ?_
                        · intro _ m2 ⟨scr2, hl2, hs2, hcl2, hm2⟩
                          rw [Blocks.get_here]
                          exact shrink_compact_cls_wp (new_nc := new_nc) (dst_off := dst_off)
                            (nunits := nunits) hWatch hmv_lo hmv_hi ho_off ho_meta ho_aux
                            ho_units ho_ar hok_pre hmv_pre hac_pre hs2 hcl2 hl2 (by omega)
                            (by omega) (by omega) hnu_le hsz_and hdst_le hm2
                            (fun nunits' scr3 m3 hnu3 hl3 hs3 hcl3 hm3 =>
                              hJstep ((new_nc + 1#32),
                                (dst_off + (scr1[(o_cl_meta + cid).toNat] &&& 65535#32)),
                                nunits', ()) m3 ⟨scr3, by
                                  have hnc1 : (new_nc + 1#32).toNat = new_nc.toNat + 1 := by grind
                                  rw [hnc1]; omega, by
                                  have hnc1 : (new_nc + 1#32).toNat = new_nc.toNat + 1 := by grind
                                  rw [hnc1]; exact hnu3, hl3.trans hl2, hs3, by
                                  have hnc1 : (new_nc + 1#32).toNat = new_nc.toNat + 1 := by grind
                                  have hdo1 : (dst_off +
                                      (scr1[(o_cl_meta + cid).toNat] &&& 65535#32)).toNat =
                                      dst_off.toNat +
                                      (scr1[(o_cl_meta + cid).toNat] &&& 65535#32).toNat := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                  rw [hnc1, hdo1]; exact hcl3, hm3⟩)
                        · intro Jsh hJsh
                          exact shrink_shift_loop_wp hmv_lo hmv_hi ho_ar hs1 hcl1 (by omega)
                            (by omega) hsrc_le hdst_le hm1 fun scr2 m2 hl2 hs2 hcl2 hm2 =>
                              hJsh m2 ⟨scr2, hl2.trans hl1, hs2, hcl2, hm2⟩
                    · ftactic =>
                        dsimp only at hnc_cid hcid_le hnu_le
                        exact ⟨scr1, by omega, hnu_le, hl1, hs1, hcl1, hm1⟩)
      · ftactic =>
          dsimp only at ih hnc_cid hcid_le hnu_le hcl1
          have hfin := shrink_bufOk_of_finish_compact (nu_v := nunits)
            hok_pre hmv_pre hac_pre hcl1 hl1
          have hlen_f : ((((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set
              4211 nunits).length = scr1.length := by simp only [List.length_set]
          have hs_f : ShrinkInv scr0
              ((((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set 4211 nunits)
              mv acap :=
            shrinkInv_set (shrinkInv_set (shrinkInv_set (shrinkInv_set hs1
              (by omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by rw [List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by rw [List.length_set, List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by simp only [List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
          subst_vars
          exact hFalse _ _ hs_f (by simp only [sep_assoc] at *; assumption)
      · ftactic =>
          dsimp only at ih hnc_cid hcid_le hnu_le hcl1
          have hfin := shrink_bufOk_of_finish_compact (nu_v := nunits)
            hok_pre hmv_pre hac_pre hcl1 hl1
          have hlen_f : ((((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set
              4211 nunits).length = scr1.length := by simp only [List.length_set]
          have hs_f : ShrinkInv scr0
              ((((scr1.set 4193 new_nc).set 4194 new_nc).set 4206 dst_off).set 4211 nunits)
              mv acap :=
            shrinkInv_set (shrinkInv_set (shrinkInv_set (shrinkInv_set hs1
              (by omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by rw [List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by rw [List.length_set, List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩))
              (by simp only [List.length_set]; omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
          have hdo_le := hcl1.2.1
          have hnc_4 := hcl1.1
          subst_vars
          exact hCont dst_off nunits _ _ hdo_le (by omega)
            ⟨new_nc, hnc_4, hfin.2.2.2.1, hfin.2.2.2.2⟩ hfin.1 hs_f
            (by simp only [sep_assoc] at *; assumption)

/-! ## 3. Queue-Shuffle Phase WP (`shrink_qshuffle_wp`) -/

private theorem shrink_qshuffle_append_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in scr4 : List (BitVec 32)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {hp : BitVec 64} {mv nv o_qprev o_qnext o_qst idx qs : BitVec 32} {Js : Cont [i32]}
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hidx_nv : idx.toNat < nv.toNat)
    (ho_qp : o_qprev.toNat = 4224 + 2 * mv.toNat)
    (ho_qn : o_qnext.toNat = 4224 + 3 * mv.toNat)
    (ho_qs : o_qst.toNat = 4224 + 4 * mv.toNat)
    (hok4 : FidK6BufOk scr4) (hmv4 : scr4[fkhMaxV]? = some mv)
    (hac4 : scr4[fkhAcap]? = scr_in[fkhAcap]?) (hnc4 : scr4[fkhNc]? = scr_in[fkhNc]?)
    (honc4 : scr4[fkhOrigNc]? = scr_in[fkhOrigNc]?)
    (hs4 : ShrinkInv scr0 scr4 mv (scr_in[fkhAcap]?.getD 0#32))
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
    (hStep : ∀ scr' m', FidK6BufOk scr' → scr'[fkhMaxV]? = some mv →
      scr'[fkhAcap]? = scr_in[fkhAcap]? → scr'[fkhNc]? = scr_in[fkhNc]? →
      scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      ShrinkInv scr0 scr' mv (scr_in[fkhAcap]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Js (qs + 1#32, ()) m') :
    wp Γ Q X (shrinkQShuffleAppendExpr h.scratch_buf nv o_qprev o_qnext o_qst idx qs Js) m4 := by
  have hfit4 := fidK6BufOk_fit hok4
  have hlt4 := fidK6BufOk_len_lt hok4
  rw [hmv4, hac4, Option.getD_some] at hfit4
  have ha_qp : (o_qprev + idx).toNat = 4224 + 2 * mv.toNat + idx.toNat := by
    rw [BitVec.toNat_add, ho_qp, Nat.mod_eq_of_lt (by omega)]
  have ha_qn : (o_qnext + idx).toNat = 4224 + 3 * mv.toNat + idx.toNat := by
    rw [BitVec.toNat_add, ho_qn, Nat.mod_eq_of_lt (by omega)]
  have hi_qp : (BitVec.setWidth 64 (o_qprev + idx) * 4#64).toNat / 4 =
      4224 + 2 * mv.toNat + idx.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_qp]; omega), ha_qp]
  have hi_qn : (BitVec.setWidth 64 (o_qnext + idx) * 4#64).toNat / 4 =
      4224 + 3 * mv.toNat + idx.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_qn]; omega), ha_qn]
  have hl_4201_4 : 4201 < scr4.length := by omega
  have hl_qp4 : 4224 + 2 * mv.toNat + idx.toNat < scr4.length := by omega
  have hl_qn4 : 4224 + 3 * mv.toNat + idx.toNat < scr4.length := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      subst_vars
      rw [ha_qp, ha_qn] at *
      have hb4p := shrink_bufOk_set_outside (idx := 4224 + 2 * mv.toNat + idx.toNat)
        (v := scr4[4201]?.getD 0#32) hok4 hmv4 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hs4p := shrinkInv_k_ge (idx := 4224 + 2 * mv.toNat + idx.toNat)
        (v := scr4[4201]?.getD 0#32) hs4 (by omega) (by omega)
      have hb4n := shrink_bufOk_set_outside (idx := 4224 + 3 * mv.toNat + idx.toNat)
        (v := 4294967295#32) hb4p.1 hb4p.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hs4n := shrinkInv_k_ge (idx := 4224 + 3 * mv.toNat + idx.toNat)
        (v := 4294967295#32) hs4p (by rw [List.length_set]; omega) (by omega)
      refine wp_join0
        (fun m5 => ∃ scr5 : List (BitVec 32), FidK6BufOk scr5 ∧
          scr5[fkhMaxV]? = some mv ∧ scr5[fkhAcap]? = scr_in[fkhAcap]? ∧
          scr5[fkhNc]? = scr_in[fkhNc]? ∧ scr5[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
          ShrinkInv scr0 scr5 mv (scr_in[fkhAcap]?.getD 0#32) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr5 ⋆ R) m5) ?_ ?_
      · intro _ m5 ⟨scr5, hok5, hmv5, hac5, hnc5, honc5, hs5, hm5⟩
        rw [Blocks.get_here]
        have hfit5 := fidK6BufOk_fit hok5
        have hlt5 := fidK6BufOk_len_lt hok5
        rw [hmv5, hac5, Option.getD_some] at hfit5
        have ha_qs : (o_qst + idx).toNat = 4224 + 4 * mv.toNat + idx.toNat := by
          rw [BitVec.toNat_add, ho_qs, Nat.mod_eq_of_lt (by omega)]
        have hi_qs : (BitVec.setWidth 64 (o_qst + idx) * 4#64).toNat / 4 =
            4224 + 4 * mv.toNat + idx.toNat := by
          rw [shrink_idx_div4 _ (by rw [ha_qs]; omega), ha_qs]
        have hl_4201_5 : 4201 < scr5.length := by omega
        have hl_4203_5 : 4203 < scr5.length := by omega
        have hl_qs5 : 4224 + 4 * mv.toNat + idx.toNat < scr5.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            subst_vars
            simp only [ha_qs, show (16804 / 4 : Nat) = 4201 from rfl,
              show (16812 / 4 : Nat) = 4203 from rfl, sep_assoc] at *
            let v5 := (scr5.set 4201 idx)[4203]'(by rw [List.length_set]; omega) + 1#32
            have hb5a := shrink_bufOk_set_outside (idx := 4201) (v := idx)
              hok5 hmv5 rfl (Or.inl ⟨by decide, by decide⟩)
            have hb5b := shrink_bufOk_set_outside (idx := 4203) (v := v5)
              hb5a.1 hb5a.2.1 rfl (Or.inl ⟨by decide, by decide⟩)
            have hb5c := shrink_bufOk_set_outside
              (idx := 4224 + 4 * mv.toNat + idx.toNat) (v := v5)
              hb5b.1 hb5b.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
            have hs5a := shrinkInv_set (idx := 4201) (v := idx) hs5 (by omega)
              (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
            have hs5b := shrinkInv_set (idx := 4203) (v := v5) hs5a
              (by rw [List.length_set]; omega)
              (Or.inr ⟨by unfold fkhGenLo; omega,
                by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
            have hs5c := shrinkInv_k_ge
              (idx := 4224 + 4 * mv.toNat + idx.toNat) (v := v5)
              hs5b (by rw [List.length_set, List.length_set]; omega) (by omega)
            exact hStep _ _ hb5c.1 hb5c.2.1
              (by rw [hb5c.2.2.1, hb5b.2.2.1, hb5a.2.2.1, hac5])
              (by rw [hb5c.2.2.2.1, hb5b.2.2.2.1, hb5a.2.2.2.1, hnc5])
              (by rw [hb5c.2.2.2.2, hb5b.2.2.2.2, hb5a.2.2.2.2, honc5])
              hs5c (by assumption)
      · intro J3 hJ3
        have h4200_4n : 4200 <
            ((scr4.set (4224 + 2 * mv.toNat + idx.toNat) (scr4[4201]?.getD 0#32)).set
              (4224 + 3 * mv.toNat + idx.toNat) 4294967295#32).length := by
          simp only [List.length_set]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              let ol := scr4[4201]?.getD 0#32
              have hol_lt : ol.toNat < nv.toNat := by
                have hc0 : scr4[4201].toNat < nv.toNat := by assumption
                have h1 := List.getElem?_eq_getElem hl_4201_4
                have heq : scr4[4201] = ol := by
                  calc scr4[4201] = (some scr4[4201]).getD 0#32 := rfl
                    _ = ol := by dsimp only [ol]; rw [h1]
                rwa [heq] at hc0
              have ha_ol : (o_qnext + ol).toNat = 4224 + 3 * mv.toNat + ol.toNat := by
                rw [BitVec.toNat_add, ho_qn, Nat.mod_eq_of_lt (by omega)]
              have hi_ol : (BitVec.setWidth 64 (o_qnext + ol) * 4#64).toNat / 4 =
                  4224 + 3 * mv.toNat + ol.toNat := by
                rw [shrink_idx_div4 _ (by rw [ha_ol]; omega), ha_ol]
              have hl_ol : 4224 + 3 * mv.toNat + ol.toNat <
                  ((scr4.set (4224 + 2 * mv.toNat + idx.toNat) (scr4[4201]?.getD 0#32)).set
                    (4224 + 3 * mv.toNat + idx.toNat) 4294967295#32).length := by
                simp only [List.length_set]; omega
              have h4201_eq : scr4[4201] = scr4[4201]?.getD 0#32 :=
                scr_getElem_eq rfl hl_4201_4
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  have hb5 := shrink_bufOk_set_outside (idx := 4224 + 3 * mv.toNat + ol.toNat)
                    (v := idx) hb4n.1 hb4n.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                  have hs5 := shrinkInv_k_ge (idx := 4224 + 3 * mv.toNat + ol.toNat)
                    (v := idx) hs4n (by simp only [List.length_set]; omega) (by omega)
                  exact ⟨_, hb5.1, hb5.2.1,
                    by rw [hb5.2.2.1, hb4n.2.2.1, hb4p.2.2.1, hac4],
                    by rw [hb5.2.2.2.1, hb4n.2.2.2.1, hb4p.2.2.2.1, hnc4],
                    by rw [hb5.2.2.2.2, hb4n.2.2.2.2, hb4p.2.2.2.2, honc4], hs5,
                    by apply mem_set_congr
                       · assumption
                       · simp only [h4201_eq]
                       · rw [h4201_eq, ha_ol]
                       · rfl⟩
          · ftactic =>
              have h4201_eq : scr4[4201] = scr4[4201]?.getD 0#32 :=
                scr_getElem_eq rfl hl_4201_4
              subst_vars
              have hb5 := shrink_bufOk_set_outside (idx := 4200) (v := idx)
                hb4n.1 hb4n.2.1 rfl (Or.inl ⟨by decide, by decide⟩)
              have hs5 := shrinkInv_set (idx := 4200) (v := idx) hs4n
                (by simp only [List.length_set]; omega)
                (Or.inr ⟨by unfold fkhGenLo; omega,
                  by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
              exact ⟨_, hb5.1, hb5.2.1,
                by rw [hb5.2.2.1, hb4n.2.2.1, hb4p.2.2.1, hac4],
                by rw [hb5.2.2.2.1, hb4n.2.2.2.1, hb4p.2.2.2.1, hnc4],
                by rw [hb5.2.2.2.2, hb4n.2.2.2.2, hb4p.2.2.2.2, honc4], hs5,
                by apply mem_set_congr
                   · assumption
                   · simp only [h4201_eq]
                   · decide
                   · rfl⟩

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
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv →
      scr'[fkhAcap]? = scr_in[fkhAcap]? →
      scr'[fkhNc]? = scr_in[fkhNc]? →
      scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      ShrinkInv scr0 scr' mv (scr_in[fkhAcap]?.getD 0#32) →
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
      scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr1 mv (scr_in[fkhAcap]?.getD 0#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
  · intro L hL
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr_in, Nat.zero_le _, hok_in, hmv_in, rfl, rfl, rfl,
        hsok_in, hm_in⟩
  · rintro L qs m1 ⟨scr1, hqs_le, hok1, hmv1, hac1, hnc1, honc1, hs1, hm1⟩ ih
    rw [Blocks.get_here]
    have hfit1 := fidK6BufOk_fit hok1
    have hlt1 := fidK6BufOk_len_lt hok1
    rw [hmv1, hac1, Option.getD_some] at hfit1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqs_lt : qs.toNat < nv.toNat := by assumption
          refine wp_call_of_spec _ _ (hRand (hp, nv, ()) m1 _ X ?_)
          refine ⟨h, scr1, R, by unfold fidK6Base; omega, by framecalc,
            fun idx scr2 m2 hl2 hpres2 _ hidx_lt hm2 => ?_⟩
          have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
          have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
          have hidx_nv : idx.toNat < nv.toNat := hidx_lt hnv_pos
          have ha_qp : (o_qprev + idx).toNat = 4224 + 2 * mv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, ho_qp, Nat.mod_eq_of_lt (by omega)]
          have ha_qn : (o_qnext + idx).toNat = 4224 + 3 * mv.toNat + idx.toNat := by
            rw [BitVec.toNat_add, ho_qn, Nat.mod_eq_of_lt (by omega)]
          have hi_qp : (BitVec.setWidth 64 (o_qprev + idx) * 4#64).toNat / 4 =
              4224 + 2 * mv.toNat + idx.toNat := by
            rw [shrink_idx_div4 _ (by rw [ha_qp]; omega), ha_qp]
          have hi_qn : (BitVec.setWidth 64 (o_qnext + idx) * 4#64).toNat / 4 =
              4224 + 3 * mv.toNat + idx.toNat := by
            rw [shrink_idx_div4 _ (by rw [ha_qn]; omega), ha_qn]
          have hfit2 := fidK6BufOk_fit hb2.1
          have hlt2 := fidK6BufOk_len_lt hb2.1
          rw [hb2.2.1, hb2.2.2.1, Option.getD_some] at hfit2
          have hl_qp2 : 4224 + 2 * mv.toNat + idx.toNat < scr2.length := by omega
          have hl_qn2 : 4224 + 3 * mv.toNat + idx.toNat < scr2.length := by omega
          have hlt_qp2 : (BitVec.setWidth 64 (o_qprev + idx) * 4#64).toNat / 4 < scr2.length := by
            rw [hi_qp]; exact hl_qp2
          have hlt_qn2 : (BitVec.setWidth 64 (o_qnext + idx) * 4#64).toNat / 4 < scr2.length := by
            rw [hi_qn]; exact hl_qn2
          sym =>
            fsteps_nogrp
            ftactic =>
              subst_vars
              rw [ha_qp, ha_qn] at *
              refine wp_join0
                (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
                  scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = scr_in[fkhAcap]? ∧
                  scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
                  ShrinkInv scr0 scr3 mv (scr_in[fkhAcap]?.getD 0#32) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3) ?_ ?_
              · intro _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hm3⟩
                rw [Blocks.get_here]
                have hfit3 := fidK6BufOk_fit hok3
                have hlt3 := fidK6BufOk_len_lt hok3
                rw [hmv3, hac3, Option.getD_some] at hfit3
                refine wp_join0
                  (fun m4 => ∃ scr4 : List (BitVec 32), FidK6BufOk scr4 ∧
                    scr4[fkhMaxV]? = some mv ∧ scr4[fkhAcap]? = scr_in[fkhAcap]? ∧
                    scr4[fkhNc]? = scr_in[fkhNc]? ∧ scr4[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
                    ShrinkInv scr0 scr4 mv (scr_in[fkhAcap]?.getD 0#32) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4) ?_ ?_
                · intro _ m4 ⟨scr4, hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩
                  rw [Blocks.get_here]
                  exact shrink_qshuffle_append_wp hmv_lo hmv_hi hnv_le hidx_nv
                    ho_qp ho_qn ho_qs hok4 hmv4 hac4 hnc4 honc4 hs4 hm4
                    (fun scr' m' hok' hmv' hac' hnc' honc' hs' hm' =>
                      ih (qs + 1#32) m'
                        (by have hqs1 : (qs + 1#32).toNat = qs.toNat + 1 := by grind
                            rw [hqs1]; omega)
                        ⟨scr', by have hqs1 : (qs + 1#32).toNat = qs.toNat + 1 := by grind
                                  rw [hqs1]; omega,
                          hok', hmv', hac', hnc', honc', hs', hm'⟩)
                · intro J2 hJ2
                  have hl_4201_3 : 4201 < scr3.length := by
                    have := fidK6BufOk_fit hok3; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        let nx := scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32
                        have hnx_lt : nx.toNat < nv.toNat := by
                          have hc0 : scr2[(o_qnext.toNat + idx.toNat) % 2 ^ 32].toNat < nv.toNat :=
                            by assumption
                          have ha0 : (o_qnext.toNat + idx.toNat) % 2 ^ 32 =
                              4224 + 3 * mv.toNat + idx.toNat := by
                            rw [← BitVec.toNat_add]; exact ‹(o_qnext + idx).toNat = _›
                          simpa only [nx, ha0, List.getElem?_eq_getElem hl_qn2,
                            Option.getD_some] using hc0
                        have ha_nx : (o_qprev + nx).toNat =
                            4224 + 2 * mv.toNat + nx.toNat := by
                          rw [BitVec.toNat_add, ho_qp, Nat.mod_eq_of_lt (by omega)]
                        have hi_nx : (BitVec.setWidth 64 (o_qprev + nx) * 4#64).toNat / 4 =
                            4224 + 2 * mv.toNat + nx.toNat := by
                          rw [shrink_idx_div4 _ (by rw [ha_nx]; omega), ha_nx]
                        have hl_nx : 4224 + 2 * mv.toNat + nx.toNat < scr3.length := by
                          have := fidK6BufOk_fit hok3; rw [hmv3, hac3] at this; omega
                        have hqp0 : scr2[(o_qprev + idx).toNat] =
                            scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32 :=
                          scr_getElem_eq (‹(o_qprev + idx).toNat = _›) hl_qp2
                        have hqn0 : scr2[(o_qnext + idx).toNat] = nx :=
                          scr_getElem_eq (‹(o_qnext + idx).toNat = _›) hl_qn2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            subst_vars
                            have hb4 := shrink_bufOk_set_outside
                              (idx := 4224 + 2 * mv.toNat + nx.toNat)
                              (v := scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32)
                              hok3 hmv3 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                            have hs4 := shrinkInv_k_ge
                              (idx := 4224 + 2 * mv.toNat + nx.toNat)
                              (v := scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32)
                              hs3 (by omega) (by omega)
                            exact ⟨_, hb4.1, hb4.2.1,
                              by rw [hb4.2.2.1, hac3], by rw [hb4.2.2.2.1, hnc3],
                              by rw [hb4.2.2.2.2, honc3], hs4,
                              by apply mem_set_congr
                                 · assumption
                                 · rfl
                                 · rw [hqn0, ha_nx]
                                 · exact hqp0⟩
                    · ftactic =>
                        have hqp0 : scr2[(o_qprev + idx).toNat] =
                            scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32 :=
                          scr_getElem_eq (‹(o_qprev + idx).toNat = _›) hl_qp2
                        subst_vars
                        have hb4 := shrink_bufOk_set_outside (idx := 4201)
                          (v := scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32)
                          hok3 hmv3 rfl (Or.inl ⟨by decide, by decide⟩)
                        have hs4 := shrinkInv_set (idx := 4201)
                          (v := scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32)
                          hs3 (by omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                            by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
                        exact ⟨_, hb4.1, hb4.2.1,
                          by rw [hb4.2.2.1, hac3], by rw [hb4.2.2.2.1, hnc3],
                          by rw [hb4.2.2.2.2, honc3], hs4,
                          by apply mem_set_congr
                             · assumption
                             · rfl
                             · decide
                             · exact hqp0⟩
              · intro J1 hJ1
                have hl_4200_2 : 4200 < scr2.length := by omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let pv := scr2[4224 + 2 * mv.toNat + idx.toNat]?.getD 0#32
                      have hpv_lt : pv.toNat < nv.toNat := by
                        have hc0 : scr2[(o_qprev.toNat + idx.toNat) % 2 ^ 32].toNat < nv.toNat :=
                          by assumption
                        have ha0 : (o_qprev.toNat + idx.toNat) % 2 ^ 32 =
                            4224 + 2 * mv.toNat + idx.toNat := by
                          rw [← BitVec.toNat_add]; exact ‹(o_qprev + idx).toNat = _›
                        simpa only [pv, ha0, List.getElem?_eq_getElem hl_qp2,
                          Option.getD_some] using hc0
                      have ha_pv : (o_qnext + pv).toNat = 4224 + 3 * mv.toNat + pv.toNat := by
                        rw [BitVec.toNat_add, ho_qn, Nat.mod_eq_of_lt (by omega)]
                      have hi_pv : (BitVec.setWidth 64 (o_qnext + pv) * 4#64).toNat / 4 =
                          4224 + 3 * mv.toNat + pv.toNat := by
                        rw [shrink_idx_div4 _ (by rw [ha_pv]; omega), ha_pv]
                      have hl_pv : 4224 + 3 * mv.toNat + pv.toNat < scr2.length := by omega
                      have hqn0 : scr2[(o_qnext + idx).toNat] =
                          scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32 :=
                        scr_getElem_eq (‹(o_qnext + idx).toNat = _›) hl_qn2
                      have hqp0 : scr2[(o_qprev + idx).toNat] = pv :=
                        scr_getElem_eq (‹(o_qprev + idx).toNat = _›) hl_qp2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          subst_vars
                          have hb3 := shrink_bufOk_set_outside
                            (idx := 4224 + 3 * mv.toNat + pv.toNat)
                            (v := scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32)
                            hb2.1 hb2.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                          have hs3 := shrinkInv_k_ge
                            (idx := 4224 + 3 * mv.toNat + pv.toNat)
                            (v := scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32)
                            hs2 (by omega) (by omega)
                          exact ⟨_, hb3.1, hb3.2.1,
                            by rw [hb3.2.2.1, hb2.2.2.1, hac1],
                            by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1],
                            by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1], hs3,
                            by apply mem_set_congr
                               · assumption
                               · rfl
                               · rw [hqp0, ha_pv]
                               · exact hqn0⟩
                  · ftactic =>
                      have hqn0 : scr2[(o_qnext + idx).toNat] =
                          scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32 :=
                        scr_getElem_eq (‹(o_qnext + idx).toNat = _›) hl_qn2
                      subst_vars
                      have hb3 := shrink_bufOk_set_outside (idx := 4200)
                        (v := scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32)
                        hb2.1 hb2.2.1 rfl (Or.inl ⟨by decide, by decide⟩)
                      have hs3 := shrinkInv_set (idx := 4200)
                        (v := scr2[4224 + 3 * mv.toNat + idx.toNat]?.getD 0#32)
                        hs2 (by omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                          by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
                      exact ⟨_, hb3.1, hb3.2.1,
                        by rw [hb3.2.2.1, hb2.2.2.1, hac1],
                        by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1],
                        by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1], hs3,
                        by apply mem_set_congr
                           · assumption
                           · rfl
                           · decide
                           · exact hqn0⟩
      · ftactic =>
          have hl_4201 : 4201 < scr1.length := by omega
          have hl_4202 : 4202 < scr1.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have h4201 : scr1[4201] = scr1[4201]?.getD 0#32 :=
                scr_getElem_eq rfl hl_4201
              subst_vars
              have hb2 := shrink_bufOk_set_outside (idx := 4202)
                (v := scr1[4201]?.getD 0#32) hok1 hmv1 rfl (Or.inl ⟨by decide, by decide⟩)
              have hs2 := shrinkInv_set (idx := 4202) (v := scr1[4201]?.getD 0#32)
                hs1 (by omega) (Or.inr ⟨by unfold fkhGenLo; omega,
                  by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
              exact hCont _ _ hb2.1 hb2.2.1 (by rw [hb2.2.2.1, hac1])
                (by rw [hb2.2.2.2.1, hnc1]) (by rw [hb2.2.2.2.2, honc1]) hs2
                (by apply mem_set_congr
                    · assumption
                    · rfl
                    · decide
                    · exact h4201)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
