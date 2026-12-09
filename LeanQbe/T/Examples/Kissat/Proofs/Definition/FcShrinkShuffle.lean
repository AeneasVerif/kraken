/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_pick_random
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkCompact
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-Shuffle & Tail Phases of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.FcShrinkShuffle`)

Proves `shrink_wshuffle_wp` (per-literal watch-list collect/Fisher-Yates shuffle/relink) and
`shrink_tail_wp` (unit shuffle, `kissat_def_kitten_solve`, `kissat_def_kitten_core`, core mask
rebuild) over `ShrinkInv` and `FidK6BufOk`, using `KittenScrOff` direct scratch combinators.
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

/-! ## 0. Small Local List/Mem Helpers -/

private theorem tail_core_set_step {h : FullHdr} {hp buf : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {scr0 scr : List (BitVec 32)} {widx n0 : Nat} {v : BitVec 32}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) buf (scr.set widx v) ⋆ R) m)
    (hl : scr.length = n0) (hlo : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hhi : ∀ i, 4132 ≤ i → i < fkhGenLo → scr[i]? = scr0[i]?)
    (h1 : 4002 ≤ widx) (h2 : widx < 4130) :
    ∃ scr' : List (BitVec 32), scr'.length = n0 ∧
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) buf scr' ⋆ R) m :=
  ⟨scr.set widx v, by rw [List.length_set, hl],
    fun i hi => by rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo i hi],
    fun i hi1 hi2 => by rw [List.getElem?_set_ne (by omega), hhi i hi1 hi2], hm⟩

private theorem widx_lt_of_mask {pm eid : BitVec 32}
    (hpm : pm = 4002#32 ∨ pm = 4066#32) :
    let widx := pm + ((eid &&& 2047#32) >>> (5 : Nat))
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  have hmask : (eid &&& 2047#32).toNat ≤ 2047 := by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2047 from rfl]
    exact Nat.and_le_right
  have hshr : ((eid &&& 2047#32) >>> (5 : Nat)).toNat < 64 := by
    rw [BitVec.toNat_ushiftRight]; omega
  dsimp only
  rcases hpm with rfl | rfl
  · rw [BitVec.toNat_add, show (4002#32 : BitVec 32).toNat = 4002 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, show (4066#32 : BitVec 32).toNat = 4066 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem arena_widx_lt_swap {scr : List (BitVec 32)} {base cnt mc2 k j : Nat}
    (hw : ∀ q < cnt, (scr[base + q]?.getD 0#32).toNat < mc2)
    (hk : k < cnt) (hj : j < cnt) (hle : base + cnt ≤ scr.length) :
    let scr' := (scr.set (base + k) (scr[base + j]'(by omega))).set
      (base + j) (scr[base + k]'(by omega))
    ∀ q < cnt, (scr'[base + q]?.getD 0#32).toNat < mc2 := by
  intro scr' q hq
  dsimp only [scr']
  by_cases hqj : base + j = base + q
  · rw [← hqj, List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some,
      scr_getElem_getD (by omega)]
    exact hw k hk
  · rw [List.getElem?_set_ne hqj]
    by_cases hqk : base + k = base + q
    · rw [← hqk, List.getElem?_set_self (by omega), Option.getD_some,
        scr_getElem_getD (by omega)]
      exact hw j hj
    · rw [List.getElem?_set_ne hqk]
      exact hw q hq

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev shrinkWShuffleSwapExpr (hp scrPtr : BitVec 64)
    (dst_off o_arena cnt : BitVec 32) (cont : Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js_4 : Tup Cont [[i32]] => Blocks.cons (fun pk : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pk.fst, Arg.var cnt, ()))
      fun p_klt =>
    Expr.jnz (Arg.var p_klt.fst)
      (Expr.call (as := [i64, i32]) (bs := [i32])
        "kissat_def_pick_random" (Arg.var hp, Arg.var pk.fst, ()) fun rj =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1, ())) fun pk1 =>
        Expr.jump Js_4.fst (Arg.var pk1.fst, ())) Blocks.nil)
      fun Js_5 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
        (Arg.var rj.fst, Arg.var pk.fst, ())) fun p_ne =>
      Expr.jnz (Arg.var p_ne.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa0 =>
        shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var pk.fst) fun p_ak =>
        Expr.load i32 p_ak fun tk =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa1 =>
        shrinkScrAddPtr scrPtr (Arg.var pa1.fst) (Arg.var pk.fst) fun p_ak2 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa2 =>
        shrinkScrAddPtr scrPtr (Arg.var pa2.fst) (Arg.var rj.fst) fun p_aj =>
        Expr.load i32 p_aj fun tj =>
        Expr.store (t := i32) (Arg.var tj) p_ak2
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa3 =>
          shrinkScrAddPtr scrPtr (Arg.var pa3.fst) (Arg.var rj.fst) fun p_aj2 =>
          Expr.store (t := i32) (Arg.var tk) p_aj2 (Expr.jump Js_5.fst ())))
        (Expr.jump Js_5.fst ()))
      cont) Blocks.nil)
  fun Js_4 => Expr.jump Js_4.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkWShuffleRelinkExpr (scrPtr : BitVec 64)
    (lit dst_off o_whead o_wnext o_wtail o_arena cnt : BitVec 32)
    (Js_3 : Cont []) : Expr Val Cont [Ty.bool] :=
  shrinkScrAddPtr scrPtr (Arg.var o_arena) (Arg.var dst_off) fun p_f =>
  Expr.load i32 p_f fun first_w =>
  shrinkScrAddPtr scrPtr (Arg.var o_whead) (Arg.var lit) fun p_wh2 =>
  Expr.store (t := i32) (Arg.var first_w) p_wh2
    (Expr.group (fun Js_4 : Tup Cont [[i32, i32]] => Blocks.cons
      (fun pkp : Tup Val [i32, i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl)
        (Arg.var pkp.fst, Arg.var cnt, ())) fun p_klt =>
      Expr.jnz (Arg.var p_klt.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ()))
          fun pa0 =>
        shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var pkp.fst) fun p_ac =>
        Expr.load i32 p_ac fun cur_w =>
        shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var pkp.snd.fst) fun p_wn =>
        Expr.store (t := i32) (Arg.var cur_w) p_wn
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pkp.fst, Arg.imm 1, ()))
            fun pk1 =>
          Expr.jump Js_4.fst (Arg.var pk1.fst, Arg.var cur_w, ())))
        (shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var pkp.snd.fst) fun p_wn =>
        Expr.store (t := i32) (Arg.imm 4294967295) p_wn
          (shrinkScrAddPtr scrPtr (Arg.var o_wtail) (Arg.var lit) fun p_wt =>
          Expr.store (t := i32) (Arg.var pkp.snd.fst) p_wt (Expr.jump Js_3 ()))))
      Blocks.nil)
    fun Js_4 => Expr.jump Js_4.fst (Arg.imm 1, Arg.var first_w, ()))

public noncomputable abbrev shrinkWShuffleExpr (hp scrPtr : BitVec 64)
    (nv mc acap dst_off o_whead o_wnext o_wtail o_arena : BitVec 32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p_nl =>
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p_lit : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p_lit.fst, Arg.var p_nl.fst, ()))
      fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst)
      (shrinkScrAddPtr scrPtr (Arg.var o_whead) (Arg.var p_lit.fst) fun p_wh =>
      Expr.load i32 p_wh fun w0 =>
      Expr.group (fun Js_1 : Tup Cont [[i32, i32]] => Blocks.cons (fun pw : Tup Val [i32, i32] =>
        let w := pw.fst; let cnt := pw.snd.fst
        Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
          Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_lit.fst, Arg.imm 1, ())) fun p_l1 =>
            Expr.jump Js.fst (Arg.var p_l1.fst, ())) Blocks.nil)
          fun Js_3 =>
          Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var cnt, Arg.imm 1, ()))
            fun p_gt1 =>
          Expr.jnz (Arg.var p_gt1.fst)
            (shrinkWShuffleSwapExpr hp scrPtr dst_off o_arena cnt
              (shrinkWShuffleRelinkExpr scrPtr p_lit.fst dst_off o_whead o_wnext o_wtail o_arena
                cnt Js_3.fst))
            (Expr.jump Js_3.fst ())) Blocks.nil)
        fun Js_2 =>
        Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var mc, Arg.imm 1, ())) fun p_mc2 =>
        Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var w, Arg.var p_mc2.fst, ()))
          fun p_wlt =>
        Expr.jnz (Arg.var p_wlt.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var dst_off, Arg.var cnt, ())) fun p_dc =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p_dc.fst, Arg.var acap, ()))
            fun p_fit =>
          Expr.jnz (Arg.var p_fit.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var dst_off, ())) fun pa0 =>
            shrinkScrAddPtr scrPtr (Arg.var pa0.fst) (Arg.var cnt) fun p_ac =>
            Expr.store (t := i32) (Arg.var w) p_ac
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var cnt, Arg.imm 1, ())) fun pc1 =>
              shrinkScrAddPtr scrPtr (Arg.var o_wnext) (Arg.var w) fun p_wn =>
              Expr.load i32 p_wn fun w_next =>
              Expr.jump Js_1.fst (Arg.var w_next, Arg.var pc1.fst, ())))
            (Expr.jump Js_2.fst ()))
          (Expr.jump Js_2.fst ())) Blocks.nil)
      fun Js_1 => Expr.jump Js_1.fst (Arg.var w0, Arg.imm 0, ()))
      cont) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkTailCoreScanExpr (scrPtr : BitVec 64)
    (o_cl_meta o_cl_aux : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js_z : Tup Cont [[i32]] => Blocks.cons (fun pz : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pz.fst, Arg.imm 128, ()))
      fun p_ltz =>
    Expr.jnz (Arg.var p_ltz.fst)
      (shrinkScrAddPtr scrPtr (Arg.imm 4002) (Arg.var pz.fst) fun p_mz =>
      Expr.store (t := i32) (Arg.imm 0) p_mz
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pz.fst, Arg.imm 1, ())) fun pz1 =>
        Expr.jump Js_z.fst (Arg.var pz1.fst, ())))
      (shrinkScrImmPtr scrPtr 4194 fun p_onc =>
      Expr.load i32 p_onc fun onc2 =>
      Expr.group (fun Js_i : Tup Cont [[i32, Ty.bool]] => Blocks.cons
        (fun pia : Tup Val [i32, Ty.bool] =>
        let i := pia.fst; let any := pia.snd.fst
        Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var i, Arg.var onc2, ()))
          fun p_lti =>
        Expr.jnz (Arg.var p_lti.fst)
          (Expr.group (fun _ : Tup Cont [[Ty.bool]] => Blocks.cons
            (fun p_any : Tup Val [Ty.bool] =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var i, Arg.imm 1, ())) fun pi1 =>
            Expr.jump Js_i.fst (Arg.var pi1.fst, Arg.var p_any.fst, ())) Blocks.nil)
          fun Js_step =>
          shrinkScrAddPtr scrPtr (Arg.var o_cl_meta) (Arg.var i) fun p_mt =>
          Expr.load i32 p_mt fun cm =>
          Expr.let_ (Op.mk (OpCode.and i32) (Arg.var cm, Arg.imm 2147483648, ())) fun p_b =>
          Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_b.fst, Arg.imm 0, ()))
            fun p_core =>
          Expr.jnz (Arg.var p_core.fst)
            (shrinkScrAddPtr scrPtr (Arg.var o_cl_aux) (Arg.var i) fun p_ax =>
            Expr.load i32 p_ax fun eid =>
            Expr.let_ (Op.mk (OpCode.and i32) (Arg.var eid, Arg.imm 2047, ())) fun p_idx =>
            Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons
              (fun p_mb : Tup Val [i32] =>
              Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p_idx.fst, Arg.imm 5, ()))
                fun p_shr =>
              Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_mb.fst, Arg.var p_shr.fst, ()))
                fun p_wi =>
              shrinkScrOffPtr scrPtr (Arg.var p_wi.fst) fun p_w1 =>
              shrinkScrOffPtr scrPtr (Arg.var p_wi.fst) fun p_w2 =>
              Expr.load i32 p_w2 fun wold =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p_idx.fst, Arg.imm 31, ()))
                fun p_bit =>
              Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p_bit.fst, ()))
                fun p_shl =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var wold, Arg.var p_shl.fst, ()))
                fun p_or =>
              Expr.store (t := i32) (Arg.var p_or.fst) p_w1
                (Expr.jump Js_step.fst (Arg.imm true, ()))) Blocks.nil)
            fun Js_mb =>
            Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var eid, Arg.imm 11, ())) fun p_pol =>
            Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_pol.fst, Arg.imm 0, ()))
              fun p_pos =>
            Expr.jnz (Arg.var p_pos.fst)
              (Expr.jump Js_mb.fst (Arg.imm 4002, ()))
              (Expr.jump Js_mb.fst (Arg.imm 4066, ())))
            (Expr.jump Js_step.fst (Arg.var any, ())))
          (Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
            Expr.ret (Arg.var any, ())) Blocks.nil)
          fun Js_done =>
          Expr.jnz (Arg.var any)
            (shrinkScrImmPtr scrPtr 4130 fun p_gf =>
            Expr.store (t := i32) (Arg.imm 1) p_gf
              (shrinkScrImmPtr scrPtr 4131 fun p_rg =>
              Expr.store (t := i32) (Arg.imm 1) p_rg (Expr.jump Js_done.fst ())))
            (Expr.jump Js_done.fst ()))) Blocks.nil)
        fun Js_i => Expr.jump Js_i.fst (Arg.imm 0, Arg.imm false, ()))) Blocks.nil)
  fun Js_z => Expr.jump Js_z.fst (Arg.imm 0, ())

public noncomputable abbrev shrinkTailExpr (hp : BitVec 64) (tick_lim : BitVec 32)
    (scrPtr : BitVec 64) (nunits o_units o_cl_meta o_cl_aux : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun pu : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pu.fst, Arg.var nunits, ()))
      fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst)
      (Expr.call (as := [i64, i32]) (bs := [i32])
        "kissat_def_pick_random" (Arg.var hp, Arg.var pu.fst, ()) fun rj =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ : Tup Val [] =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pu.fst, Arg.imm 1, ())) fun pu1 =>
        Expr.jump Js.fst (Arg.var pu1.fst, ())) Blocks.nil)
      fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var rj.fst, Arg.var pu.fst, ()))
        fun p_ne =>
      Expr.jnz (Arg.var p_ne.fst)
        (shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var pu.fst) fun p_ui =>
        Expr.load i32 p_ui fun tu =>
        shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var pu.fst) fun p_ui2 =>
        shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var rj.fst) fun p_uj =>
        Expr.load i32 p_uj fun tj =>
        Expr.store (t := i32) (Arg.var tj) p_ui2
          (shrinkScrAddPtr scrPtr (Arg.var o_units) (Arg.var rj.fst) fun p_uj2 =>
          Expr.store (t := i32) (Arg.var tu) p_uj2 (Expr.jump Js_1.fst ())))
        (Expr.jump Js_1.fst ()))
      (Expr.call (as := [i64, i32]) (bs := [i64])
        "kissat_def_kitten_solve" (Arg.var hp, Arg.var tick_lim, ()) fun sr =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (Arg.var sr.fst, Arg.imm 20, ()))
        fun p_n20 =>
      Expr.jnz (Arg.var p_n20.fst) (Expr.ret (Arg.imm false, ()))
        (Expr.call (as := [i64]) (bs := []) "kissat_def_kitten_core" (Arg.var hp, ()) fun _ =>
        shrinkTailCoreScanExpr scrPtr o_cl_meta o_cl_aux))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-! ## 2. Watch-Shuffle Phase WP (`shrink_wshuffle_wp`) -/

private theorem shrink_wshuffle_swap_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap dst_off o_arena cnt : BitVec 32} {cont : Expr Val Cont [Ty.bool]}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hdst_fit : dst_off.toNat + cnt.toNat ≤ acap.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hw_in : ∀ q < cnt.toNat,
      (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      ShrinkInv scr0 scr' mv acap →
      (∀ q < cnt.toNat,
        (scr'[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (shrinkWShuffleSwapExpr hp h.scratch_buf dst_off o_arena cnt cont) m_in := by
  refine wp_while_state (fun k : BitVec 32 => (k, ())) (fun k => cnt.toNat - k.toNat)
    (fun k m1 => ∃ scr1 : List (BitVec 32), k.toNat ≤ cnt.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr1 mv acap ∧
      (∀ q < cnt.toNat,
        (scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, rfl, rfl, hsok_in, hw_in, hm_in⟩)) ?_
  rintro _ k m1 ⟨scr1, hk_le, hok1, hmv1, hac1, hnc1, honc1, hs1, hw1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hk_lt => ?_)
    (fun _ => hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hs1 hw1 hm1)
  refine wp_call_of_spec _ _ (hRand (hp, k, ()) m1 _ X ?_)
  refine ⟨h, scr1, R, by unfold fidK6Base; omega, hm1,
    fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩
  dsimp only
  have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
  have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
  have hw2 : ∀ q < cnt.toNat,
      (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
    intro q hq
    rw [hpres2 (4224 + 47 * mv.toNat + dst_off.toNat + q) (by omega)
      (Or.inr (by unfold fkhGenHi; omega))]
    exact hw1 q hq
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (by omega)
  refine wp_join0
    (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
      scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
      scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr3 mv acap ∧
      (∀ q < cnt.toNat,
        (scr3[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
    (fun _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add (va := k) (vb := 1#32) rfl rfl ?_; dsimp only
      exact head_wp_jump rfl rfl (ih (k + 1#32) m3 (by rw [hk1]; omega)
        ⟨scr3, by rw [hk1]; omega, hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩))
    (fun _ hJs5 => ?_)
  have hfit2 := fidK6BufOk_fit hb2.1
  have hlt2 := fidK6BufOk_len_lt hb2.1
  rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
  refine scr_jnz_ne (fun hrj_ne => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs5 m2 ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
      by rw [hb2.2.2.2.1, hnc1], by rw [hb2.2.2.2.2, honc1], hs2, hw2, hm2⟩))
  have hrj_nv : rj.toNat < k.toNat := by
    by_cases hkz : k = 0#32
    · exact absurd (hrj0 hkz |>.trans hkz.symm) hrj_ne
    · exact hrj_lt (Nat.pos_of_ne_zero fun h => hkz (BitVec.eq_of_toNat_eq h))
  have hi_k : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr2.length :=
    scr_ar2_lt (by omega) hfit2
  have hi_j : 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat < scr2.length :=
    scr_ar2_lt (by omega) hfit2
  refine scr_add2_swap_wp (scr_base_add2_lt ho_ar hi_k hlt2) (scr_base_add2_lt ho_ar hi_j hlt2)
    hi_k hi_j hm2 fun m3 hm3 => ?_
  have hb3a := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j)
    hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hb3b := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
    hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hs3a := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]'hi_j)
    hs2 hi_k scr_ge4224_2
  have hs3b := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_k)
    hs3a (scr_len_set_lt hi_j) scr_ge4224_2
  have hw3 := arena_widx_lt_swap (base := 4224 + 47 * mv.toNat + dst_off.toNat)
    hw2 hk_lt (Nat.lt_trans hrj_nv hk_lt) (by omega)
  exact head_wp_jump rfl rfl (hJs5 m3 ⟨_, hb3b.1, hb3b.2.1,
    by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
    by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1],
    by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1], hs3b, hw3, hm3⟩)

private theorem shrink_wshuffle_relink_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap lit dst_off o_whead o_wnext o_wtail o_arena cnt : BitVec 32}
    {Js_3 : Cont []}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hlit : lit.toNat < 2 * mv.toNat) (hcnt : 1 < cnt.toNat)
    (hdst_fit : dst_off.toNat + cnt.toNat ≤ acap.toNat)
    (ho_wh : o_whead.toNat = 4224 + 11 * mv.toNat)
    (ho_wn : o_wnext.toNat = 4224 + 13 * mv.toNat)
    (ho_wt : o_wtail.toNat = 4224 + 45 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hw_in : ∀ q < cnt.toNat,
      (scr_in[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hDone : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      ShrinkInv scr0 scr' mv acap →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Js_3 () m') :
    wp Γ Q X (shrinkWShuffleRelinkExpr h.scratch_buf lit dst_off
      o_whead o_wnext o_wtail o_arena cnt Js_3) m_in := by
  have hfit_in := fidK6BufOk_fit hok_in
  have hlt_in := fidK6BufOk_len_lt hok_in
  rw [hmv_in, hsok_in.2.2.2.2, Option.getD_some, Option.getD_some] at hfit_in
  have hi_f : 4224 + 47 * mv.toNat + dst_off.toNat < scr_in.length := scr_ar_lt (by omega) hfit_in
  have hi_wh : 4224 + 11 * mv.toNat + lit.toNat < scr_in.length := scr_reg_lt_ac 11 2 hlit hfit_in
  refine scr_off_load_wp (scr_base_add_lt ho_ar hi_f hlt_in) hi_f hm_in ?_
  generalize hfw : scr_in[4224 + 47 * mv.toNat + dst_off.toNat]'hi_f = first_w
  have hfw_lt : first_w.toNat < 8 * mv.toNat := by
    rw [← hfw, scr_getElem_getD hi_f]; simpa only [Nat.add_zero] using hw_in 0 (by omega)
  refine scr_off_store_wp (scr_base_add_lt ho_wh hi_wh hlt_in) hi_wh hm_in fun m0 hm0 => ?_
  have hb0 := shrink_bufOk_set_outside (idx := 4224 + 11 * mv.toNat + lit.toNat) (v := first_w)
    hok_in hmv_in rfl (Or.inr (Or.inl (scr_in_lo29 11 2 hlit)))
  have hs0 := shrinkInv_k_ge (idx := 4224 + 11 * mv.toNat + lit.toNat) (v := first_w)
    hsok_in hi_wh scr_ge4224
  have hw0 : ∀ q < cnt.toNat,
      ((scr_in.set (4224 + 11 * mv.toNat + lit.toNat) first_w)[
        4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
    intro q hq; rw [List.getElem?_set_ne (by omega)]; exact hw_in q hq
  refine wp_while_state (ts := [i32, i32])
    (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ())) (fun st => cnt.toNat - st.1.toNat)
    (fun st m1 => ∃ scr1 : List (BitVec 32), 1 ≤ st.1.toNat ∧ st.1.toNat ≤ cnt.toNat ∧
      st.2.toNat < 8 * mv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr1 mv acap ∧
      (∀ q < cnt.toNat,
        (scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL (1#32, first_w) m0
      ⟨_, Nat.le_refl 1, Nat.le_of_lt hcnt, hfw_lt, hb0.1, hb0.2.1,
        by rw [hb0.2.2.1, hsok_in.2.2.2.2], hb0.2.2.2.1, hb0.2.2.2.2, hs0, hw0, hm0⟩)) ?_
  rintro _ ⟨k, prev_w⟩ m1
    ⟨scr1, hk1_ge, hk1_le, hpw_lt, hok1, hmv1, hac1, hnc1, honc1, hs1, hw1, hm1⟩ ih
  dsimp only at hk1_ge hk1_le hpw_lt hw1 ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  have hi_wn := scr_reg_lt_ac 13 8 hpw_lt hfit1
  refine scr_jnz_ult (fun hk_lt => ?_) (fun _ => ?_)
  · have hi_ac : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr1.length :=
      scr_ar2_lt (by omega) hfit1
    refine scr_add2_load_wp (scr_base_add2_lt ho_ar hi_ac hlt1) hi_ac hm1 ?_
    generalize hcw : scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]'hi_ac = cur_w
    have hcw_lt : cur_w.toNat < 8 * mv.toNat := by
      rw [← hcw, scr_getElem_getD hi_ac]; exact hw1 k.toNat hk_lt
    refine scr_off_store_wp (scr_base_add_lt ho_wn hi_wn hlt1) hi_wn hm1 fun m2 hm2 => ?_
    have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (by omega)
    refine head_wp_add (va := k) (vb := 1#32) rfl rfl ?_; dsimp only
    have hb2 := shrink_bufOk_set_outside (idx := 4224 + 13 * mv.toNat + prev_w.toNat) (v := cur_w)
      hok1 hmv1 rfl (Or.inr (Or.inl (scr_in_lo29 13 8 hpw_lt)))
    have hs2 := shrinkInv_k_ge (idx := 4224 + 13 * mv.toNat + prev_w.toNat) (v := cur_w)
      hs1 hi_wn scr_ge4224
    have hw2 : ∀ q < cnt.toNat,
        ((scr1.set (4224 + 13 * mv.toNat + prev_w.toNat) cur_w)[
          4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
      intro q hq; rw [List.getElem?_set_ne (by omega)]; exact hw1 q hq
    exact head_wp_jump rfl rfl (ih (k + 1#32, cur_w) m2 (by dsimp only; rw [hk1]; omega)
      ⟨_, by dsimp only; rw [hk1]; omega, by dsimp only; rw [hk1]; omega, hcw_lt,
        hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1], by rw [hb2.2.2.2.1, hnc1],
        by rw [hb2.2.2.2.2, honc1], hs2, hw2, hm2⟩)
  · have hi_wt := scr_reg_lt_ac 45 2 hlit hfit1
    refine scr_off_store_imm_wp (scr_base_add_lt ho_wn hi_wn hlt1) hi_wn hm1 fun _ hm2 => ?_
    refine scr_off_store_wp (scr_base_add_lt ho_wt hi_wt hlt1)
      (scr_len_set_lt hi_wt) hm2 fun m3 hm3 => ?_
    have hb2 := shrink_bufOk_set_outside (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
      (v := (4294967295 : BitVec 32)) hok1 hmv1 rfl (Or.inr (Or.inl (scr_in_lo29 13 8 hpw_lt)))
    have hb3 := shrink_bufOk_set_outside (idx := 4224 + 45 * mv.toNat + lit.toNat) (v := prev_w)
      hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41 45)))
    have hs2 := shrinkInv_k_ge (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
      (v := (4294967295 : BitVec 32)) hs1 hi_wn scr_ge4224
    have hs3 := shrinkInv_k_ge (idx := 4224 + 45 * mv.toNat + lit.toNat) (v := prev_w)
      hs2 (scr_len_set_lt hi_wt) scr_ge4224
    exact head_wp_jump rfl rfl (hDone _ m3 hb3.1 hb3.2.1
      (by rw [hb3.2.2.1, hb2.2.2.1, hac1]) (by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1])
      (by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1]) hs3 hm3)

public theorem shrink_wshuffle_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv nv mc acap dst_off o_whead o_wnext o_wtail o_arena : BitVec 32}
    {cont : Expr Val Cont [Ty.bool]}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hmc : mc.toNat = 4 * mv.toNat)
    (hdst_le : dst_off.toNat ≤ acap.toNat)
    (ho_wh : o_whead.toNat = 4224 + 11 * mv.toNat)
    (ho_wn : o_wnext.toNat = 4224 + 13 * mv.toNat)
    (ho_wt : o_wtail.toNat = 4224 + 45 * mv.toNat)
    (ho_ar : o_arena.toNat = 4224 + 47 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hCont : ∀ scr' m', FidK6BufOk scr' →
      scr'[fkhMaxV]? = some mv → scr'[fkhAcap]? = some acap →
      scr'[fkhNc]? = scr_in[fkhNc]? → scr'[fkhOrigNc]? = scr_in[fkhOrigNc]? →
      ShrinkInv scr0 scr' mv acap →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (shrinkWShuffleExpr hp h.scratch_buf nv mc acap dst_off
      o_whead o_wnext o_wtail o_arena cont) m_in := by
  have hnl : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat := scr_bv32_shl1_nat (by omega)
  have hmc2 : (mc <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by omega), hmc]; omega
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  refine wp_while_state (fun lit : BitVec 32 => (lit, ())) (fun lit => 2 * nv.toNat - lit.toNat)
    (fun lit m1 => ∃ scr1 : List (BitVec 32), lit.toNat ≤ 2 * nv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr1 mv acap ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, rfl, rfl, hsok_in, hm_in⟩)) ?_
  rintro _ lit m1 ⟨scr1, hlit_le, hok1, hmv1, hac1, hnc1, honc1, hs1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hlit_sh => ?_)
    (fun _ => hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hs1 hm1)
  have hlit_lt : lit.toNat < 2 * nv.toNat := by rw [hnl] at hlit_sh; exact hlit_sh
  have hlit_mv : lit.toNat < 2 * mv.toNat :=
    Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hnv_le)
  have hi_wh1 := scr_reg_lt_ac 11 2 hlit_mv hfit1
  refine scr_off_load_wp (scr_base_add_lt ho_wh hi_wh1 hlt1) hi_wh1 hm1 ?_
  generalize scr1[4224 + 11 * mv.toNat + lit.toNat]'hi_wh1 = w0
  refine wp_while_state (ts := [i32, i32])
    (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
    (fun st => acap.toNat - (dst_off.toNat + st.2.toNat))
    (fun st m2 => ∃ scr2 : List (BitVec 32),
      dst_off.toNat + st.2.toNat ≤ acap.toNat ∧
      FidK6BufOk scr2 ∧ scr2[fkhMaxV]? = some mv ∧ scr2[fkhAcap]? = some acap ∧
      scr2[fkhNc]? = scr_in[fkhNc]? ∧ scr2[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr2 mv acap ∧
      (∀ q < st.2.toNat,
        (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
    (fun _ hL1 => head_wp_jump rfl rfl (hL1 (w0, 0#32) m1
      ⟨scr1, by change dst_off.toNat + 0 ≤ acap.toNat; omega, hok1, hmv1, hac1, hnc1, honc1, hs1,
        fun _ hq => absurd hq (Nat.not_lt_zero _), hm1⟩)) ?_
  rintro _ ⟨w, cnt⟩ m2 ⟨scr2, hdc_le, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩ ih2
  dsimp only at hdc_le hw2 ih2
  rw [Blocks.get_here]; dsimp only
  have hfit2 := fidK6BufOk_fit hok2
  have hlt2 := fidK6BufOk_len_lt hok2
  rw [hmv2, hac2, Option.getD_some, Option.getD_some] at hfit2
  refine wp_join0
    (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
      scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
      scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
      ShrinkInv scr0 scr3 mv acap ∧
      (∀ q < cnt.toNat,
        (scr3[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
    (fun _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩ => by
      rw [Blocks.get_here]
      refine wp_join0
        (fun m4 => ∃ scr4 : List (BitVec 32), FidK6BufOk scr4 ∧
          scr4[fkhMaxV]? = some mv ∧ scr4[fkhAcap]? = some acap ∧
          scr4[fkhNc]? = scr_in[fkhNc]? ∧ scr4[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
          ShrinkInv scr0 scr4 mv acap ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
        (fun _ m4 ⟨scr4, hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩ => by
          rw [Blocks.get_here]
          have hl1 : (lit + 1#32).toNat = lit.toNat + 1 := scr_bv32_add1 (by omega)
          refine head_wp_add (va := lit) (vb := 1#32) rfl rfl ?_; dsimp only
          exact head_wp_jump rfl rfl (ih (lit + 1#32) m4 (by rw [hl1]; omega)
            ⟨scr4, by rw [hl1]; omega, hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩))
        (fun _ hJs3 => ?_)
      refine scr_jnz_ugt_imm (fun hcnt_gt1 => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs3 m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hm3⟩))
      change 1 < cnt.toNat at hcnt_gt1
      exact shrink_wshuffle_swap_wp hRand hmv_lo hmv_hi ho_ar hdc_le hok3 hmv3 hs3 hw3 hm3
        (fun scr4 m4 hok4 hmv4 hac4 hnc4 honc4 hs4 hw4 hm4 =>
          shrink_wshuffle_relink_wp hmv_lo hmv_hi (by omega) hcnt_gt1 hdc_le
            ho_wh ho_wn ho_wt ho_ar hok4 hmv4 hs4 hw4 hm4
            (fun scr5 m5 hok5 hmv5 hac5 hnc5 honc5 hs5 hm5 =>
              hJs3 m5 ⟨scr5, hok5, hmv5, hac5,
                hnc5.trans hnc4 |>.trans hnc3,
                honc5.trans honc4 |>.trans honc3, hs5, hm5⟩)))
    (fun _ hJs2 => ?_)
  refine head_wp_shl_imm (va := mc) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hw_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs2 m2 ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩))
  have hw_mv : w.toNat < 8 * mv.toNat := by rw [hmc2] at hw_lt; exact hw_lt
  refine head_wp_add (va := dst_off) (vb := cnt) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hdc_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs2 m2 ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩))
  have hdc_sum : dst_off.toNat + cnt.toNat < acap.toNat := by
    rw [scr_bv32_add (by omega)] at hdc_lt; exact hdc_lt
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := scr_bv32_add1 (by omega)
  have hi_ac2 : 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat < scr2.length :=
    scr_ar2_lt hdc_sum hfit2
  have hi_wn2 := scr_reg_lt_ac 13 8 hw_mv hfit2
  refine scr_add2_store_wp (scr_base_add2_lt ho_ar hi_ac2 hlt2) hi_ac2 hm2 fun m3 hm3 => ?_
  refine head_wp_add (va := cnt) (vb := 1#32) rfl rfl ?_; dsimp only
  refine scr_off_load_wp (scr_base_add_lt ho_wn hi_wn2 hlt2) (scr_len_set_lt hi_wn2) hm3 ?_
  have hb3 := shrink_bufOk_set_outside (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat)
    (v := w) hok2 hmv2 rfl (Or.inr (Or.inr (scr_ge41_2 47)))
  have hs3 := shrinkInv_k_ge (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) (v := w)
    hs2 hi_ac2 scr_ge4224_2
  have hw3 : ∀ q < (cnt + 1#32).toNat,
      ((scr2.set (4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) w)[
        4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
    rw [hcnt1]; intro q hq
    by_cases hqc : q = cnt.toNat
    · subst hqc; rw [List.getElem?_set_self hi_ac2, Option.getD_some]; exact hw_mv
    · rw [List.getElem?_set_ne (by omega)]; exact hw2 q (by omega)
  exact head_wp_jump rfl rfl (ih2 (_, cnt + 1#32) m3 (by dsimp only; rw [hcnt1]; omega)
    ⟨_, by dsimp only; rw [hcnt1]; omega, hb3.1, hb3.2.1,
      by rw [hb3.2.2.1, hac2], by rw [hb3.2.2.2.1, hnc2],
      by rw [hb3.2.2.2.2, honc2], hs3, hw3, hm3⟩)

/-! ## 3. Tail Phase WP (`shrink_tail_wp`) -/

private theorem shrink_tail_core_scan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv onc o_cl_meta o_cl_aux : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (honc : onc.toNat ≤ 4 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (honc_in : scr_in[fkhOrigNc]? = some onc)
    (hpre_lo : ∀ i < m8PosMask, scr_in[i]? = scr0[i]?)
    (hpre_hi : ∀ i, 4132 ≤ i → i < fkhGenLo → scr_in[i]? = scr0[i]?)
    (hlen0 : scr_in.length = scr0.length)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hRet : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr0.length →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkTailCoreScanExpr h.scratch_buf o_cl_meta o_cl_aux) m_in := by
  have hfit_in := fidK6BufOk_fit hok_in
  have hlt_in := fidK6BufOk_len_lt hok_in
  rw [hmv_in, Option.getD_some] at hfit_in
  refine wp_while_state (fun z : BitVec 32 => (z, ())) (fun z => 128 - z.toNat)
    (fun z m1 => ∃ scr1 : List (BitVec 32), z.toNat ≤ 128 ∧ scr1.length = scr_in.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr1[i]? = scr0[i]?) ∧
      scr1[fkhOrigNc]? = some onc ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hLz => head_wp_jump rfl rfl (hLz 0#32 m_in ⟨scr_in, Nat.zero_le _, rfl,
      hpre_lo, hpre_hi, honc_in, hm_in⟩)) ?_
  rintro _ z m1 ⟨scr1, hz_le, hl1, hlo1, hhi1, honc1, hm1⟩ ihz
  rw [Blocks.get_here]; dsimp only
  refine scr_jnz_ult_imm (fun hz_lt => ?_) (fun _ => ?_)
  · change z.toNat < 128 at hz_lt
    have hz1 : (z + 1#32).toNat = z.toNat + 1 := scr_bv32_add1 (by omega)
    refine scr_imm_off_store_imm_wp (scr_base_add (show (4002 : BitVec 32).toNat = 4002 from rfl)
      (by omega)) (by omega) hm1 fun m2 hm2 => ?_
    refine head_wp_add (va := z) (vb := 1#32) rfl rfl ?_; dsimp only
    exact head_wp_jump rfl rfl (ihz (z + 1#32) m2 (by rw [hz1]; omega)
      ⟨_, by rw [hz1]; omega, by rw [List.length_set, hl1],
        fun i hi => by rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo1 i hi],
        fun i hi1 hi2 => by rw [List.getElem?_set_ne (by omega), hhi1 i hi1 hi2],
        by rw [List.getElem?_set_ne (by unfold fkhOrigNc; omega)]; exact honc1, hm2⟩)
  · have hfit1 : 4224 + 47 * mv.toNat + (scr_in[fkhAcap]?.getD 0#32).toNat ≤ scr1.length :=
      hl1 ▸ hfit_in
    have hl_4194 : 4194 < scr1.length := scr_hdr_lt hfit1
    have honc1_val : scr1[4194]'hl_4194 = onc := by
      have hg : scr1[4194]? = some onc := honc1
      rw [List.getElem?_eq_getElem hl_4194] at hg; exact Option.some.inj hg
    refine scr_imm_load_wp (n := 4194) rfl hl_4194 hm1 ?_
    rw [honc1_val]
    refine wp_while_state (ts := [i32, Ty.bool])
      (fun st : BitVec 32 × Bool => (st.1, st.2, ())) (fun st => onc.toNat - st.1.toNat)
      (fun st m2 => ∃ scr2 : List (BitVec 32), st.1.toNat ≤ onc.toNat ∧
        scr2.length = scr_in.length ∧
        (∀ i < m8PosMask, scr2[i]? = scr0[i]?) ∧
        (∀ i, 4132 ≤ i → i < fkhGenLo → scr2[i]? = scr0[i]?) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
      (fun _ hLi => head_wp_jump rfl rfl (hLi (0#32, false) m1
        ⟨scr1, Nat.zero_le _, hl1, hlo1, hhi1, hm1⟩)) ?_
    rintro _ ⟨i, any⟩ m2 ⟨scr2, hi_le, hl2, hlo2, hhi2, hm2⟩ ihi
    dsimp only at hi_le ihi
    rw [Blocks.get_here]; dsimp only
    have hfit2 : 4224 + 47 * mv.toNat + (scr_in[fkhAcap]?.getD 0#32).toNat ≤ scr2.length :=
      hl2 ▸ hfit_in
    have hlt2 : scr2.length < 2 ^ 30 := hl2 ▸ hlt_in
    refine scr_jnz_ult (fun hi_lt => ?_) (fun _ => ?_)
    · have hi1 : (i + 1#32).toNat = i.toNat + 1 := scr_bv32_add1 (by omega)
      have hi_4 : i.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hi_lt honc
      have hi33 := scr_reg_lt_ac 33 4 hi_4 hfit2
      have hi37 := scr_reg_lt_ac 37 4 hi_4 hfit2
      refine wp_join_group (ts := [Ty.bool])
        (fun _ m3 => ∃ scr3 : List (BitVec 32), scr3.length = scr_in.length ∧
          (∀ i < m8PosMask, scr3[i]? = scr0[i]?) ∧
          (∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]?) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
        (fun _ pn m3 ⟨scr3, hl3, hlo3, hhi3, hm3⟩ => by
          rw [Blocks.get_here]
          refine head_wp_add (va := i) (vb := 1#32) rfl rfl ?_; dsimp only
          exact head_wp_jump rfl rfl (ihi (i + 1#32, pn.fst) m3 (by dsimp only; rw [hi1]; omega)
            ⟨scr3, by dsimp only; rw [hi1]; omega, hl3, hlo3, hhi3, hm3⟩))
        (fun _ hJstep => ?_)
      refine scr_off_load_wp (scr_base_add_lt ho_meta hi33 hlt2) hi33 hm2 ?_
      refine scr_jnz_and_ne0 (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJstep (any, ()) m2 ⟨scr2, hl2, hlo2, hhi2, hm2⟩))
      refine scr_off_load_wp (scr_base_add_lt ho_aux hi37 hlt2) hi37 hm2 ?_
      generalize scr2[4224 + 37 * mv.toNat + i.toNat]'hi37 = eid
      refine head_wp_and (va := eid) (vb := 2047#32) rfl rfl ?_; dsimp only
      refine wp_join_group (ts := [i32])
        (fun pm m3 => (pm.fst = 4002#32 ∨ pm.fst = 4066#32) ∧ m3 = m2)
        (fun _ pm m3 ⟨hpm, hm3⟩ => by
          subst hm3; rw [Blocks.get_here]
          obtain ⟨hw_lo, hw_hi⟩ := widx_lt_of_mask (eid := eid) hpm
          have hw_lt : (pm.fst + (eid &&& 2047#32) >>> (5 : Nat)).toNat < scr2.length :=
            scr_hdr_lt hfit2 (Nat.lt_trans hw_hi (by decide))
          refine head_wp_lshr_imm (va := eid &&& 2047#32) (c := 5) rfl rfl ?_; dsimp only
          refine head_wp_add (va := pm.fst) (vb := (eid &&& 2047#32) >>> (5 : Nat)) rfl rfl ?_
          dsimp only
          refine scr_ptr_wp rfl ?_; dsimp only
          refine scr_ptr_wp rfl ?_; dsimp only
          refine scr_load_at_wp hw_lt hm2 ?_
          refine head_wp_and (va := eid &&& 2047#32) (vb := 31#32) rfl rfl ?_; dsimp only
          refine head_wp_shl (va := 1#32) (vb := (eid &&& 2047#32) &&& 31#32) rfl rfl ?_; dsimp only
          refine head_wp_or rfl rfl ?_; dsimp only
          refine scr_store_at_wp hw_lt hm2 fun m4 hm4 => ?_
          exact head_wp_jump rfl rfl (hJstep (true, ()) m4
            (tail_core_set_step hm4 hl2 hlo2 hhi2 hw_lo hw_hi)))
        (fun _ hJmb => ?_)
      refine head_wp_lshr_imm (va := eid) (c := 11) rfl rfl ?_; dsimp only
      exact scr_jnz_eq_imm
        (fun _ => head_wp_jump rfl rfl (hJmb (4002#32, ()) m2 ⟨Or.inl rfl, rfl⟩))
        (fun _ => head_wp_jump rfl rfl (hJmb (4066#32, ()) m2 ⟨Or.inr rfl, rfl⟩))
    · refine wp_join0
        (fun m3 => ∃ scr3 : List (BitVec 32), scr3.length = scr_in.length ∧
          (∀ i < m8PosMask, scr3[i]? = scr0[i]?) ∧
          (∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]?) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
        (fun _ m3 ⟨scr3, hl3, hlo3, hhi3, hm3⟩ => by
          rw [Blocks.get_here]
          exact head_wp_ret rfl (hRet any scr3 m3 (hl3.trans hlen0) hlo3 hhi3 hm3))
        (fun _ hJdone => ?_)
      refine head_wp_jnz (vc := any) rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJdone m2 ⟨scr2, hl2, hlo2, hhi2, hm2⟩))
      have h4130 : 4130 < scr2.length := scr_hdr_lt hfit2
      have h4131 : 4131 < scr2.length := scr_hdr_lt hfit2
      refine scr_imm_store_imm_wp (n := 4130) rfl h4130 hm2 fun _ hm3a => ?_
      refine scr_imm_store_imm_wp (n := 4131) rfl (scr_len_set_lt h4131) hm3a fun m3b hm3b => ?_
      exact head_wp_jump rfl rfl (hJdone m3b ⟨_, by simp only [List.length_set, hl2],
        fun i' hi' => by
          rw [List.getElem?_set_ne (by unfold m8PosMask at hi'; omega),
            List.getElem?_set_ne (by unfold m8PosMask at hi'; omega), hlo2 i' hi'],
        fun i' hi1' hi2' => by
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hhi2 i' hi1' hi2'],
        hm3b⟩)

public theorem shrink_tail_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {tick_lim mv acap onc nunits o_units o_cl_meta o_cl_aux : BitVec 32}
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (honc : onc.toNat ≤ 4 * mv.toNat) (hnu : nunits.toNat ≤ 4 * mv.toNat)
    (ho_units : o_units.toNat = 4224 + 41 * mv.toNat)
    (ho_meta : o_cl_meta.toNat = 4224 + 33 * mv.toNat)
    (ho_aux : o_cl_aux.toNat = 4224 + 37 * mv.toNat)
    (hok_in : FidK6BufOk scr_in) (hmv_in : scr_in[fkhMaxV]? = some mv)
    (honc_in : scr_in[fkhOrigNc]? = some onc) (hnc_in : scr_in[fkhNc]? = some onc)
    (hsok_in : ShrinkInv scr0 scr_in mv acap)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in)
    (hSpec : ∀ (ok : Bool) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_fuel fuel'
      scr'.length = scr0.length → fuel'.toNat ≤ h.fuel.toNat →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) →
      (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkTailExpr hp tick_lim h.scratch_buf nunits o_units o_cl_meta o_cl_aux) m_in := by
  refine wp_while_state (fun ui : BitVec 32 => (ui, ())) (fun ui => nunits.toNat - ui.toNat)
    (fun ui m1 => ∃ scr1 : List (BitVec 32), ui.toNat ≤ nunits.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhOrigNc]? = some onc ∧ scr1[fkhNc]? = some onc ∧
      ShrinkInv scr0 scr1 mv acap ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_in ⟨scr_in, Nat.zero_le _, hok_in, hmv_in,
      hsok_in.2.2.2.2, honc_in, hnc_in, hsok_in, hm_in⟩)) ?_
  rintro _ ui m1 ⟨scr1, hui_le, hok1, hmv1, hac1, honc1, hnc1, hs1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hui_lt => ?_) (fun _ => ?_)
  · refine wp_call_of_spec _ _ (hRand (hp, ui, ()) m1 _ X ?_)
    refine ⟨h, scr1, R, by unfold fidK6Base; omega, hm1,
      fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩
    dsimp only
    have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
    have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
    have hui1 : (ui + 1#32).toNat = ui.toNat + 1 := scr_bv32_add1 (by omega)
    refine wp_join0
      (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
        scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
        scr3[fkhOrigNc]? = some onc ∧ scr3[fkhNc]? = some onc ∧
        ShrinkInv scr0 scr3 mv acap ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
      (fun _ m3 ⟨scr3, hok3, hmv3, hac3, honc3, hnc3, hs3, hm3⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add (va := ui) (vb := 1#32) rfl rfl ?_; dsimp only
        exact head_wp_jump rfl rfl (ih (ui + 1#32) m3 (by rw [hui1]; omega)
          ⟨scr3, by rw [hui1]; omega, hok3, hmv3, hac3, honc3, hnc3, hs3, hm3⟩))
      (fun _ hJs1 => ?_)
    have hfit2 := fidK6BufOk_fit hb2.1
    have hlt2 := fidK6BufOk_len_lt hb2.1
    rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
    refine scr_jnz_ne (fun hrj_ne => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs1 m2 ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
        by rw [hb2.2.2.2.2, honc1], by rw [hb2.2.2.2.1, hnc1], hs2, hm2⟩))
    have hrj_ui : rj.toNat < ui.toNat := by
      by_cases huiz : ui = 0#32
      · exact absurd (hrj0 huiz |>.trans huiz.symm) hrj_ne
      · exact hrj_lt (Nat.pos_of_ne_zero fun h => huiz (BitVec.eq_of_toNat_eq h))
    have hui_4 : ui.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hui_lt hnu
    have hrj_4 : rj.toNat < 4 * mv.toNat := Nat.lt_trans hrj_ui hui_4
    have hi_u := scr_reg_lt_ac 41 4 hui_4 hfit2
    have hi_j := scr_reg_lt_ac 41 4 hrj_4 hfit2
    refine scr_off_swap_wp (scr_base_add_lt ho_units hi_u hlt2) (scr_base_add_lt ho_units hi_j hlt2)
      hi_u hi_j hm2 fun m3 hm3 => ?_
    have hb3a := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + ui.toNat)
      (v := scr2[4224 + 41 * mv.toNat + rj.toNat]'hi_j)
      hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (scr_ge41 41)))
    have hb3b := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + rj.toNat)
      (v := scr2[4224 + 41 * mv.toNat + ui.toNat]'hi_u)
      hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (scr_ge41 41)))
    have hs3a := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + ui.toNat)
      (v := scr2[4224 + 41 * mv.toNat + rj.toNat]'hi_j)
      hs2 hi_u scr_ge4224
    have hs3b := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + rj.toNat)
      (v := scr2[4224 + 41 * mv.toNat + ui.toNat]'hi_u)
      hs3a (scr_len_set_lt hi_j) scr_ge4224
    exact head_wp_jump rfl rfl (hJs1 m3 ⟨_, hb3b.1, hb3b.2.1,
      by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
      by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1],
      by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1], hs3b, hm3⟩)
  · refine wp_call_of_spec _ _ (hSolve (hp, tick_lim, ()) m1 _ X ?_)
    refine ⟨h, scr1, R, hok1, by rw [honc1, hnc1]; exact Nat.le_refl _, hm1,
      fun sr scr2 fuel' m2 => ?_⟩
    dsimp only
    intro hok2 hl2 hpre2 honc2 hmv2 _ _ _ hfuel hm2
    have hlo2 : ∀ i < m8PosMask, scr2[i]? = scr0[i]? := fun i hi => by
      rw [hpre2 i (by unfold m8PosMask at hi; unfold fidK6Base; omega), hs1.2.1 i hi]
    have hhi2 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr2[i]? = scr0[i]? := fun i hi1 hi2 => by
      rw [hpre2 i (by unfold fkhGenLo at hi2; unfold fidK6Base; omega), hs1.2.2.1 i hi1 hi2]
    refine scr_jnz_ne64_imm
      (fun _ => head_wp_ret rfl (hSpec false fuel' scr2 m2 (hl2.trans hs1.1) hfuel hlo2 hhi2 hm2))
      (fun _ => ?_)
    refine wp_call_of_spec _ _ (hCore (hp, ()) m2 _ X ?_)
    refine ⟨h.set_fuel fuel', scr2, R, hok2, hm2, fun scr3 m3 hl3 hpres3 hok3 hm3 => ?_⟩
    have hmv2' : scr2[fkhMaxV]? = some mv := by rw [hmv2, hmv1]
    have hfit2 := fidK6BufOk_fit hok2
    rw [hmv2', Option.getD_some] at hfit2
    have hpres3' := hpres3
    rw [hmv2', Option.getD_some] at hpres3'
    have hp3_lo : ∀ idx < 4224 + 6 * mv.toNat, scr3[idx]? = scr2[idx]? :=
      fun idx hidx => hpres3' idx (by omega) (Or.inl hidx)
    have hmv3 : scr3[fkhMaxV]? = some mv := by
      rw [hp3_lo fkhMaxV (by unfold fkhMaxV; omega), hmv2']
    have honc3 : scr3[fkhOrigNc]? = some onc := by
      rw [hp3_lo fkhOrigNc (by unfold fkhOrigNc; omega), honc2, honc1]
    have hlo3 : ∀ i < m8PosMask, scr3[i]? = scr0[i]? := fun i hi => by
      rw [hp3_lo i (by unfold m8PosMask at hi; omega), hlo2 i hi]
    have hhi3 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]? := fun i hi1 hi2 => by
      rw [hp3_lo i (by unfold fkhGenLo at hi2; omega), hhi2 i hi1 hi2]
    exact shrink_tail_core_scan_wp (h := h.set_fuel fuel') hmv_lo hmv_hi honc ho_meta ho_aux
      hok3 hmv3 honc3 hlo3 hhi3 (hl3.trans (hl2.trans hs1.1)) hm3
      (fun ok scr4 m4 hl4 hlo4 hhi4 hm4 => hSpec ok fuel' scr4 m4 hl4 hfuel hlo4 hhi4 hm4)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
