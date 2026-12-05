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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-Shuffle & Tail Phases of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.FcShrinkShuffle`)

Proves `shrink_wshuffle_wp` (per-literal watch-list collect/Fisher-Yates shuffle/relink) and
`shrink_tail_wp` (unit shuffle, `kissat_def_kitten_solve`, `kissat_def_kitten_core`, core mask
rebuild) over `ShrinkInv` and `FidK6BufOk`.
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

/-! ## 0. Small Local List/Mem Helpers -/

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

private theorem mem_swap_congr {h : FullHdr} {hp buf : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {scr : List (BitVec 32)} {i₁ i₂ j₁ j₂ : Nat} {v₁ v₂ w₁ w₂ : BitVec 32}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) buf ((scr.set i₁ v₁).set j₁ w₁) ⋆ R)) m)
    (hi : i₁ = i₂) (hv : v₁ = v₂) (hj : j₁ = j₂) (hw : w₁ = w₂) :
    (Eq (h.At hp) ⋆ array (t := i32) buf ((scr.set i₂ v₂).set j₂ w₂) ⋆ R) m := by
  subst hi; subst hv; subst hj; subst hw; simpa only [sep_assoc] using hm

private theorem tail_core_set_step {h : FullHdr} {hp buf : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {scr0 scr : List (BitVec 32)} {widx n0 : Nat} {v : BitVec 32}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) buf (scr.set widx v) ⋆ R)) m)
    (hl : scr.length = n0) (hlo : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hhi : ∀ i, 4132 ≤ i → i < fkhGenLo → scr[i]? = scr0[i]?)
    (h1 : 4002 ≤ widx) (h2 : widx < 4130) :
    ∃ scr' : List (BitVec 32), scr'.length = n0 ∧
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr0[i]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) buf scr' ⋆ R) m :=
  ⟨scr.set widx v, by rw [List.length_set, hl],
    fun i hi => by rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo i hi],
    fun i hi1 hi2 => by rw [List.getElem?_set_ne (by omega), hhi i hi1 hi2],
    by simpa only [sep_assoc] using hm⟩

private theorem off_add_eq {off x : BitVec 32} {base : Nat}
    (hoff : off.toNat = base) (hlt : base + x.toNat < 2 ^ 32) :
    (off + x).toNat = base + x.toNat := by
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]

private theorem off_add2_eq {off a b : BitVec 32} {base : Nat}
    (hoff : off.toNat = base) (hlt : base + a.toNat + b.toNat < 2 ^ 32) :
    (off + a + b).toNat = base + a.toNat + b.toNat := by
  rw [BitVec.toNat_add, off_add_eq hoff (by omega), Nat.mod_eq_of_lt hlt]

private theorem widx_lt_of_mask {pm eid : BitVec 32}
    (hpm : pm = 4002#32 ∨ pm = 4066#32) :
    let widx := pm + ((eid &&& 2047#32) >>> 5#32)
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  rcases hpm with rfl | rfl <;> grind

private theorem arena_widx_lt_swap {scr : List (BitVec 32)} {base cnt mc2 k j : Nat}
    (hw : ∀ q < cnt, (scr[base + q]?.getD 0#32).toNat < mc2)
    (hk : k < cnt) (hj : j < cnt) (hle : base + cnt ≤ scr.length) :
    let scr' := (scr.set (base + k) (scr[base + j]?.getD 0#32)).set
      (base + j) (scr[base + k]?.getD 0#32)
    ∀ q < cnt, (scr'[base + q]?.getD 0#32).toNat < mc2 := by
  intro scr' q hq
  dsimp only [scr']
  by_cases hqj : base + j = base + q
  · have hq_eq : q = j := by omega
    rw [← hqj, List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
    exact hw k hk
  · rw [List.getElem?_set_ne hqj]
    by_cases hqk : base + k = base + q
    · have hq_eq : q = k := by omega
      rw [← hqk, List.getElem?_set_self (by omega), Option.getD_some]
      exact hw j hj
    · rw [List.getElem?_set_ne hqk]
      exact hw q hq

/-! ## 1. C0 Expression Abbreviations -/

public abbrev shrinkWShuffleSwapExpr (hp scrPtr : BitVec 64)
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

public abbrev shrinkWShuffleRelinkExpr (scrPtr : BitVec 64)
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

public abbrev shrinkWShuffleExpr (hp scrPtr : BitVec 64)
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

public abbrev shrinkTailCoreScanExpr (scrPtr : BitVec 64)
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

public abbrev shrinkTailExpr (hp : BitVec 64) (tick_lim : BitVec 32) (scrPtr : BitVec 64)
    (nunits o_units o_cl_meta o_cl_aux : BitVec 32) : Expr Val Cont [Ty.bool] :=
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
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
  · intro L hL
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr_in, Nat.zero_le _, hok_in, hmv_in, hsok_in.2.2.2.2,
        rfl, rfl, hsok_in, hw_in, hm_in⟩
  · rintro L k m1 ⟨scr1, hk_le, hok1, hmv1, hac1, hnc1, honc1, hs1, hw1, hm1⟩ ih
    rw [Blocks.get_here]
    have hfit1 := fidK6BufOk_fit hok1
    have hlt1 := fidK6BufOk_len_lt hok1
    rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < cnt.toNat := by assumption
          refine wp_call_of_spec _ _ (hRand (hp, k, ()) m1 _ X ?_)
          refine ⟨h, scr1, R, by unfold fidK6Base; omega, by framecalc,
            fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩
          have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
          have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
          have hw2 : ∀ q < cnt.toNat,
              (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
            intro q hq
            have hp2 := hpres2 (4224 + 47 * mv.toNat + dst_off.toNat + q) (by omega)
              (Or.inr (by unfold fkhGenHi; omega))
            rw [hp2]; exact hw1 q hq
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
          refine wp_join0
            (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
              scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
              scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
              ShrinkInv scr0 scr3 mv acap ∧
              (∀ q < cnt.toNat,
                (scr3[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3) ?_ ?_
          · intro _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => change cnt.toNat - (k + 1#32).toNat < _; rw [hk1]; omega
              · ftactic =>
                  exact ⟨scr3, by change (k + 1#32).toNat ≤ _; rw [hk1]; omega,
                    hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩
          · intro Js_5 hJs5
            have hrj_le : rj.toNat ≤ k.toNat := by
              by_cases hkz : k = 0#32
              · have := hrj0 hkz; subst hkz; rw [this]; exact Nat.le_refl 0
              · exact Nat.le_of_lt (hrj_lt (Nat.pos_of_ne_zero (fun h =>
                  hkz (BitVec.eq_of_toNat_eq h))))
            have hfit2 := fidK6BufOk_fit hb2.1
            have hlt2 := fidK6BufOk_len_lt hb2.1
            rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
            have ha_k : (o_arena + dst_off + k).toNat =
                4224 + 47 * mv.toNat + dst_off.toNat + k.toNat :=
              off_add2_eq ho_ar (by omega)
            have ha_j : (o_arena + dst_off + rj).toNat =
                4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat :=
              off_add2_eq ho_ar (by omega)
            have hi_k : (BitVec.setWidth 64 (o_arena + dst_off + k) * 4#64).toNat / 4 =
                4224 + 47 * mv.toNat + dst_off.toNat + k.toNat := by
              rw [shrink_idx_div4 _ (by rw [ha_k]; omega), ha_k]
            have hi_j : (BitVec.setWidth 64 (o_arena + dst_off + rj) * 4#64).toNat / 4 =
                4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat := by
              rw [shrink_idx_div4 _ (by rw [ha_j]; omega), ha_j]
            have hl_k2 : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr2.length := by omega
            have hl_j2 : 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat < scr2.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrj_nv : rj.toNat < k.toNat := by
                    by_cases hkz : k = 0#32
                    · have := hrj0 hkz; grind
                    · exact hrj_lt (Nat.pos_of_ne_zero (fun h => hkz (BitVec.eq_of_toNat_eq h)))
                  have hvk : scr2[(o_arena + dst_off + k).toNat] =
                      scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32 :=
                    scr_getElem_eq ha_k hl_k2
                  have hvj : scr2[(o_arena + dst_off + rj).toNat] =
                      scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]?.getD 0#32 :=
                    scr_getElem_eq ha_j hl_j2
                  subst_vars
                  have hb3a := shrink_bufOk_set_outside
                    (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
                    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]?.getD 0#32)
                    hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (by omega)))
                  have hb3b := shrink_bufOk_set_outside
                    (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
                    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32)
                    hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (by omega)))
                  have hs3a := shrinkInv_k_ge
                    (idx := 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
                    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]?.getD 0#32)
                    hs2 (by omega) (by omega)
                  have hs3b := shrinkInv_k_ge
                    (idx := 4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
                    (v := scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32)
                    hs3a (by rw [List.length_set]; omega) (by omega)
                  have hw3 : ∀ q < cnt.toNat,
                      (((scr2.set (4224 + 47 * mv.toNat + dst_off.toNat + k.toNat)
                          (scr2[4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat]?.getD 0#32)).set
                          (4224 + 47 * mv.toNat + dst_off.toNat + rj.toNat)
                          (scr2[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32))[
                          4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat <
                            8 * mv.toNat :=
                    by simpa only [Nat.add_assoc] using
                      arena_widx_lt_swap (base := 4224 + 47 * mv.toNat + dst_off.toNat)
                        (by simpa only [Nat.add_assoc] using hw2) hk_lt
                        (Nat.lt_trans hrj_nv hk_lt) (by omega)
                  exact ⟨_, hb3b.1, hb3b.2.1,
                    by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
                    by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1],
                    by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1], hs3b, hw3,
                    by apply mem_swap_congr
                       · assumption
                       · exact ha_k
                       · exact hvj
                       · exact ha_j
                       · exact hvk⟩
              · ftactic =>
                  exact ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
                    by rw [hb2.2.2.2.1, hnc1], by rw [hb2.2.2.2.2, honc1], hs2, hw2, hm2⟩
      · ftactic => exact hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hs1 hw1 hm1

private theorem shrink_wshuffle_relink_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv acap lit dst_off o_whead o_wnext o_wtail o_arena cnt : BitVec 32}
    {Js_3 : Cont []}
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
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
  have ha_f : (o_arena + dst_off).toNat = 4224 + 47 * mv.toNat + dst_off.toNat :=
    off_add_eq ho_ar (by omega)
  have hi_f : (BitVec.setWidth 64 (o_arena + dst_off) * 4#64).toNat / 4 =
      4224 + 47 * mv.toNat + dst_off.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_f]; omega), ha_f]
  have ha_wh : (o_whead + lit).toNat = 4224 + 11 * mv.toNat + lit.toNat :=
    off_add_eq ho_wh (by omega)
  have hi_wh : (BitVec.setWidth 64 (o_whead + lit) * 4#64).toNat / 4 =
      4224 + 11 * mv.toNat + lit.toNat := by
    rw [shrink_idx_div4 _ (by rw [ha_wh]; omega), ha_wh]
  have hl_f : 4224 + 47 * mv.toNat + dst_off.toNat < scr_in.length := by omega
  have hl_wh : 4224 + 11 * mv.toNat + lit.toNat < scr_in.length := by omega
  have hfw0 : scr_in[(o_arena + dst_off).toNat] =
      scr_in[4224 + 47 * mv.toNat + dst_off.toNat]?.getD 0#32 :=
    scr_getElem_eq ha_f hl_f
  have hfw_lt : (scr_in[4224 + 47 * mv.toNat + dst_off.toNat]?.getD 0#32).toNat < 8 * mv.toNat :=
    by simpa only [Nat.add_zero] using hw_in 0 (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      subst_vars
      have hb0 := shrink_bufOk_set_outside (idx := 4224 + 11 * mv.toNat + lit.toNat)
        (v := scr_in[4224 + 47 * mv.toNat + dst_off.toNat]?.getD 0#32)
        hok_in hmv_in rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hs0 := shrinkInv_k_ge (idx := 4224 + 11 * mv.toNat + lit.toNat)
        (v := scr_in[4224 + 47 * mv.toNat + dst_off.toNat]?.getD 0#32)
        hsok_in (by omega) (by omega)
      have hw0 : ∀ q < cnt.toNat,
          ((scr_in.set (4224 + 11 * mv.toNat + lit.toNat)
              (scr_in[4224 + 47 * mv.toNat + dst_off.toNat]?.getD 0#32))[
            4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat := by
        intro q hq
        rw [List.getElem?_set_ne (by omega)]
        exact hw_in q hq
      refine wp_while_state (ts := [i32, i32])
        (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
        (fun st => cnt.toNat - st.1.toNat)
        (fun st m1 => ∃ scr1 : List (BitVec 32), 1 ≤ st.1.toNat ∧ st.1.toNat ≤ cnt.toNat ∧
          st.2.toNat < 8 * mv.toNat ∧
          FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
          scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
          ShrinkInv scr0 scr1 mv acap ∧
          (∀ q < cnt.toNat,
            (scr1[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat < 8 * mv.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
      · intro L hL
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hL (1#32, scr_in[(o_arena + dst_off).toNat]) _ ?_
            dsimp only
            exact ⟨_, Nat.le_refl 1,
              by change (1#32).toNat ≤ cnt.toNat; exact Nat.le_trans (by decide) hcnt,
              by rw [hfw0]; exact hfw_lt, hb0.1, hb0.2.1,
              by rw [hb0.2.2.1, hsok_in.2.2.2.2],
              hb0.2.2.2.1, hb0.2.2.2.2, hs0, hw0,
              by apply mem_set_congr
                 · assumption
                 · rfl
                 · exact ha_wh
                 · exact hfw0⟩
      · rintro L ⟨k, prev_w⟩ m1
          ⟨scr1, hk1_ge, hk1_le, hpw_lt, hok1, hmv1, hac1, hnc1, honc1, hs1, hw1, hm1⟩ ih
        dsimp only at hk1_ge hk1_le hpw_lt hw1 ih
        rw [Blocks.get_here]
        have hfit1 := fidK6BufOk_fit hok1
        have hlt1 := fidK6BufOk_len_lt hok1
        rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
        have ha_wn : (o_wnext + prev_w).toNat = 4224 + 13 * mv.toNat + prev_w.toNat :=
          off_add_eq ho_wn (by omega)
        have hi_wn : (BitVec.setWidth 64 (o_wnext + prev_w) * 4#64).toNat / 4 =
            4224 + 13 * mv.toNat + prev_w.toNat := by
          rw [shrink_idx_div4 _ (by rw [ha_wn]; omega), ha_wn]
        have hl_wn : 4224 + 13 * mv.toNat + prev_w.toNat < scr1.length := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < cnt.toNat := by assumption
              have ha_ac : (o_arena + dst_off + k).toNat =
                  4224 + 47 * mv.toNat + dst_off.toNat + k.toNat :=
                off_add2_eq ho_ar (by omega)
              have hi_ac : (BitVec.setWidth 64 (o_arena + dst_off + k) * 4#64).toNat / 4 =
                  4224 + 47 * mv.toNat + dst_off.toNat + k.toNat := by
                rw [shrink_idx_div4 _ (by rw [ha_ac]; omega), ha_ac]
              have hl_ac : 4224 + 47 * mv.toNat + dst_off.toNat + k.toNat < scr1.length := by
                omega
              have hcw_eq : scr1[(o_arena + dst_off + k).toNat] =
                  scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32 :=
                scr_getElem_eq ha_ac hl_ac
              have hcw_lt : (scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD
                  0#32).toNat < 8 * mv.toNat := hw1 k.toNat hk_lt
              have hk1 : (k + 1#32).toNat = k.toNat + 1 := by grind
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  have hb2 := shrink_bufOk_set_outside
                    (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
                    (v := scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32)
                    hok1 hmv1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                  have hs2 := shrinkInv_k_ge
                    (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
                    (v := scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32)
                    hs1 (by omega) (by omega)
                  have hw2 : ∀ q < cnt.toNat,
                      ((scr1.set (4224 + 13 * mv.toNat + prev_w.toNat)
                          (scr1[4224 + 47 * mv.toNat + dst_off.toNat + k.toNat]?.getD 0#32))[
                        4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat <
                          8 * mv.toNat := by
                    intro q hq
                    rw [List.getElem?_set_ne (by omega)]
                    exact hw1 q hq
                  refine ih (k + 1#32, scr1[(o_arena + dst_off + k).toNat]) _
                    (by change cnt.toNat - (k + 1#32).toNat < cnt.toNat - k.toNat; rw [hk1]; omega)
                    ?_
                  dsimp only
                  exact ⟨_, by change 1 ≤ (k + 1#32).toNat; rw [hk1]; omega,
                    by change (k + 1#32).toNat ≤ _; rw [hk1]; omega,
                    by rw [hcw_eq]; exact hcw_lt, hb2.1, hb2.2.1,
                    by rw [hb2.2.2.1, hac1], by rw [hb2.2.2.2.1, hnc1],
                    by rw [hb2.2.2.2.2, honc1], hs2, hw2,
                    by apply mem_set_congr
                       · assumption
                       · rfl
                       · exact ha_wn
                       · exact hcw_eq⟩
          · ftactic =>
              have ha_wt : (o_wtail + lit).toNat = 4224 + 45 * mv.toNat + lit.toNat :=
                off_add_eq ho_wt (by omega)
              have hi_wt : (BitVec.setWidth 64 (o_wtail + lit) * 4#64).toNat / 4 =
                  4224 + 45 * mv.toNat + lit.toNat := by
                rw [shrink_idx_div4 _ (by rw [ha_wt]; omega), ha_wt]
              have hl_wt : 4224 + 45 * mv.toNat + lit.toNat < scr1.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  have hb2 := shrink_bufOk_set_outside
                    (idx := 4224 + 13 * mv.toNat + prev_w.toNat) (v := 4294967295#32)
                    hok1 hmv1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                  have hb3 := shrink_bufOk_set_outside
                    (idx := 4224 + 45 * mv.toNat + lit.toNat) (v := prev_w)
                    hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (by omega)))
                  have hs2 := shrinkInv_k_ge (idx := 4224 + 13 * mv.toNat + prev_w.toNat)
                    (v := 4294967295#32) hs1 (by omega) (by omega)
                  have hs3 := shrinkInv_k_ge (idx := 4224 + 45 * mv.toNat + lit.toNat)
                    (v := prev_w) hs2 (by rw [List.length_set]; omega) (by omega)
                  exact hDone _ _ hb3.1 hb3.2.1
                    (by rw [hb3.2.2.1, hb2.2.2.1, hac1])
                    (by rw [hb3.2.2.2.1, hb2.2.2.2.1, hnc1])
                    (by rw [hb3.2.2.2.2, hb2.2.2.2.2, honc1])
                    hs3 (by apply mem_swap_congr
                            · assumption
                            · exact ha_wn
                            · rfl
                            · exact ha_wt
                            · rfl)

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
  have hnl : (nv <<< 1#32).toNat = 2 * nv.toNat := shrink_shl1_toNat (by omega)
  have hmc2 : (mc <<< 1#32).toNat = 8 * mv.toNat := by
    rw [shrink_shl1_toNat (by omega), hmc]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (fun lit : BitVec 32 => (lit, ()))
        (fun lit => 2 * nv.toNat - lit.toNat)
        (fun lit m1 => ∃ scr1 : List (BitVec 32), lit.toNat ≤ 2 * nv.toNat ∧
          FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
          scr1[fkhNc]? = scr_in[fkhNc]? ∧ scr1[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
          ShrinkInv scr0 scr1 mv acap ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
      · intro L hL
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨scr_in, Nat.zero_le _, hok_in, hmv_in, hsok_in.2.2.2.2,
            rfl, rfl, hsok_in, hm_in⟩
      · rintro L lit m1 ⟨scr1, hlit_le, hok1, hmv1, hac1, hnc1, honc1, hs1, hm1⟩ ih
        rw [Blocks.get_here]
        have hfit1 := fidK6BufOk_fit hok1
        have hlt1 := fidK6BufOk_len_lt hok1
        rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlit_lt_sh : lit.toNat < (nv <<< 1#32).toNat := by assumption
              have hlit_lt : lit.toNat < 2 * nv.toNat := by rw [hnl] at hlit_lt_sh; exact hlit_lt_sh
              have ha_wh : (o_whead + lit).toNat = 4224 + 11 * mv.toNat + lit.toNat :=
                off_add_eq ho_wh (by omega)
              have hi_wh : (BitVec.setWidth 64 (o_whead + lit) * 4#64).toNat / 4 =
                  4224 + 11 * mv.toNat + lit.toNat := by
                rw [shrink_idx_div4 _ (by rw [ha_wh]; omega), ha_wh]
              have hl_wh : 4224 + 11 * mv.toNat + lit.toNat < scr1.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state (ts := [i32, i32])
                    (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
                    (fun st => acap.toNat - (dst_off.toNat + st.2.toNat))
                    (fun st m2 => ∃ scr2 : List (BitVec 32),
                      dst_off.toNat + st.2.toNat ≤ acap.toNat ∧
                      FidK6BufOk scr2 ∧ scr2[fkhMaxV]? = some mv ∧ scr2[fkhAcap]? = some acap ∧
                      scr2[fkhNc]? = scr_in[fkhNc]? ∧ scr2[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
                      ShrinkInv scr0 scr2 mv acap ∧
                      (∀ q < st.2.toNat,
                        (scr2[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat <
                          8 * mv.toNat) ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2) ?_ ?_
                  · intro L1 hL1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hL1 (scr1[(o_whead + lit).toNat], 0#32) _ ?_
                        dsimp only
                        exact ⟨scr1, by change dst_off.toNat + (0#32).toNat ≤ acap.toNat; grind,
                          hok1, hmv1, hac1, hnc1, honc1, hs1,
                          fun q hq => absurd hq (Nat.not_lt_zero _), hm1⟩
                  · rintro L1 ⟨w, cnt⟩ m2
                      ⟨scr2, hdc_le, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩ ih2
                    dsimp only at hdc_le hw2 ih2
                    rw [Blocks.get_here]
                    have hfit2 := fidK6BufOk_fit hok2
                    have hlt2 := fidK6BufOk_len_lt hok2
                    rw [hmv2, hac2, Option.getD_some, Option.getD_some] at hfit2
                    refine wp_join0
                      (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
                        scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
                        scr3[fkhNc]? = scr_in[fkhNc]? ∧ scr3[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
                        ShrinkInv scr0 scr3 mv acap ∧
                        (∀ q < cnt.toNat,
                          (scr3[4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat <
                            8 * mv.toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3) ?_ ?_
                    · intro _ m3 ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hw3, hm3⟩
                      rw [Blocks.get_here]
                      refine wp_join0
                        (fun m4 => ∃ scr4 : List (BitVec 32), FidK6BufOk scr4 ∧
                          scr4[fkhMaxV]? = some mv ∧ scr4[fkhAcap]? = some acap ∧
                          scr4[fkhNc]? = scr_in[fkhNc]? ∧ scr4[fkhOrigNc]? = scr_in[fkhOrigNc]? ∧
                          ShrinkInv scr0 scr4 mv acap ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4) ?_ ?_
                      · intro _ m4 ⟨scr4, hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          all_goals ftactic =>
                            have hl1 : (lit + 1#32).toNat = lit.toNat + 1 := by grind
                            first
                            | exact ih (lit + 1#32) m4
                                (by change 2 * nv.toNat - (lit + 1#32).toNat < _; rw [hl1]; omega)
                                ⟨scr4, by change (lit + 1#32).toNat ≤ _; rw [hl1]; omega,
                                  hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩
                            | (change 2 * nv.toNat - (lit + 1#32).toNat < _; rw [hl1]; omega)
                            | exact ⟨scr4, by change (lit + 1#32).toNat ≤ _; rw [hl1]; omega,
                                hok4, hmv4, hac4, hnc4, honc4, hs4, hm4⟩
                      · intro Js_3 hJs3
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hcnt_gt1 : 1 < cnt.toNat := by assumption
                              exact shrink_wshuffle_swap_wp hRand hmv_lo hmv_hi ho_ar hdc_le
                                hok3 hmv3 hs3 hw3 hm3
                                (fun scr4 m4 hok4 hmv4 hac4 hnc4 honc4 hs4 hw4 hm4 =>
                                  shrink_wshuffle_relink_wp hmv_lo hmv_hi
                                    (by change lit.toNat < 2 * mv.toNat; omega) hcnt_gt1
                                    hdc_le ho_wh ho_wn ho_wt ho_ar hok4 hmv4 hs4 hw4 hm4
                                    (fun scr5 m5 hok5 hmv5 hac5 hnc5 honc5 hs5 hm5 =>
                                      hJs3 m5 ⟨scr5, hok5, hmv5, hac5,
                                        hnc5.trans hnc4 |>.trans hnc3,
                                        honc5.trans honc4 |>.trans honc3, hs5, hm5⟩))
                          · ftactic => exact ⟨scr3, hok3, hmv3, hac3, hnc3, honc3, hs3, hm3⟩
                    · intro Js_2 hJs2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hw_lt : w.toNat < (mc <<< 1#32).toNat := by assumption
                            have hw_mv : w.toNat < 8 * mv.toNat := by
                              rw [hmc2] at hw_lt; exact hw_lt
                            have hdc_lt : (dst_off + cnt).toNat < acap.toNat := by assumption
                            have hdc_sum : dst_off.toNat + cnt.toNat < acap.toNat := by grind
                            have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := by grind
                            have ha_ac : (o_arena + dst_off + cnt).toNat =
                                4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat :=
                              off_add2_eq ho_ar (by omega)
                            have hi_ac :
                                (BitVec.setWidth 64 (o_arena + dst_off + cnt) * 4#64).toNat / 4 =
                                4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat := by
                              rw [shrink_idx_div4 _ (by rw [ha_ac]; omega), ha_ac]
                            have hl_ac : 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat <
                                scr2.length := by omega
                            have ha_wn : (o_wnext + w).toNat =
                                4224 + 13 * mv.toNat + w.toNat :=
                              off_add_eq ho_wn (by omega)
                            have hi_wn : (BitVec.setWidth 64 (o_wnext + w) * 4#64).toNat / 4 =
                                4224 + 13 * mv.toNat + w.toNat := by
                              rw [shrink_idx_div4 _ (by rw [ha_wn]; omega), ha_wn]
                            have hl_wn : 4224 + 13 * mv.toNat + w.toNat < scr2.length := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ih2 (_, cnt + 1#32) _
                                  (by change acap.toNat - (dst_off.toNat + (cnt + 1#32).toNat) <
                                        acap.toNat - (dst_off.toNat + cnt.toNat)
                                      rw [hcnt1]; omega)
                                  ?_
                                dsimp only
                                subst_vars
                                have hb3 := shrink_bufOk_set_outside
                                  (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) (v := w)
                                  hok2 hmv2 rfl (Or.inr (Or.inr (by omega)))
                                have hs3 := shrinkInv_k_ge
                                  (idx := 4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) (v := w)
                                  hs2 (by omega) (by omega)
                                have hw3 : ∀ q < (cnt + 1#32).toNat,
                                    ((scr2.set
                                      (4224 + 47 * mv.toNat + dst_off.toNat + cnt.toNat) w)[
                                      4224 + 47 * mv.toNat + dst_off.toNat + q]?.getD 0#32).toNat <
                                      8 * mv.toNat := by
                                  rw [hcnt1]; intro q hq
                                  by_cases hqc : q = cnt.toNat
                                  · subst hqc
                                    rw [List.getElem?_set_self (by omega), Option.getD_some]
                                    exact hw_mv
                                  · rw [List.getElem?_set_ne (by omega)]
                                    exact hw2 q (by omega)
                                exact ⟨_, by rw [hcnt1]; omega,
                                  hb3.1, hb3.2.1,
                                  by rw [hb3.2.2.1, hac2], by rw [hb3.2.2.2.1, hnc2],
                                  by rw [hb3.2.2.2.2, honc2], hs3, hw3,
                                  by apply mem_set_congr
                                     · assumption
                                     · rfl
                                     · exact ha_ac
                                     · rfl⟩
                        · ftactic =>
                            exact ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩
                        · ftactic =>
                            exact ⟨scr2, hok2, hmv2, hac2, hnc2, honc2, hs2, hw2, hm2⟩
          · ftactic => exact hCont scr1 m1 hok1 hmv1 hac1 hnc1 honc1 hs1 hm1

/-! ## 3. Tail Phase WP (`shrink_tail_wp`) -/

private theorem shrink_tail_core_scan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : FullHdr} {scr0 scr_in : List (BitVec 32)} {R : Mem 64 → Prop} {m_in : Mem 64}
    {hp : BitVec 64} {mv onc o_cl_meta o_cl_aux : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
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
  refine wp_while_state (fun z : BitVec 32 × Unit => (z.1, ())) (fun z => 128 - z.1.toNat)
    (fun z m1 => ∃ scr1 : List (BitVec 32), z.1.toNat ≤ 128 ∧ scr1.length = scr_in.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr0[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhGenLo → scr1[i]? = scr0[i]?) ∧
      scr1[fkhOrigNc]? = some onc ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
  · intro Lz hLz
    sym =>
      fsteps_nogrp
      ftactic => exact hLz (0#32, ()) m_in ⟨scr_in, Nat.zero_le _, rfl,
        hpre_lo, hpre_hi, honc_in, hm_in⟩
  · rintro Lz ⟨z, ⟨⟩⟩ m1 ⟨scr1, hz_le, hl1, hlo1, hhi1, honc1, hm1⟩ ihz
    dsimp only at hz_le ihz
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hz_lt : z.toNat < 128 := by assumption
          have hz1 : (z + 1#32).toNat = z.toNat + 1 := by grind
          have ha_z : (4002#32 + z).toNat = 4002 + z.toNat := by grind
          have hi_z : (BitVec.setWidth 64 (4002#32 + z) * 4#64).toNat / 4 = 4002 + z.toNat := by
            rw [shrink_idx_div4 _ (by rw [ha_z]; omega), ha_z]
          have hl_z : 4002 + z.toNat < scr1.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ihz (z + 1#32, ()) _
                (by change 128 - (z + 1#32).toNat < 128 - z.toNat; rw [hz1]; omega) ?_
              dsimp only
              subst_vars
              exact ⟨scr1.set (4002 + z.toNat) 0#32,
                by change (z + 1#32).toNat ≤ 128; rw [hz1]; omega,
                by rw [List.length_set, hl1],
                fun i hi => by
                  rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo1 i hi],
                fun i hi1 hi2 => by
                  rw [List.getElem?_set_ne (by omega), hhi1 i hi1 hi2],
                by rw [List.getElem?_set_ne (by unfold fkhOrigNc; omega)]; exact honc1,
                by apply mem_set_congr
                   · assumption
                   · rfl
                   · exact ha_z
                   · rfl⟩
      · ftactic =>
          have hl_4194 : 4194 < scr1.length := by omega
          have honc1_val : scr1[4194] = onc := by
            have hg : scr1[4194]? = some onc := honc1
            rw [List.getElem?_eq_getElem hl_4194] at hg
            exact Option.some.inj hg
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [honc1_val]
              refine wp_while_state (ts := [i32, Ty.bool])
                (fun st : BitVec 32 × Bool => (st.1, st.2, ()))
                (fun st => onc.toNat - st.1.toNat)
                (fun st m2 => ∃ scr2 : List (BitVec 32), st.1.toNat ≤ onc.toNat ∧
                  scr2.length = scr_in.length ∧
                  (∀ i < m8PosMask, scr2[i]? = scr0[i]?) ∧
                  (∀ i, 4132 ≤ i → i < fkhGenLo → scr2[i]? = scr0[i]?) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆ R) m2) ?_ ?_
              · intro Li hLi
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine hLi (0#32, false) _ ?_
                    dsimp only
                    exact ⟨scr1, Nat.zero_le _, hl1, hlo1, hhi1, hm1⟩
              · rintro Li ⟨i, any⟩ m2 ⟨scr2, hi_le, hl2, hlo2, hhi2, hm2⟩ ihi
                dsimp only at hi_le ihi
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hi_lt : i.toNat < onc.toNat := by assumption
                      have ha_m : (o_cl_meta + i).toNat = 4224 + 33 * mv.toNat + i.toNat :=
                        off_add_eq ho_meta (by omega)
                      have hi_m : (BitVec.setWidth 64 (o_cl_meta + i) * 4#64).toNat / 4 =
                          4224 + 33 * mv.toNat + i.toNat := by
                        rw [shrink_idx_div4 _ (by rw [ha_m]; omega), ha_m]
                      have hl_m : 4224 + 33 * mv.toNat + i.toNat < scr2.length := by omega
                      have hi1 : (i + 1#32).toNat = i.toNat + 1 := by grind
                      refine wp_join_group (ts := [Ty.bool])
                        (fun _ m3 => ∃ scr3 : List (BitVec 32), scr3.length = scr_in.length ∧
                          (∀ i < m8PosMask, scr3[i]? = scr0[i]?) ∧
                          (∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]?) ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
                        (fun _ pn m3 ⟨scr3, hl3, hlo3, hhi3, hm3⟩ => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ihi (i + 1#32, pn.fst) _
                                (by change onc.toNat - (i + 1#32).toNat < onc.toNat - i.toNat
                                    rw [hi1]; omega) ?_
                              dsimp only
                              exact ⟨scr3, by change (i + 1#32).toNat ≤ _; rw [hi1]; omega,
                                hl3, hlo3, hhi3, hm3⟩)
                        (fun Js_step hJstep => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have ha_a : (o_cl_aux + i).toNat =
                                    4224 + 37 * mv.toNat + i.toNat :=
                                  off_add_eq ho_aux (by omega)
                                have hi_a : (BitVec.setWidth 64 (o_cl_aux + i) * 4#64).toNat / 4 =
                                    4224 + 37 * mv.toNat + i.toNat := by
                                  rw [shrink_idx_div4 _ (by rw [ha_a]; omega), ha_a]
                                have hl_a : 4224 + 37 * mv.toNat + i.toNat < scr2.length := by omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group (ts := [i32])
                                      (fun pm m3 => (pm.fst = 4002#32 ∨ pm.fst = 4066#32) ∧ m3 = m2)
                                      (fun _ pm m3 ⟨hpm, hm3⟩ => by
                                        subst hm3; rw [Blocks.get_here]
                                        obtain ⟨hw_lo, hw_hi⟩ :=
                                          widx_lt_of_mask (eid := scr2[(o_cl_aux + i).toNat]) hpm
                                        have hi_w : (BitVec.setWidth 64 (pm.fst +
                                            ((scr2[(o_cl_aux + i).toNat] &&& 2047#32) >>>
                                              5#32)) * 4#64).toNat / 4 =
                                            (pm.fst + ((scr2[(o_cl_aux + i).toNat] &&& 2047#32) >>>
                                              5#32)).toNat :=
                                          shrink_idx_div4 _ (by omega)
                                        have hl_w : (pm.fst +
                                            ((scr2[(o_cl_aux + i).toNat] &&& 2047#32) >>>
                                              5#32)).toNat < scr2.length := by omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            subst_vars
                                            first
                                            | exact hJstep (true, ()) _
                                                (tail_core_set_step (by assumption)
                                                  hl2 hlo2 hhi2 hw_lo hw_hi)
                                            | exact tail_core_set_step (by assumption)
                                                hl2 hlo2 hhi2 hw_lo hw_hi)
                                      (fun _ _ => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact ⟨Or.inl rfl, rfl⟩
                                          · ftactic => exact ⟨Or.inr rfl, rfl⟩)
                            · ftactic =>
                                first
                                | exact hJstep (any, ()) m2 ⟨scr2, hl2, hlo2, hhi2, hm2⟩
                                | exact ⟨scr2, hl2, hlo2, hhi2, hm2⟩)
                  · ftactic =>
                      refine wp_join0
                        (fun m3 => ∃ scr3 : List (BitVec 32), scr3.length = scr_in.length ∧
                          (∀ i < m8PosMask, scr3[i]? = scr0[i]?) ∧
                          (∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]?) ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3) ?_ ?_
                      · intro _ m3 ⟨scr3, hl3, hlo3, hhi3, hm3⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hRet any scr3 m3 (hl3.trans hlen0) hlo3 hhi3 hm3
                      · intro Js_done hJdone
                        have hl_4130 : 4130 < scr2.length := by omega
                        have hl_4131 : 4131 < scr2.length := by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              subst_vars
                              simp only [show (16520 / 4 : Nat) = 4130 from rfl,
                                show (16524 / 4 : Nat) = 4131 from rfl, sep_assoc] at *
                              first
                              | exact hJdone _ ⟨(scr2.set 4130 1#32).set 4131 1#32,
                                  by simp only [List.length_set, hl2],
                                  fun i' hi' => by
                                    rw [List.getElem?_set_ne (by unfold m8PosMask at hi'; omega),
                                      List.getElem?_set_ne (by unfold m8PosMask at hi'; omega),
                                      hlo2 i' hi'],
                                  fun i' hi1' hi2' => by
                                    rw [List.getElem?_set_ne (by omega),
                                      List.getElem?_set_ne (by omega), hhi2 i' hi1' hi2'],
                                  by assumption⟩
                              | exact ⟨(scr2.set 4130 1#32).set 4131 1#32,
                                  by simp only [List.length_set, hl2],
                                  fun i' hi' => by
                                    rw [List.getElem?_set_ne (by unfold m8PosMask at hi'; omega),
                                      List.getElem?_set_ne (by unfold m8PosMask at hi'; omega),
                                      hlo2 i' hi'],
                                  fun i' hi1' hi2' => by
                                    rw [List.getElem?_set_ne (by omega),
                                      List.getElem?_set_ne (by omega), hhi2 i' hi1' hi2'],
                                  by assumption⟩
                          · ftactic =>
                              first
                              | exact hJdone m2 ⟨scr2, hl2, hlo2, hhi2, hm2⟩
                              | exact ⟨scr2, hl2, hlo2, hhi2, hm2⟩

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
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1) ?_ ?_
  · intro L hL
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr_in, Nat.zero_le _, hok_in, hmv_in, hsok_in.2.2.2.2,
        honc_in, hnc_in, hsok_in, hm_in⟩
  · rintro L ui m1 ⟨scr1, hui_le, hok1, hmv1, hac1, honc1, hnc1, hs1, hm1⟩ ih
    rw [Blocks.get_here]
    have hfit1 := fidK6BufOk_fit hok1
    have hlt1 := fidK6BufOk_len_lt hok1
    rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hui_lt : ui.toNat < nunits.toNat := by assumption
          refine wp_call_of_spec _ _ (hRand (hp, ui, ()) m1 _ X ?_)
          refine ⟨h, scr1, R, by unfold fidK6Base; omega, by framecalc,
            fun rj scr2 m2 hl2 hpres2 hrj0 hrj_lt hm2 => ?_⟩
          have hb2 := shrink_bufOk_of_pickRandom hok1 hmv1 hl2 hpres2
          have hs2 := shrinkInv_of_pickRandom hs1 hl2 hpres2 (by rw [← hs1.1]; omega)
          have hui1 : (ui + 1#32).toNat = ui.toNat + 1 := by grind
          refine wp_join0
            (fun m3 => ∃ scr3 : List (BitVec 32), FidK6BufOk scr3 ∧
              scr3[fkhMaxV]? = some mv ∧ scr3[fkhAcap]? = some acap ∧
              scr3[fkhOrigNc]? = some onc ∧ scr3[fkhNc]? = some onc ∧
              ShrinkInv scr0 scr3 mv acap ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr3 ⋆ R) m3) ?_ ?_
          · intro _ m3 ⟨scr3, hok3, hmv3, hac3, honc3, hnc3, hs3, hm3⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => change nunits.toNat - (ui + 1#32).toNat < _; rw [hui1]; omega
              · ftactic => exact ⟨scr3, by change (ui + 1#32).toNat ≤ _; rw [hui1]; omega,
                  hok3, hmv3, hac3, honc3, hnc3, hs3, hm3⟩
          · intro Js_1 hJs1
            have hrj_le : rj.toNat ≤ ui.toNat := by
              by_cases huiz : ui = 0#32
              · have := hrj0 huiz; subst huiz; rw [this]; exact Nat.le_refl 0
              · exact Nat.le_of_lt (hrj_lt (Nat.pos_of_ne_zero (fun h =>
                  huiz (BitVec.eq_of_toNat_eq h))))
            have hfit2 := fidK6BufOk_fit hb2.1
            have hlt2 := fidK6BufOk_len_lt hb2.1
            rw [hb2.2.1, hb2.2.2.1, hac1, Option.getD_some, Option.getD_some] at hfit2
            have ha_u : (o_units + ui).toNat = 4224 + 41 * mv.toNat + ui.toNat :=
              off_add_eq ho_units (by omega)
            have ha_j : (o_units + rj).toNat = 4224 + 41 * mv.toNat + rj.toNat :=
              off_add_eq ho_units (by omega)
            have hi_u : (BitVec.setWidth 64 (o_units + ui) * 4#64).toNat / 4 =
                4224 + 41 * mv.toNat + ui.toNat := by
              rw [shrink_idx_div4 _ (by rw [ha_u]; omega), ha_u]
            have hi_j : (BitVec.setWidth 64 (o_units + rj) * 4#64).toNat / 4 =
                4224 + 41 * mv.toNat + rj.toNat := by
              rw [shrink_idx_div4 _ (by rw [ha_j]; omega), ha_j]
            have hl_u2 : 4224 + 41 * mv.toNat + ui.toNat < scr2.length := by omega
            have hl_j2 : 4224 + 41 * mv.toNat + rj.toNat < scr2.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrj_ui : rj.toNat < ui.toNat := by
                    by_cases huiz : ui = 0#32
                    · have := hrj0 huiz; grind
                    · exact hrj_lt (Nat.pos_of_ne_zero (fun h => huiz (BitVec.eq_of_toNat_eq h)))
                  have hvu : scr2[(o_units + ui).toNat] =
                      scr2[4224 + 41 * mv.toNat + ui.toNat]?.getD 0#32 :=
                    scr_getElem_eq ha_u hl_u2
                  have hvj : scr2[(o_units + rj).toNat] =
                      scr2[4224 + 41 * mv.toNat + rj.toNat]?.getD 0#32 :=
                    scr_getElem_eq ha_j hl_j2
                  subst_vars
                  have hb3a := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + ui.toNat)
                    (v := scr2[4224 + 41 * mv.toNat + rj.toNat]?.getD 0#32)
                    hb2.1 hb2.2.1 rfl (Or.inr (Or.inr (by omega)))
                  have hb3b := shrink_bufOk_set_outside (idx := 4224 + 41 * mv.toNat + rj.toNat)
                    (v := scr2[4224 + 41 * mv.toNat + ui.toNat]?.getD 0#32)
                    hb3a.1 hb3a.2.1 rfl (Or.inr (Or.inr (by omega)))
                  have hs3a := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + ui.toNat)
                    (v := scr2[4224 + 41 * mv.toNat + rj.toNat]?.getD 0#32)
                    hs2 (by omega) (by omega)
                  have hs3b := shrinkInv_k_ge (idx := 4224 + 41 * mv.toNat + rj.toNat)
                    (v := scr2[4224 + 41 * mv.toNat + ui.toNat]?.getD 0#32)
                    hs3a (by rw [List.length_set]; omega) (by omega)
                  exact ⟨_, hb3b.1, hb3b.2.1,
                    by rw [hb3b.2.2.1, hb3a.2.2.1, hb2.2.2.1, hac1],
                    by rw [hb3b.2.2.2.2, hb3a.2.2.2.2, hb2.2.2.2.2, honc1],
                    by rw [hb3b.2.2.2.1, hb3a.2.2.2.1, hb2.2.2.2.1, hnc1],
                    hs3b, by apply mem_swap_congr
                             · assumption
                             · exact ha_u
                             · exact hvj
                             · exact ha_j
                             · exact hvu⟩
              · ftactic =>
                  exact ⟨scr2, hb2.1, hb2.2.1, by rw [hb2.2.2.1, hac1],
                    by rw [hb2.2.2.2.2, honc1], by rw [hb2.2.2.2.1, hnc1], hs2, hm2⟩
      · ftactic =>
          refine wp_call_of_spec _ _ (hSolve (hp, tick_lim, ()) m1 _ X ?_)
          refine ⟨h, scr1, R, hok1, by rw [honc1, hnc1]; exact Nat.le_refl _,
            by framecalc, fun sr scr2 fuel' m2 => ?_⟩
          dsimp only
          intro hok2 hl2 hpre2 honc2 hmv2 _ _ _ hfuel hm2
          have hlo2 : ∀ i < m8PosMask, scr2[i]? = scr0[i]? := fun i hi => by
            rw [hpre2 i (by unfold m8PosMask at hi; unfold fidK6Base; omega), hs1.2.1 i hi]
          have hhi2 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr2[i]? = scr0[i]? := fun i hi1 hi2 => by
            rw [hpre2 i (by unfold fkhGenLo at hi2; unfold fidK6Base; omega),
              hs1.2.2.1 i hi1 hi2]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hSpec false fuel' scr2 m2 (hl2.trans hs1.1) hfuel hlo2 hhi2
                  (by simpa only [sep_assoc] using hm2)
            · ftactic =>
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
                have hhi3 : ∀ i, 4132 ≤ i → i < fkhGenLo → scr3[i]? = scr0[i]? :=
                  fun i hi1 hi2 => by
                    rw [hp3_lo i (by unfold fkhGenLo at hi2; omega), hhi2 i hi1 hi2]
                exact shrink_tail_core_scan_wp (h := h.set_fuel fuel') hmv_lo hmv_hi honc ho_meta
                  ho_aux
                  hok3 hmv3 honc3 hlo3 hhi3 (hl3.trans (hl2.trans hs1.1))
                  (by simpa only [sep_assoc] using hm3)
                  (fun ok scr4 m4 hl4 hlo4 hhi4 hm4 =>
                    hSpec ok fuel' scr4 m4 hl4 hfuel hlo4 hhi4 hm4)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
