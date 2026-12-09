/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcExtractInit
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Watch/Solve/Core Helpers for `kissat_def_kitten_extract_and_solve`
(`Proofs.Definition.FcExtractSolve`)

Witness-free FrameCalc WP proofs for the post-initialization solve/core/bitmap phases and the
combined post-loop driver of `kissat_def_kitten_extract_and_solve`:
1. `fc_core_bitmap_wp`: clears bitmap (`4002..4129`), marks core clauses, sets `4130..4131`.
2. `fc_watch_solve_wp`: watch loop + `solve` + `core` + `fc_core_bitmap_wp`.
3. `fc_init_solve_wp`: full post-loop driver over `ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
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

/-! ## 1. C0 Expression Abbreviations -/

public abbrev fcCoreBitmapExpr (scrPtr : BitVec 64) (o_cl_meta o_cl_aux : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group (fun Js_1 : Tup Cont [[i32]] => Blocks.cons (fun pz : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pz.fst, Arg.imm 128, ())) fun p_3 =>
    Expr.jnz (Arg.var p_3.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4002, Arg.var pz.fst, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_4.fst, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_6.fst, ())) fun p_7 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_7.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pz.fst, Arg.imm 1, ())) fun p_8 =>
        Expr.jump Js_1.fst (Arg.var p_8.fst, ())))
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4194, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_5.fst, ())) fun p_6 =>
      Expr.load i32 (Arg.var p_6.fst) fun onc =>
      Expr.group (fun Js_2 : Tup Cont [[i32, Ty.bool]] =>
        Blocks.cons (fun pc : Tup Val [i32, Ty.bool] =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var pc.fst, Arg.var onc, ()))
            fun p_7 =>
          Expr.jnz (Arg.var p_7.fst)
            (Expr.group (fun _ : Tup Cont [[Ty.bool]] =>
              Blocks.cons (fun pn : Tup Val [Ty.bool] =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pc.fst, Arg.imm 1, ())) fun p_8 =>
                Expr.jump Js_2.fst (Arg.var p_8.fst, Arg.var pn.fst, ())) Blocks.nil)
              fun Js_3 =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var pc.fst, ())) fun p_8 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_8.fst, ())) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_9.fst, Arg.imm 4, ())) fun p_10 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_10.fst, ())) fun p_11 =>
            Expr.load i32 (Arg.var p_11.fst) fun cm =>
            Expr.let_ (Op.mk (OpCode.and i32) (Arg.var cm, Arg.imm 2147483648, ())) fun p_12 =>
            Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p_12.fst, Arg.imm 0, ()))
              fun p_13 =>
            Expr.jnz (Arg.var p_13.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var pc.fst, ()))
                fun p_14 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_14.fst, ())) fun p_15 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_15.fst, Arg.imm 4, ())) fun p_16 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_16.fst, ()))
                fun p_17 =>
              Expr.load i32 (Arg.var p_17.fst) fun raw =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var raw, Arg.imm 2047, ())) fun eid =>
              Expr.group (fun _ : Tup Cont [[i32]] => Blocks.cons (fun pm =>
                Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var eid.fst, Arg.imm 5, ())) fun p_18 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var pm.fst, Arg.var p_18.fst, ()))
                  fun p_19 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_19.fst, ())) fun p_20 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 4, ())) fun p_21 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_21.fst, ()))
                  fun p_22 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_19.fst, ())) fun p_23 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_23.fst, Arg.imm 4, ())) fun p_24 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_24.fst, ()))
                  fun p_25 =>
                Expr.load i32 (Arg.var p_25.fst) fun cur =>
                Expr.let_ (Op.mk (OpCode.and i32) (Arg.var eid.fst, Arg.imm 31, ())) fun p_26 =>
                Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p_26.fst, ())) fun p_27 =>
                Expr.let_ (Op.mk (OpCode.or i32) (Arg.var cur, Arg.var p_27.fst, ())) fun p_28 =>
                Expr.store (Arg.var p_28.fst) (Arg.var p_22.fst)
                  (Expr.jump Js_3.fst (Arg.imm true, ()))) Blocks.nil)
              fun Js_4 =>
              Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var raw, Arg.imm 11, ())) fun p_18 =>
              Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_18.fst, Arg.imm 0, ()))
                fun p_19 =>
              Expr.jnz (Arg.var p_19.fst)
                (Expr.jump Js_4.fst (Arg.imm 4002, ()))
                (Expr.jump Js_4.fst (Arg.imm 4066, ())))
              (Expr.jump Js_3.fst (Arg.var pc.snd.fst, ())))
            (Expr.group (fun _ : Tup Cont [[]] =>
              Blocks.cons (fun _ =>
                Expr.group (fun _ : Tup Cont [[i64]] =>
                  Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                fun Js_ret =>
                Expr.jnz (Arg.var pc.snd.fst)
                  (Expr.jump Js_ret.fst (Arg.imm (t := i64) 1, ()))
                  (Expr.jump Js_ret.fst (Arg.imm (t := i64) 0, ()))) Blocks.nil)
              fun Js_3 =>
            Expr.jnz (Arg.var pc.snd.fst)
              (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4130, ())) fun p_8 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_9.fst, ())) fun p_10 =>
              Expr.store (t := i32) (Arg.imm 1) (Arg.var p_10.fst)
                (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 4131, ())) fun p_11 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_12.fst, ()))
                  fun p_13 =>
                Expr.store (t := i32) (Arg.imm 1) (Arg.var p_13.fst)
                  (Expr.jump Js_3.fst ())))
              (Expr.jump Js_3.fst ()))) Blocks.nil)
        fun Js_2 => Expr.jump Js_2.fst (Arg.imm 0, Arg.imm false, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())

public abbrev fcWatchSolveExpr (hp scrPtr : BitVec 64)
    (nc tick_lim o_cl_off o_cl_meta o_cl_aux o_arena : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.group (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p : Tup Val [i32] =>
    Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var nc, ())) fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var p.fst, ())) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_2.fst, ())) fun p_3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_4.fst, ())) fun p_5 =>
      Expr.load i32 (Arg.var p_5.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.imm 65535, ())) fun p_6 =>
      Expr.group (fun _ : Tup Cont [[]] => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p_7 =>
        Expr.jump Js.fst (Arg.var p_7.fst, ())) Blocks.nil) fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var p_6.fst, Arg.imm 2, ()))
        fun p_7 =>
      Expr.jnz (Arg.var p_7.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var p.fst, ())) fun p_8 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_8.fst, ())) fun p_9 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_9.fst, Arg.imm 4, ())) fun p_10 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_10.fst, ())) fun p_11 =>
        Expr.load i32 (Arg.var p_11.fst) fun ld_1 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var ld_1, ())) fun p_12 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_12.fst, ())) fun p_13 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_13.fst, Arg.imm 4, ())) fun p_14 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_14.fst, ())) fun p_15 =>
        Expr.load i32 (Arg.var p_15.fst) fun ld_2 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var ld_1, ())) fun p_16 =>
        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_16.fst, Arg.imm 1, ())) fun p_17 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_17.fst, ())) fun p_18 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_18.fst, Arg.imm 4, ())) fun p_19 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_19.fst, ())) fun p_20 =>
        Expr.load i32 (Arg.var p_20.fst) fun ld_3 =>
        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch"
          (Arg.var hp, Arg.var p.fst, Arg.var ld_2, Arg.var ld_3, Arg.var p_6.fst, ())
          fun _ : Tup Val [] => Expr.jump Js_1.fst ())
        (Expr.jump Js_1.fst ()))
      (Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_def_kitten_solve"
        (Arg.var hp, Arg.var tick_lim, ()) fun ret : Tup Val [i64] =>
      Expr.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (Arg.var ret.fst, Arg.imm 20, ()))
        fun p_2 =>
      Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
        (Expr.call (as := [i64]) (bs := []) "kissat_def_kitten_core" (Arg.var hp, ())
          fun _ : Tup Val [] => fcCoreBitmapExpr scrPtr o_cl_meta o_cl_aux))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-! ## 2. Core Bitmap & Watch/Solve WP Lemmas -/

private theorem fc_mask_or_bit_ne0 (cur : BitVec 32) (b : Nat) (hb : b < 32) :
    (cur ||| (1#32 <<< b)) ≠ 0#32 := by
  intro h
  have h1 := congrArg (fun x : BitVec 32 => x.getLsbD b) h
  simp [hb] at h1

private theorem fc_mask_or_pres_ne0 (cur bit : BitVec 32) (h : cur ≠ 0#32) :
    (cur ||| bit) ≠ 0#32 := by
  intro h0; apply h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : BitVec 32 => x.getLsbD i) h0
  simp at h1; simp [h1.1]

private theorem fc_dk6_wchain_congr {scr scr' : List (BitVec 32)} {mv : Nat}
    (hge : ∀ i, 4132 ≤ i → scr'[i]? = scr[i]?)
    {w : BitVec 32} {ws : List Nat} (hc : DefK6WChain scr mv w ws) :
    DefK6WChain scr' mv w ws := by
  induction hc with
  | nil => exact DefK6WChain.nil
  | cons hw _ ih =>
    apply DefK6WChain.cons hw
    rw [hge _ (by omega)]; exact ih

private theorem fc_dk6_of_pres_ge4132 {ar scr0 scr scr' : List (BitVec 32)}
    {v np nn : Nat} {exp : Nat → Nat}
    (hinv : DefK6Inv scr) (hcu : DefK6CoreUnsat scr)
    (hmap : DefK6OrigMapped ar scr0 v np nn exp scr)
    (hlen : scr'.length = scr.length)
    (hge : ∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) :
    DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6OrigMapped ar scr0 v np nn exp scr' := by
  obtain ⟨hok, hcl, hun, ⟨chains, hwat⟩, htrl, hfl⟩ := hinv
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hge fkhMaxV (by decide)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hge fkhNv (by decide)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hge fkhNc (by decide)
  have honc' : scr'[fkhOrigNc]? = scr[fkhOrigNc]? := hge fkhOrigNc (by decide)
  have hal' : scr'[fkhAlen]? = scr[fkhAlen]? := hge fkhAlen (by decide)
  have hac' : scr'[fkhAcap]? = scr[fkhAcap]? := hge fkhAcap (by decide)
  have hnu' : scr'[fkhNunits]? = scr[fkhNunits]? := hge fkhNunits (by decide)
  have hlv' : scr'[fkhLvl]? = scr[fkhLvl]? := hge fkhLvl (by decide)
  have hte' : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]? := hge fkhTrlEnd (by decide)
  have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? := hge fkhIncons (by decide)
  have hok' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' hal' hac' fun cid _ =>
      ⟨hge _ (by omega),
       congrArg (· &&& 0xFFFF#32) (congrArg (Option.getD · 0#32) (hge _ (by omega))),
       congrArg (· &&& 0x40000000#32) (congrArg (Option.getD · 0#32) (hge _ (by omega))),
       hge _ (by omega)⟩
  have hdk_eq : ∀ c,
      dk6Off scr' c = dk6Off scr c ∧ dk6Sz scr' c = dk6Sz scr c ∧
      dk6End scr' c = dk6End scr c ∧ dk6IsLrn scr' c = dk6IsLrn scr c ∧
      dk6Aux scr' c = dk6Aux scr c ∧
      (∀ k, dk6Lit scr' c k = dk6Lit scr c k) ∧
      (∀ j, dk6Ant scr' c j = dk6Ant scr c j) := fun c =>
    ⟨by unfold dk6Off; dsimp only; rw [hmv', hge _ (by omega)],
     by unfold dk6Sz dk6Meta; dsimp only; rw [hmv', hge _ (by omega)],
     by simp only [dk6End, dk6Off, dk6Sz, dk6Aux, dk6Meta, hmv',
       hge (4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c) (by omega),
       hge (4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c) (by omega),
       hge (4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c) (by omega)]; rfl,
     by unfold dk6IsLrn dk6Meta; dsimp only; rw [hmv', hge _ (by omega)],
     by unfold dk6Aux; dsimp only; rw [hmv', hge _ (by omega)],
     fun k => by unfold dk6Lit dk6Off; dsimp only; rw [hmv', hge _ (by omega), hge _ (by omega)],
     fun j => by
       unfold dk6Ant dk6Off dk6Sz dk6Meta; dsimp only
       rw [hmv', hge _ (by omega), hge _ (by omega), hge _ (by omega)]⟩
  have hcl' : DefK6ClausesOk scr' := by
    refine ⟨by rw [hnv', hmv']; exact hcl.1, by rw [honc', hnc']; exact hcl.2.1,
      fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · rw [hnc'] at hc
      obtain ⟨he, hl, ho, hlrn⟩ := hcl.2.2.1 c hc
      obtain ⟨_, hsz, hend, his, haux, hlit, hant⟩ := hdk_eq c
      refine ⟨by rw [hend, hal']; exact he,
        fun k hk => by rw [hlit, hnv']; exact hl k (by rw [← hsz]; exact hk),
        by rw [honc', his]; exact ho, fun hl' => ?_⟩
      rw [his] at hl'; obtain ⟨ha1, ha2⟩ := hlrn hl'
      refine ⟨fun j hj => by rw [hant]; exact ha1 j (by rw [← haux]; exact hj), fun β hsat => ?_⟩
      have hsat0 : ∀ j < dk6Aux scr c, dk6Sat β scr (dk6Ant scr c j) := fun j hj => by
        obtain ⟨k, hk, hvk⟩ := hsat j (by rw [haux]; exact hj)
        rw [hant] at hk hvk
        have hda := hdk_eq (dk6Ant scr c j)
        exact ⟨k, by rw [← hda.2.1]; exact hk, by rw [← hda.2.2.2.2.2.1]; exact hvk⟩
      obtain ⟨k, hk, hvk⟩ := ha2 β hsat0
      exact ⟨k, by rw [hsz]; exact hk, by rw [hlit]; exact hvk⟩
    · rw [hnc'] at h2; rw [(hdk_eq c1).2.2.1, (hdk_eq c2).1]; exact hcl.2.2.2 c1 c2 h12 h2
  have hun' : DefK6UnitsOk scr' := by
    refine ⟨by rw [hnu', hmv']; exact hun.1, fun ui hui => ?_⟩
    rw [hnu'] at hui; dsimp only; rw [hmv', hge _ (by omega), hnc', (hdk_eq _).2.1]
    exact hun.2 ui hui
  have hwat' : DefK6WatchesOkWith scr' chains := by
    refine ⟨by rw [hnv']; exact hwat.1, hwat.2.1,
      fun l hl => by
        rw [hnv'] at hl; rw [hmv', hge _ (by omega), hge _ (by omega)]
        exact ⟨fc_dk6_wchain_congr hge (hwat.2.2.1 l hl).1, (hwat.2.2.1 l hl).2⟩,
      fun l hl w hw => by
        rw [hnv'] at hl
        rw [hnc', (hdk_eq _).2.1, (hdk_eq _).2.2.2.2.2.1, (hdk_eq _).2.2.2.2.2.1,
          hmv', hge _ (by omega)]
        exact hwat.2.2.2.1 l hl w hw,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => by
        rw [hnv'] at hl1 hl2; rw [(hdk_eq _).2.2.2.2.2.1, (hdk_eq _).2.2.2.2.2.1]
        exact hwat.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv⟩
  have htrl' : DefK6TrailOk scr' := by
    unfold DefK6TrailOk DefK6TrailOkAt at htrl ⊢
    rw [hmv', hnv', hnc', hlv', hte', hinc']
    refine ⟨htrl.1, htrl.2.1,
      fun l hl => by rw [hge _ (by omega)]; exact htrl.2.2.1 l hl,
      fun l hl => by rw [hge _ (by omega), hge _ (by omega)]; exact htrl.2.2.2.1 l hl,
      fun l hl => by
        rw [hge _ (by omega)]
        constructor
        · intro hne; obtain ⟨i, hi, heq⟩ := (htrl.2.2.2.2.1 l hl).mp hne
          exact ⟨i, hi, by rw [hge _ (by omega)]; exact heq⟩
        · rintro ⟨i, hi, heq⟩; rw [hge _ (by omega)] at heq
          exact (htrl.2.2.2.2.1 l hl).mpr ⟨i, hi, heq⟩,
      fun i hi => by
        dsimp only; rw [hge _ (by omega)]
        rw [hge _ (by omega), hge _ (by omega), hge _ (by omega)]
        exact htrl.2.2.2.2.2.1 i hi,
      fun i j hij hj => by
        dsimp only; rw [hge _ (by omega), hge _ (by omega)]
        rw [hge _ (by omega), hge _ (by omega)]
        exact htrl.2.2.2.2.2.2.1 i j hij hj,
      fun u hu hv0 => by
        rw [hge _ (by omega)] at hv0; rw [hge _ (by omega), hge _ (by omega)]
        exact htrl.2.2.2.2.2.2.2.1 u hu hv0,
      fun i j hji hi => by
        dsimp only; rw [hge _ (by omega), hge _ (by omega)]
        rw [hge _ (by omega), hge _ (by omega), hge _ (by omega)]
        exact htrl.2.2.2.2.2.2.2.2.1 i j hji hi,
      fun i hi => by
        dsimp only; rw [hge _ (by omega)]
        rw [hge _ (by omega), hge _ (by omega)]
        rcases htrl.2.2.2.2.2.2.2.2.2.1 i hi with hr0 | ⟨hrc, hex, hall⟩
        · exact Or.inl hr0
        · refine Or.inr ⟨hrc, ?_, ?_⟩
          · obtain ⟨k, hk, hkl⟩ := hex
            exact ⟨k, by rw [(hdk_eq _).2.1]; exact hk, by rw [(hdk_eq _).2.2.2.2.2.1]; exact hkl⟩
          · intro k hk hne
            rw [(hdk_eq _).2.1] at hk; rw [(hdk_eq _).2.2.2.2.2.1] at hne
            obtain ⟨j, hj, hjl⟩ := hall k hk hne
            exact ⟨j, hj, by rw [hge _ (by omega), (hdk_eq _).2.2.2.2.2.1]; exact hjl⟩,
      fun hne => by
        obtain ⟨hinc_lt, hall⟩ := htrl.2.2.2.2.2.2.2.2.2.2 hne
        refine ⟨hinc_lt, fun k hk => ?_⟩
        rw [(hdk_eq _).2.1] at hk; rw [(hdk_eq _).2.2.2.2.2.1]
        obtain ⟨j, hj, hjl, hlv0⟩ := hall k hk
        exact ⟨j, hj, by rw [hge _ (by omega)]; exact hjl, by rw [hge _ (by omega)]; exact hlv0⟩⟩
  have hfl' : DefK6FlagsClean scr' := fun u hu => by
    rw [hnv'] at hu; rw [hmv', hge _ (by omega)]; exact hfl u hu
  have hcu' : DefK6CoreUnsat scr' := fun β hsat => hcu β fun cid hcid hcore => by
    have hcore' : dk6IsCore scr' cid := by
      unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢
      rw [hmv', hge _ (by omega)]; exact hcore
    obtain ⟨k, hk, hvk⟩ := hsat cid (by rw [honc']; exact hcid) hcore'
    exact ⟨k, by rw [← (hdk_eq cid).2.1]; exact hk, by rw [← (hdk_eq cid).2.2.2.2.2.1]; exact hvk⟩
  have hmap' : DefK6OrigMapped ar scr0 v np nn exp scr' :=
    dk6_origMapped_of_origPres hmap
      ⟨honc', hmv', fun c _ =>
        ⟨(hdk_eq c).2.2.2.2.1, (hdk_eq c).2.1,
         fun k hk => ⟨k, by rw [(hdk_eq c).2.1]; exact hk, (hdk_eq c).2.2.2.2.2.1 k⟩⟩⟩
  exact ⟨⟨hok', hcl', hun', ⟨chains, hwat'⟩, htrl', hfl'⟩, hcu', hmap'⟩

private theorem fc_dk6WatchChains_flatten_lt {chains : List (List Nat)} {l0 l1 cid : Nat}
    (hlt : ∀ w ∈ chains.flatten, w / 2 < cid) :
    ∀ w ∈ (dk6WatchChains chains l0 l1 cid).flatten, w / 2 < cid + 1 := by
  have hset : ∀ (cs : List (List Nat)) (idx : Nat) (v : List Nat) (x : Nat),
      x ∈ (cs.set idx v).flatten → x ∈ cs.flatten ∨ x ∈ v := by
    intro cs idx v x hx
    rw [List.mem_flatten] at hx
    obtain ⟨ys, hys, hxy⟩ := hx
    rw [List.mem_iff_getElem] at hys
    obtain ⟨i, hi, hget⟩ := hys
    rw [List.length_set] at hi
    by_cases heq : idx = i
    · subst heq; rw [List.getElem_set_self] at hget; subst hget; exact Or.inr hxy
    · rw [List.getElem_set_ne heq] at hget
      refine Or.inl (List.mem_flatten.mpr ⟨ys, ?_, hxy⟩)
      rw [← hget]; exact List.getElem_mem hi
  intro w hw
  unfold dk6WatchChains at hw
  rcases hset _ l1 _ w hw with h1 | h2
  · rcases hset chains l0 _ w h1 with h3 | h4
    · exact Nat.lt_succ_of_lt (hlt w h3)
    · rw [List.mem_append] at h4
      rcases h4 with h4a | h4b
      · have hm : w ∈ chains.flatten := by
          cases hq : chains[l0]? with
          | none => rw [hq] at h4a; cases h4a
          | some ys =>
            rw [hq, Option.getD_some] at h4a
            exact List.mem_flatten.mpr ⟨ys, List.mem_of_getElem? hq, h4a⟩
        exact Nat.lt_succ_of_lt (hlt w hm)
      · simp at h4b; omega
  · rw [List.mem_append] at h2
    rcases h2 with h2a | h2b
    · let c1 := chains.set l0 (chains[l0]?.getD [] ++ [2 * cid])
      have hm : w ∈ c1.flatten := by
        cases hq : c1[l1]? with
        | none => rw [hq] at h2a; cases h2a
        | some ys =>
          rw [hq, Option.getD_some] at h2a
          exact List.mem_flatten.mpr ⟨ys, List.mem_of_getElem? hq, h2a⟩
      rcases hset chains l0 _ w hm with h3 | h4
      · exact Nat.lt_succ_of_lt (hlt w h3)
      · rw [List.mem_append] at h4
        rcases h4 with h4a | h4b
        · have hm0 : w ∈ chains.flatten := by
            cases hq : chains[l0]? with
            | none => rw [hq] at h4a; cases h4a
            | some ys =>
              rw [hq, Option.getD_some] at h4a
              exact List.mem_flatten.mpr ⟨ys, List.mem_of_getElem? hq, h4a⟩
          exact Nat.lt_succ_of_lt (hlt w hm0)
        · simp at h4b; omega
    · simp at h2b; omega

private theorem fc_core_bitmap_set_cov {scr2 : List (BitVec 32)} {mv_s pc rawv bit : BitVec 32}
    {widx cid : Nat}
    (hmv : scr2[fkhMaxV]? = some mv_s)
    (hl37 : 4224 + 37 * mv_s.toNat + pc.toNat < scr2.length)
    (hraw : scr2[4224 + 37 * mv_s.toNat + pc.toNat] = rawv)
    (hw_lt : widx < 4132) (hw_len : widx < scr2.length)
    (hw_nat : widx = (if rawv.toNat / 2048 = 0 then m8PosMask else m8NegMask) +
      (rawv.toNat % 2048) / 32)
    (hbit : ∀ cur : BitVec 32, (cur ||| bit) ≠ 0#32)
    (hcov2 : ∀ c < pc.toNat, dk6IsCore scr2 c →
      let eid := dk6Aux scr2 c
      let idx := eid % 2048
      let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
      idx < 2048 ∧ (scr2[mbase + idx / 32]?.getD 0#32) ≠ 0#32)
    (hcid : cid < pc.toNat + 1)
    (hcore : dk6IsCore (scr2.set widx (scr2[widx]'hw_len ||| bit)) cid) :
    let scr3 := scr2.set widx (scr2[widx]'hw_len ||| bit)
    let eid := dk6Aux scr3 cid
    let idx := eid % 2048
    let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
    idx < 2048 ∧ (scr3[mbase + idx / 32]?.getD 0#32) ≠ 0#32 := by
  let scr3 := scr2.set widx (scr2[widx]'hw_len ||| bit)
  have hge : ∀ i, 4132 ≤ i → scr3[i]? = scr2[i]? := fun i hi => List.getElem?_set_ne (by omega)
  have haux_e : dk6Aux scr3 cid = dk6Aux scr2 cid := by
    unfold dk6Aux; dsimp only; rw [hge fkhMaxV (by decide), hge _ (by omega)]
  have hcor_e : dk6IsCore scr2 cid := by
    unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢
    rw [hge fkhMaxV (by decide), hge _ (by omega)] at hcore; exact hcore
  dsimp only; rw [haux_e]
  by_cases hcur : cid < pc.toNat
  · obtain ⟨hix, hnz⟩ := hcov2 cid hcur hcor_e
    refine ⟨hix, ?_⟩
    by_cases hsame : widx = (if dk6Aux scr2 cid / 2048 = 0 then m8PosMask else m8NegMask) +
        dk6Aux scr2 cid % 2048 / 32
    · rw [← hsame, List.getElem?_set_self hw_len, Option.getD_some]; exact hbit _
    · rw [List.getElem?_set_ne hsame]; exact hnz
  · have heq : cid = pc.toNat := by omega
    subst heq
    have haux_pc : dk6Aux scr2 pc.toNat = rawv.toNat := by
      unfold dk6Aux; dsimp only
      rw [hmv, Option.getD_some, List.getElem?_eq_getElem hl37, Option.getD_some, hraw]
    rw [haux_pc]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [← hw_nat, List.getElem?_set_self hw_len, Option.getD_some]
    exact hbit _

public theorem fc_core_bitmap_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s nc o_cl_meta o_cl_aux : BitVec 32}
    (hcap : m8MinCap ≤ scr.length) (hok : FidK6BufOk scr)
    (hmv : scr[fkhMaxV]? = some mv_s) (honc : scr[fkhOrigNc]? = some nc)
    (hnc_le : nc.toNat ≤ (scr[fkhNc]?.getD 0#32).toNat)
    (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s) (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (haux : ∀ cid < nc.toNat,
      let raw := scr[4224 + 37 * mv_s.toNat + cid]?.getD 0#32
      raw.toNat < 4096 ∧ (raw &&& 2047#32).toNat < 2001)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) →
      scr'.length = scr.length →
      (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
      (∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) →
      DefK6MaskCoversCore scr' →
      (array (t := i32) scrPtr scr' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fcCoreBitmapExpr scrPtr o_cl_meta o_cl_aux) m := by
  have hmv_lo : 256 ≤ mv_s.toNat := by have := hok.1; rw [hmv] at this; exact this
  have hmv_hi : mv_s.toNat ≤ 8192 := by have := hok.2.1; rw [hmv] at this; exact this
  have hfit : 4224 + 47 * mv_s.toNat ≤ scr.length := by
    have := hok.2.2.1; rw [hmv] at this; dsimp only [Option.getD_some] at this; omega
  have hscr_lt : scr.length < 2 ^ 30 := hok.2.2.2.1
  have hnc_4mv : nc.toNat ≤ 4 * mv_s.toNat := by
    have := hok.2.2.2.2.1; rw [hmv] at this; dsimp only [Option.getD_some] at this; omega
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := by
    rw [ho33]; exact fc_off_mul hmv_hi (by decide)
  have h37 : o_cl_aux.toNat = 4224 + 37 * mv_s.toNat := by
    rw [ho37]; exact fc_off_mul hmv_hi (by decide)
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ scr1 : List (BitVec 32),
      p.1.toNat ≤ 128 ∧ scr1.length = scr.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr[i]?) ∧
      (∀ i, 4132 ≤ i → scr1[i]? = scr[i]?) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => 128 - p.1.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ => rfl, hm⟩
  · intro J p m1 ⟨scr1, hp_le, hlen1, hlo1, hhi1, hm1⟩ hcont
    rw [Blocks.get_here]
    have hscr1_ge : 16384 ≤ scr1.length := by unfold m8MinCap at hcap; omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.fst.toNat < 128 := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by decide)
          change 128 - (p.fst + 1#32).toNat < 128 - p.fst.toNat; rw [hp1]; omega
      · ftactic =>
          have hp_lt : p.fst.toNat < 128 := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by decide)
          have ha : (4002#32 + p.fst).toNat = 4002 + p.fst.toNat := by bv_omega
          refine ⟨_, ?_, ?_, ?_, ?_, by assumption⟩
          · change (p.fst + 1#32).toNat ≤ 128; rw [hp1]; omega
          · omega
          · intro i hi
            subst_vars; rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega), hlo1 i hi]
          · intro i hi
            subst_vars; rw [List.getElem?_set_ne (by omega), hhi1 i hi]
      · ftactic =>
          have h4194 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4194) * 4#64).toNat / 4 =
              4194 := by decide
          have hlt_onc : 4194 < scr1.length := by omega
          have honc1 : scr1[4194] = nc := by
            have hg : scr1[4194]? = some nc := by rw [hhi1 4194 (by decide)]; exact honc
            rw [List.getElem?_eq_getElem hlt_onc] at hg; exact Option.some.inj hg
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [honc1]
              refine wp_loop_inv
                (Inv := fun (pc : Tup Val [i32, Ty.bool]) m2 => ∃ scr2 : List (BitVec 32),
                  pc.1.toNat ≤ nc.toNat ∧ scr2.length = scr.length ∧
                  (∀ i < m8PosMask, scr2[i]? = scr[i]?) ∧
                  (∀ i, 4132 ≤ i → scr2[i]? = scr[i]?) ∧
                  (∀ cid < pc.1.toNat, dk6IsCore scr2 cid →
                    let eid := dk6Aux scr2 cid
                    let idx := eid % 2048
                    let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
                    idx < 2048 ∧ (scr2[mbase + idx / 32]?.getD 0#32) ≠ 0#32) ∧
                  (array (t := i32) scrPtr scr2 ⋆ R) m2)
                (μ := fun (pc : Tup Val [i32, Ty.bool]) _ => nc.toNat - pc.1.toNat) ?_ ?_
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨scr1, Nat.zero_le _, hlen1, hlo1, hhi1,
                    fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
              · intro J2 pc m2 ⟨scr2, hpc_le, hlen2, hlo2, hhi2, hcov2, hm2⟩ hcont2
                rw [Blocks.get_here]
                have hscr2_ge : 16384 ≤ scr2.length := by unfold m8MinCap at hcap; omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hpc_lt : pc.fst.toNat < nc.toNat := by assumption
                      have hpc1 : (pc.fst + 1#32).toNat = pc.fst.toNat + 1 :=
                        fc_add1_toNat hpc_lt (by omega)
                      refine wp_join_group (ts := [Ty.bool])
                        (fun _ m3 => ∃ scr3 : List (BitVec 32),
                          scr3.length = scr.length ∧
                          (∀ i < m8PosMask, scr3[i]? = scr[i]?) ∧
                          (∀ i, 4132 ≤ i → scr3[i]? = scr[i]?) ∧
                          (∀ cid < pc.fst.toNat + 1, dk6IsCore scr3 cid →
                            let eid := dk6Aux scr3 cid
                            let idx := eid % 2048
                            let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
                            idx < 2048 ∧ (scr3[mbase + idx / 32]?.getD 0#32) ≠ 0#32) ∧
                          (array (t := i32) scrPtr scr3 ⋆ R) m3)
                        (fun _ pn m3 ⟨scr3, hl3, hlo3, hhi3, hcov3, hm3⟩ => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change nc.toNat - (pc.fst + 1#32).toNat < nc.toNat - pc.fst.toNat
                                rw [hpc1]; omega
                            · ftactic =>
                                refine ⟨scr3, ?_, hl3, hlo3, hhi3, ?_, hm3⟩
                                · change (pc.fst + 1#32).toNat ≤ nc.toNat; rw [hpc1]; omega
                                · intro cid hcid
                                  change cid < (pc.fst + 1#32).toNat at hcid
                                  rw [hpc1] at hcid; exact hcov3 cid hcid)
                        (fun _ hJ3 => by
                          have ha33 : (o_cl_meta + pc.fst).toNat =
                              4224 + 33 * mv_s.toNat + pc.fst.toNat := by grind
                          have hi33 : (BitVec.setWidth 64 (o_cl_meta + pc.fst) * 4#64).toNat / 4 =
                              4224 + 33 * mv_s.toNat + pc.fst.toNat := by grind
                          have hl33 : 4224 + 33 * mv_s.toNat + pc.fst.toNat < scr2.length := by
                            omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have ha37 : (o_cl_aux + pc.fst).toNat =
                                    4224 + 37 * mv_s.toNat + pc.fst.toNat := by grind
                                have hi37 : (BitVec.setWidth 64 (o_cl_aux + pc.fst) *
                                    4#64).toNat / 4 = 4224 + 37 * mv_s.toNat + pc.fst.toNat := by
                                  grind
                                have hl37 : 4224 + 37 * mv_s.toNat + pc.fst.toNat <
                                    scr2.length := by omega
                                have hraw_eq : scr2[4224 + 37 * mv_s.toNat + pc.fst.toNat] =
                                    scr[4224 + 37 * mv_s.toNat + pc.fst.toNat]?.getD 0#32 := by
                                  have hq := hhi2 (4224 + 37 * mv_s.toNat + pc.fst.toNat)
                                    (by omega)
                                  rw [List.getElem?_eq_getElem hl37] at hq
                                  rw [← hq]; rfl
                                have hraw_ok := haux pc.fst.toNat hpc_lt
                                rw [← hraw_eq] at hraw_ok
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let rawv := scr2[4224 + 37 * mv_s.toNat + pc.fst.toNat]
                                    refine wp_join_group (ts := [i32])
                                      (fun pm m_p =>
                                        ((pm.fst = 4002#32 ∧ rawv.toNat / 2048 = 0) ∨
                                          (pm.fst = 4066#32 ∧ rawv.toNat / 2048 ≠ 0)) ∧ m_p = m2)
                                      (fun _ pm m_p ⟨hpm, hmp⟩ => by
                                        subst hmp; rw [Blocks.get_here]
                                        have hpm_or : pm.fst = 4002#32 ∨ pm.fst = 4066#32 :=
                                          hpm.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
                                        obtain ⟨hm_lo, hm_hi⟩ := fc_mask_widx hpm_or hraw_ok.2
                                        have hwi5_lo : 4002 ≤ (pm.fst + ((rawv &&& 2047#32) >>>
                                            5#32)).toNat := hm_lo
                                        have hwi5 : (pm.fst + ((rawv &&& 2047#32) >>>
                                            5#32)).toNat < 4130 := hm_hi
                                        have hidx_w : (BitVec.setWidth 64 (pm.fst +
                                            ((rawv &&& 2047#32) >>> 5#32)) * 4#64).toNat / 4 =
                                            (pm.fst + ((rawv &&& 2047#32) >>> 5#32)).toNat :=
                                          fc_scr_idx_div4 _ (by omega)
                                        have hlt_w : (pm.fst + ((rawv &&& 2047#32) >>>
                                            5#32)).toNat < scr2.length := by omega
                                        have ha37_eq : (4224#32 + 37#32 * mv_s + pc.fst).toNat =
                                            4224 + 37 * mv_s.toNat + pc.fst.toNat := by
                                          rw [← ho37]; exact ha37
                                        have hraw_idx :
                                            scr2[(4224#32 + 37#32 * mv_s + pc.fst).toNat] =
                                            rawv := by
                                          dsimp only [rawv]; congr 1
                                        have hwi_nat : (pm.fst + ((rawv &&& 2047#32) >>>
                                            5#32)).toNat =
                                            (if rawv.toNat / 2048 = 0 then m8PosMask else m8NegMask)
                                              + (rawv.toNat % 2048) / 32 := by
                                          have hmod : (rawv &&& 2047#32).toNat =
                                              rawv.toNat % 2048 := by
                                            rw [BitVec.toNat_and,
                                              show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from
                                                rfl,
                                              Nat.and_two_pow_sub_one_eq_mod]
                                          rcases hpm with ⟨hp4, hs0⟩ | ⟨hp4, hs1⟩
                                          · rw [hp4, ite_eq_left hs0]; unfold m8PosMask; grind
                                          · rw [hp4, ite_eq_right hs1]; unfold m8NegMask; grind
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine ⟨_, ?_, ?_, ?_, ?_, by assumption⟩
                                            · omega
                                            · intro i hi
                                              subst_vars
                                              rw [List.getElem?_set_ne (by
                                                rw [hraw_idx]
                                                change (pm.fst +
                                                  ((rawv &&& 2047#32) >>> 5#32)).toNat ≠ i
                                                unfold m8PosMask at hi; omega), hlo2 i hi]
                                            · intro i hi
                                              subst_vars
                                              rw [List.getElem?_set_ne (by
                                                rw [hraw_idx]
                                                change (pm.fst +
                                                  ((rawv &&& 2047#32) >>> 5#32)).toNat ≠ i
                                                omega), hhi2 i hi]
                                            · intro cid hcid hcore; subst_vars
                                              have hmv2' : scr2[fkhMaxV]? = some mv_s := by
                                                rw [hhi2 fkhMaxV (by decide), hmv]
                                              have hw_lt4 : (pm.fst + ((scr2[(4224#32 + 37#32 *
                                                  mv_s + pc.fst).toNat] &&& 2047#32) >>>
                                                  (5 : BitVec 32))).toNat < 4132 := by
                                                rw [hraw_idx]; exact Nat.lt_trans hwi5 (by decide)
                                              have hw_n : (pm.fst + ((scr2[(4224#32 + 37#32 *
                                                  mv_s + pc.fst).toNat] &&& 2047#32) >>>
                                                  (5 : BitVec 32))).toNat =
                                                  (if rawv.toNat / 2048 = 0 then m8PosMask
                                                    else m8NegMask) + (rawv.toNat % 2048) / 32 := by
                                                rw [hraw_idx]; exact hwi_nat
                                              exact fc_core_bitmap_set_cov hmv2' hl37 rfl hw_lt4
                                                (by omega) hw_n
                                                (fun cur => fc_mask_or_bit_ne0 cur _
                                                  (Nat.mod_lt _ (by decide)))
                                                hcov2 hcid hcore)
                                      (fun _ hJ4 => by
                                        have hsh11 : (rawv >>> (11 : BitVec 32)).toNat =
                                            rawv.toNat / 2048 := by grind
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have h0 : scr2[(o_cl_aux + pc.fst).toNat] >>>
                                                  (11 : BitVec 32) = 0#32 := by assumption
                                              have h0' : rawv >>> (11 : BitVec 32) = 0#32 := by
                                                dsimp only [rawv]; simpa only [ha37] using h0
                                              have hd0 : rawv.toNat / 2048 = 0 := by
                                                rw [← hsh11]; exact congrArg BitVec.toNat h0'
                                              exact ⟨Or.inl ⟨rfl, hd0⟩, rfl⟩
                                          · ftactic =>
                                              have hne : scr2[(o_cl_aux + pc.fst).toNat] >>>
                                                  (11 : BitVec 32) ≠ 0#32 := by assumption
                                              have hne' : rawv >>> (11 : BitVec 32) ≠ 0#32 := by
                                                dsimp only [rawv]; simpa only [ha37] using hne
                                              have hdne : rawv.toNat / 2048 ≠ 0 := fun h0 => by
                                                apply hne'; apply BitVec.eq_of_toNat_eq
                                                rw [hsh11, h0]; rfl
                                              exact ⟨Or.inr ⟨rfl, hdne⟩, rfl⟩)
                            · ftactic =>
                                have hncore : (scr2[(o_cl_meta + pc.fst).toNat] &&&
                                    2147483648#32) = 0#32 := by assumption
                                refine ⟨scr2, hlen2, hlo2, hhi2, fun cid hcid hcore => ?_, hm2⟩
                                by_cases hcur : cid < pc.fst.toNat
                                · exact hcov2 cid hcur hcore
                                · have heq : cid = pc.fst.toNat := by omega
                                  subst heq; exfalso
                                  have hmv2' : scr2[fkhMaxV]? = some mv_s := by
                                    rw [hhi2 fkhMaxV (by decide), hmv]
                                  unfold dk6IsCore dk6Meta at hcore; dsimp only at hcore
                                  rw [hmv2', Option.getD_some, List.getElem?_eq_getElem hl33,
                                    Option.getD_some] at hcore
                                  exact hcore (by simpa only [ha33] using hncore))
                  · ftactic =>
                      have hpceq : pc.fst.toNat = nc.toNat := by omega
                      have hcov2_all : DefK6MaskCoversCore scr2 := by
                        intro cid hcid hcore
                        have honc2 : scr2[fkhOrigNc]? = some nc := by
                          rw [hhi2 fkhOrigNc (by decide), honc]
                        rw [honc2, Option.getD_some, ← hpceq] at hcid
                        exact hcov2 cid hcid hcore
                      refine wp_join_group (ts := [])
                        (fun _ m3 => ∃ scr3 : List (BitVec 32),
                          scr3.length = scr.length ∧
                          (∀ i < m8PosMask, scr3[i]? = scr[i]?) ∧
                          (∀ i, 4132 ≤ i → scr3[i]? = scr[i]?) ∧
                          DefK6MaskCoversCore scr3 ∧
                          (array (t := i32) scrPtr scr3 ⋆ R) m3)
                        (fun _ _ m3 ⟨scr3, hl3, hlo3, hhi3, hcov3, hm3⟩ => by
                          rw [Blocks.get_here]
                          refine wp_join_group (ts := [i64])
                            (fun r' m_r => (r'.fst = 1#64 ∨ r'.fst = 0#64) ∧ m_r = m3)
                            (fun _ r' m_r ⟨hr', hmr⟩ => by
                              cases hmr; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic => exact hQ r'.fst scr3 m3 hr'.symm hl3 hlo3 hhi3 hcov3 hm3)
                            (fun _ hJr => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨Or.inl rfl, rfl⟩
                                · ftactic => exact ⟨Or.inr rfl, rfl⟩))
                        (fun _ hJ3 => by
                          have h4130 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4130) *
                              4#64).toNat / 4 = 4130 := by decide
                          have h4131 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4131) *
                              4#64).toNat / 4 = 4131 := by decide
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine ⟨_, ?_, ?_, ?_, ?_, by assumption⟩
                                · omega
                                · intro i hi
                                  subst_vars
                                  rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
                                    List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
                                    hlo2 i hi]
                                · intro i hi
                                  subst_vars
                                  rw [List.getElem?_set_ne (by omega),
                                    List.getElem?_set_ne (by omega), hhi2 i hi]
                                · intro cid hcid hcore; subst_vars
                                  have hge2 : ∀ i, 4132 ≤ i →
                                      ((scr2.set (16520 / 4) 1#32).set (16524 / 4) 1#32)[i]? =
                                        scr2[i]? := fun i hi => by
                                    rw [List.getElem?_set_ne (by omega),
                                      List.getElem?_set_ne (by omega)]
                                  rw [hge2 fkhOrigNc (by decide)] at hcid
                                  have hcore2 : dk6IsCore scr2 cid := by
                                    unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢
                                    rw [hge2 fkhMaxV (by decide), hge2 _ (by omega)] at hcore
                                    exact hcore
                                  have haux_e : dk6Aux
                                      ((scr2.set (16520 / 4) 1#32).set (16524 / 4) 1#32) cid =
                                      dk6Aux scr2 cid := by
                                    unfold dk6Aux; dsimp only
                                    rw [hge2 fkhMaxV (by decide), hge2 _ (by omega)]
                                  rw [haux_e]
                                  obtain ⟨hix, hnz⟩ := hcov2_all cid hcid hcore2
                                  refine ⟨hix, ?_⟩
                                  rw [List.getElem?_set_ne (by
                                      unfold m8PosMask m8NegMask; split <;> omega),
                                    List.getElem?_set_ne (by
                                      unfold m8PosMask m8NegMask; split <;> omega)]
                                  exact hnz
                            · ftactic => exact ⟨scr2, hlen2, hlo2, hhi2, hcov2_all, hm2⟩)

public theorem fc_watch_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefExtractFrameOps F)
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith F))
    (hSolve : Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith F))
    (hCore : Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {scr0 : List (BitVec 32)} {v_var np nn : Nat} {exp : Nat → Nat}
    {mv_s nc tick_lim o_cl_off o_cl_meta o_cl_aux o_arena : BitVec 32}
    (hlen : DefArrLensOk h defExtractArrs vs) (hcap : m8MinCap ≤ h.scratch_cap.toNat)
    (htmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (ho29 : o_cl_off = 4224#32 + 29#32 * mv_s) (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s) (ho47 : o_arena = 4224#32 + 47#32 * mv_s)
    (hok : FidK6BufOk vs.scratch_buf)
    (h4193 : vs.scratch_buf[fkhNc]? = some nc) (h4194 : vs.scratch_buf[fkhOrigNc]? = some nc)
    (h4214 : vs.scratch_buf[fkhMaxV]? = some mv_s)
    (haux : ∀ cid < nc.toNat,
      let raw := vs.scratch_buf[4224 + 37 * mv_s.toNat + cid]?.getD 0#32
      raw.toNat < 4096 ∧ (raw &&& 2047#32).toNat < 2001)
    (hinit :
      DefK6ClausesOk vs.scratch_buf ∧ DefK6UnitsOk vs.scratch_buf ∧
      DefK6WatchesOkWith vs.scratch_buf
        (List.replicate (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat) []) ∧
      DefK6TrailOk vs.scratch_buf ∧ DefK6FlagsClean vs.scratch_buf ∧
      DefK6OrigMapped vs.arena scr0 v_var np nn exp vs.scratch_buf)
    (hpre0 : ∀ i < m8PosMask, vs.scratch_buf[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → vs.scratch_buf[i]? = scr0[i]?)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_fuel fuel'
      let vs' := { vs with scratch_buf := scr' }
      DefArrLensOk h' defExtractArrs vs' → TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
      fuel'.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv_s ∧ scr'[fkhOrigNc]? = some nc ∧
        nc.toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
        scr'[fkhNv]? = vs.scratch_buf[fkhNv]? ∧
        DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
        DefK6OrigMapped vs.arena scr0 v_var np nn exp scr') →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fcWatchSolveExpr hp h.scratch_buf nc tick_lim o_cl_off o_cl_meta o_cl_aux o_arena)
      m := by
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_lt : vs.scratch_buf.length < 2 ^ 30 := hok.2.2.2.1
  have h29 : o_cl_off.toNat = 4224 + 29 * mv_s.toNat := by
    rw [ho29]; exact fc_off_mul hmv_hi (by decide)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := by
    rw [ho33]; exact fc_off_mul hmv_hi (by decide)
  have h47 : o_arena.toNat = 4224 + 47 * mv_s.toNat := by
    rw [ho47]; exact fc_off_mul hmv_hi (by decide)
  have hnc_4mv : nc.toNat ≤ 4 * mv_s.toNat := by
    have := hok.2.2.2.2.1; rw [h4193, h4214] at this; exact this
  refine wp_loop_inv
    (Inv := fun (p : BitVec 32 × Unit) m1 => ∃ scr1 : List (BitVec 32),
      ∃ chains : List (List Nat),
      let vs1 := { vs with scratch_buf := scr1 }
      p.1.toNat ≤ nc.toNat ∧ scr1.length = vs.scratch_buf.length ∧
      FidK6BufOk scr1 ∧
      (∀ idx < vs.scratch_buf.length,
        (idx < 4224 + 11 * mv_s.toNat ∨
          (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr1[idx]? = vs.scratch_buf[idx]?) ∧
      DefK6ClausesOk scr1 ∧ DefK6UnitsOk scr1 ∧
      DefK6WatchesOkWith scr1 chains ∧ (∀ w ∈ chains.flatten, w / 2 < p.1.toNat) ∧
      DefK6TrailOk scr1 ∧ DefK6FlagsClean scr1 ∧
      DefK6OrigMapped vs.arena scr0 v_var np nn exp scr1 ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs1 ⋆ F hp h vs1 ⋆ R) m1)
    (μ := fun (p : BitVec 32 × Unit) _ => nc.toNat - p.1.toNat) ?_ ?_
  · intro J hJ
    have hfl0 : (List.replicate (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat)
        ([] : List Nat)).flatten = [] := by
      induction (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat) with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨vs.scratch_buf, List.replicate (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat) [],
          Nat.zero_le _, rfl, hok, fun _ _ _ => rfl, hinit.1, hinit.2.1, hinit.2.2.1,
          (fun _ h => by rw [hfl0] at h; cases h),
          hinit.2.2.2.1, hinit.2.2.2.2.1, hinit.2.2.2.2.2, hm⟩
  · intro J p m1 ⟨scr1, chains, hp_le, hlen1, hok1, hag1,
        hcl1, hun1, hwat1, hch_lt1, htrl1, hfl1, hmap1, hm1⟩ hcont
    rw [Blocks.get_here]
    let vs1 : ArrVals := { vs with scratch_buf := scr1 }
    have hlen_vs1 : DefArrLensOk h defExtractArrs vs1 :=
      defArrLensOk_set_scr hlen (by rw [hlen1]; exact hscr_len)
    have h4214_1 : scr1[fkhMaxV]? = some mv_s := by
      rw [hag1 fkhMaxV (by unfold fkhMaxV m8MinCap at *; omega)
        (Or.inl (by unfold fkhMaxV; omega)), h4214]
    have h4193_1 : scr1[fkhNc]? = some nc := by
      rw [hag1 fkhNc (by unfold fkhNc m8MinCap at *; omega)
        (Or.inl (by unfold fkhNc; omega)), h4193]
    have h4194_1 : scr1[fkhOrigNc]? = some nc := by
      rw [hag1 fkhOrigNc (by unfold fkhOrigNc m8MinCap at *; omega)
        (Or.inl (by unfold fkhOrigNc; omega)), h4194]
    have hfit1 : 4224 + 47 * mv_s.toNat + (scr1[fkhAcap]?.getD 0#32).toNat ≤ scr1.length := by
      have := hok1.2.2.1; rw [h4214_1] at this; exact this
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.fst.toNat < nc.toNat := by assumption
          have hp1 : (p.fst + 1#32).toNat = p.fst.toNat + 1 := fc_add1_toNat hp_lt (by omega)
          have ha33 : (o_cl_meta + p.fst).toNat = 4224 + 33 * mv_s.toNat + p.fst.toNat := by grind
          have hi33 : (BitVec.setWidth 64 (o_cl_meta + p.fst) * 4#64).toNat / 4 =
              4224 + 33 * mv_s.toNat + p.fst.toNat := by grind
          have hl33 : 4224 + 33 * mv_s.toNat + p.fst.toNat < scr1.length := by omega
          have hm1_c : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆
              ArrSet h extractNonScrArrs vs1 ⋆ F hp h vs1 ⋆ R) m1 := by
            rw [arrSet_carve_extract_scr] at hm1; simpa only [sep_assoc] using hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [])
                (fun _ m2 => ∃ scr2 : List (BitVec 32), ∃ chains2 : List (List Nat),
                  let vs2 := { vs with scratch_buf := scr2 }
                  scr2.length = vs.scratch_buf.length ∧ FidK6BufOk scr2 ∧
                  (∀ idx < vs.scratch_buf.length,
                    (idx < 4224 + 11 * mv_s.toNat ∨
                      (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
                      4224 + 47 * mv_s.toNat ≤ idx) →
                    scr2[idx]? = vs.scratch_buf[idx]?) ∧
                  DefK6ClausesOk scr2 ∧ DefK6UnitsOk scr2 ∧
                  DefK6WatchesOkWith scr2 chains2 ∧
                  (∀ w ∈ chains2.flatten, w / 2 < p.fst.toNat + 1) ∧
                  DefK6TrailOk scr2 ∧ DefK6FlagsClean scr2 ∧
                  DefK6OrigMapped vs.arena scr0 v_var np nn exp scr2 ∧
                  (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs2 ⋆ F hp h vs2 ⋆ R) m2)
                (fun _ _ m2 ⟨scr2, chains2, hlen2, hok2, hag2,
                    hcl2, hun2, hwat2, hch_lt2, htrl2, hfl2, hmap2, hm2⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change nc.toNat - (p.fst + 1#32).toNat < nc.toNat - p.fst.toNat
                        rw [hp1]; omega
                    · ftactic =>
                        refine ⟨scr2, chains2, ?_, hlen2, hok2, hag2,
                          hcl2, hun2, hwat2, ?_, htrl2, hfl2, hmap2, hm2⟩
                        · change (p.fst + 1#32).toNat ≤ nc.toNat; rw [hp1]; omega
                        · intro w hw
                          change w / 2 < (p.fst + 1#32).toNat; rw [hp1]; exact hch_lt2 w hw)
                (fun _ hJ1 => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsz_ge0 : 2 ≤ (scr1[(o_cl_meta + p.fst).toNat] &&&
                            65535#32).toNat := by assumption
                        have hsz_ge : 2 ≤ (scr1[4224 + 33 * mv_s.toNat + p.fst.toNat] &&&
                            65535#32).toNat := by simpa only [ha33] using hsz_ge0
                        have hcl_p := hok1.2.2.2.2.2.2 p.fst.toNat (by rw [h4193_1]; exact hp_lt)
                        dsimp only at hcl_p
                        rw [h4214_1] at hcl_p
                        simp only [Option.getD_some] at hcl_p
                        have hcl_sz : (scr1[4224 + 29 * mv_s.toNat + p.fst.toNat]?.getD
                            0#32).toNat + (scr1[4224 + 33 * mv_s.toNat + p.fst.toNat]?.getD 0#32
                              &&& 65535#32).toNat ≤ (scr1[fkhAcap]?.getD 0#32).toNat := hcl_p.1
                        have ha29 : (o_cl_off + p.fst).toNat =
                            4224 + 29 * mv_s.toNat + p.fst.toNat := by grind
                        have hi29 : (BitVec.setWidth 64 (o_cl_off + p.fst) * 4#64).toNat / 4 =
                            4224 + 29 * mv_s.toNat + p.fst.toNat := by grind
                        have hl29 : 4224 + 29 * mv_s.toNat + p.fst.toNat < scr1.length := by omega
                        rw [List.getElem?_eq_getElem hl29, List.getElem?_eq_getElem hl33,
                          Option.getD_some, Option.getD_some] at hcl_sz
                        let off_p := scr1[4224 + 29 * mv_s.toNat + p.fst.toNat]
                        have hoff_le : off_p.toNat + 2 ≤ (scr1[fkhAcap]?.getD 0#32).toNat := by
                          dsimp only [off_p]; omega
                        have ha47_0 : (o_arena + off_p).toNat =
                            4224 + 47 * mv_s.toNat + off_p.toNat := by grind
                        have ha47_1 : (o_arena + off_p + 1#32).toNat =
                            4224 + 47 * mv_s.toNat + off_p.toNat + 1 := by grind
                        have hi47_0 : (BitVec.setWidth 64 (o_arena + off_p) * 4#64).toNat / 4 =
                            4224 + 47 * mv_s.toNat + off_p.toNat := by grind
                        have hi47_1 : (BitVec.setWidth 64 (o_arena + off_p + 1#32) *
                            4#64).toNat / 4 = 4224 + 47 * mv_s.toNat + off_p.toNat + 1 := by grind
                        have hl47_0 : 4224 + 47 * mv_s.toNat + off_p.toNat < scr1.length := by omega
                        have hl47_1 : 4224 + 47 * mv_s.toNat + off_p.toNat + 1 < scr1.length := by
                          omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hWatch _ _ _ X ?_)
                            dsimp only [defKittenWatchCallSpecWith, vals, Arg.val]
                            refine ⟨h, vs1, R, hlen_vs1, hok1, hm1, ?_⟩
                            intro scr2 m2 hlen2 hag12 hpost hm2
                            dsimp only [vs1] at hlen2 hag12 hpost hm2
                            have hmv_eq : mv_s.toNat = (scr1[fkhMaxV]?.getD 0#32).toNat := by
                              rw [h4214_1]; rfl
                            have hag12' : ∀ idx < scr1.length,
                                (idx < 4224 + 11 * mv_s.toNat ∨
                                  (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
                                  4224 + 47 * mv_s.toNat ≤ idx) →
                                scr2[idx]? = scr1[idx]? := by
                              simpa only [← hmv_eq] using hag12
                            have hok2 : FidK6BufOk scr2 :=
                              fc_bufOk_watch_frame hok1 hlen2 hmv_eq hag12'
                            have hnonw2 := dk6_watch_pres_nonwatch hok1 hlen2 hmv_eq hag12'
                              hcl1 hun1 htrl1 hfl1 hmap1
                            have hsz_eq : dk6Sz scr1 p.fst.toNat =
                                (scr1[(o_cl_meta + p.fst).toNat] &&& 65535#32).toNat := by
                              unfold dk6Sz dk6Meta; dsimp only
                              rw [h4214_1, Option.getD_some,
                                List.getElem?_eq_getElem hl33, Option.getD_some]
                              congr 3; exact ha33.symm
                            have hof_e : scr1[(o_cl_off + p.fst).toNat] = off_p := by
                              dsimp only [off_p]; congr 1
                            have hl47_0' : (o_arena + scr1[(o_cl_off + p.fst).toNat]).toNat <
                                scr1.length := by rw [hof_e, ha47_0]; exact hl47_0
                            have hl47_1' : (o_arena + scr1[(o_cl_off + p.fst).toNat] + 1#32).toNat <
                                scr1.length := by rw [hof_e, ha47_1]; exact hl47_1
                            have hlit0_eq : dk6Lit scr1 p.fst.toNat 0 =
                                (scr1[(o_arena +
                                  scr1[(o_cl_off + p.fst).toNat]).toNat]'hl47_0').toNat := by
                              unfold dk6Lit dk6Off; dsimp only
                              rw [h4214_1, Option.getD_some,
                                List.getElem?_eq_getElem hl29, Option.getD_some, Nat.add_zero,
                                List.getElem?_eq_getElem hl47_0, Option.getD_some]
                              congr 1; congr 1; rw [hof_e, ha47_0]
                            have hlit1_eq : dk6Lit scr1 p.fst.toNat 1 =
                                (scr1[(o_arena + scr1[(o_cl_off + p.fst).toNat] +
                                  1#32).toNat]'hl47_1').toNat := by
                              unfold dk6Lit dk6Off; dsimp only
                              rw [h4214_1, Option.getD_some,
                                List.getElem?_eq_getElem hl29, Option.getD_some,
                                List.getElem?_eq_getElem hl47_1, Option.getD_some]
                              congr 1; congr 1; rw [hof_e, ha47_1]
                            have hcl1_p := hcl1.2.2.1 p.fst.toNat (by rw [h4193_1]; exact hp_lt)
                            have hwat2 := hpost chains hwat1 hcl1.1 (by rw [h4193_1]; exact hp_lt)
                              (by rw [← hlit0_eq]; exact hcl1_p.2.1 0 (by rw [hsz_eq]; omega))
                              (by rw [← hlit1_eq]; exact hcl1_p.2.1 1 (by rw [hsz_eq]; omega))
                              (by rw [hsz_eq]; exact hsz_ge0) hsz_eq.symm
                              hlit0_eq.symm hlit1_eq.symm
                              (fun hm => by have := hch_lt1 _ hm; omega)
                              (fun hm => by have := hch_lt1 _ hm; omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨scr2, _, by rw [hlen2, hlen1], hok2, ?_,
                                  hnonw2.1, hnonw2.2.1, hwat2,
                                  fc_dk6WatchChains_flatten_lt hch_lt1,
                                  hnonw2.2.2.1, hnonw2.2.2.2.1, hnonw2.2.2.2.2, hm2⟩
                                intro idx hix hbd
                                rw [hag12' idx (by omega) hbd, hag1 idx hix hbd]
                    · ftactic =>
                        exact ⟨scr1, chains, hlen1, hok1, hag1, hcl1, hun1, hwat1,
                          fun w hw => Nat.lt_succ_of_lt (hch_lt1 w hw),
                          htrl1, hfl1, hmap1, hm1⟩)
      · ftactic =>
          have hinv1 : DefK6Inv scr1 := ⟨hok1, hcl1, hun1, ⟨chains, hwat1⟩, htrl1, hfl1⟩
          refine wp_call_of_spec _ _ (hSolve _ _ _ X ?_)
          dsimp only [defKittenSolveCallSpecWith, vals, Arg.val]
          refine ⟨h, vs1, R, hlen_vs1, hok1, by rw [h4194_1, h4193_1]; exact Nat.le_refl _,
            hm1, ?_⟩
          intro r scr2 fuel' m2 hok2 hlen2 hpre_s honc_s hmv_s hnc_s haux_s hnv_s hfuel hsem_s hm2
          dsimp only [vs1] at hlen2 hpre_s honc_s hmv_s hnc_s haux_s hsem_s hm2
          obtain ⟨hinv2, horig12, hinc2⟩ := hsem_s hinv1
          have hmap2 : DefK6OrigMapped vs.arena scr0 v_var np nn exp scr2 :=
            dk6_origMapped_of_origPres hmap1 horig12
          let h2 := h.set_fuel fuel'
          let vs2 : ArrVals := { vs with scratch_buf := scr2 }
          have hscr2_len : scr2.length = h.scratch_cap.toNat := by rw [hlen2, hlen1, hscr_len]
          have hlen_vs2 : DefArrLensOk h2 defExtractArrs vs2 :=
            defArrLensOk_set_scr hlen hscr2_len
          have hmv2 : scr2[fkhMaxV]? = some mv_s := by rw [hmv_s, h4214_1]
          have honc2 : scr2[fkhOrigNc]? = some nc := by rw [honc_s, h4194_1]
          have hpre0_2 : ∀ i < m8PosMask, scr2[i]? = scr0[i]? := fun i hi => by
            rw [hpre_s i (by unfold m8PosMask at hi; unfold fidK6Base; omega),
              hag1 i (by unfold m8PosMask at hi; unfold m8MinCap at hcap; omega)
                (Or.inl (by unfold m8PosMask at hi; omega)), hpre0 i hi]
          have hpre1_2 : ∀ i, 4132 ≤ i → i < fidK6Base → scr2[i]? = scr0[i]? := fun i h1 h2 => by
            rw [hpre_s i h2, hag1 i (by unfold fidK6Base at h2; unfold m8MinCap at hcap; omega)
                (Or.inl (by unfold fidK6Base at h2; omega)), hpre1 i h1 h2]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 0#64 fuel' scr2 m2 hlen_vs2 htmk hfuel (Or.inl rfl)
                  (fun h0 => absurd h0 (by decide)) hpre0_2 hpre1_2 hm2
            · ftactic =>
                have hr20 : r = 20#64 := by assumption
                have hinc2_ne : scr2[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
                  hinc2 hr20
                refine wp_call_of_spec _ _ (hCore _ _ _ X ?_)
                dsimp only [defKittenCoreCallSpecWith, vals, Arg.val]
                refine ⟨h2, vs2, R, hlen_vs2, hok2, hm2, ?_⟩
                intro scr3 m3 hlen3 hag23 hok3 hsem_c hm3
                dsimp only [vs2] at hlen3 hag23 hsem_c hm3
                obtain ⟨hinv3, horig23, hcu3_fn⟩ := hsem_c hinv2
                have hcu3 : DefK6CoreUnsat scr3 := hcu3_fn hinc2_ne
                have hmap3 : DefK6OrigMapped vs.arena scr0 v_var np nn exp scr3 :=
                  dk6_origMapped_of_origPres hmap2 horig23
                have hmv2_eq : mv_s.toNat = (scr2[fkhMaxV]?.getD 0#32).toNat := by
                  rw [hmv2]; rfl
                have hag23' : ∀ idx < scr2.length,
                    (idx < 4224 + 6 * mv_s.toNat ∨
                      (4224 + 7 * mv_s.toNat ≤ idx ∧ idx < 4224 + 33 * mv_s.toNat) ∨
                      4224 + 37 * mv_s.toNat ≤ idx) → scr3[idx]? = scr2[idx]? := by
                  simpa only [← hmv2_eq] using hag23
                have hlen3_cap : scr3.length = h.scratch_cap.toNat := by rw [hlen3, hscr2_len]
                have hmv3 : scr3[fkhMaxV]? = some mv_s := by
                  rw [hag23' fkhMaxV (by unfold fkhMaxV; unfold m8MinCap at hcap; omega)
                    (Or.inl (by unfold fkhMaxV; omega)), hmv2]
                have honc3 : scr3[fkhOrigNc]? = some nc := by
                  rw [hag23' fkhOrigNc (by unfold fkhOrigNc; unfold m8MinCap at hcap; omega)
                    (Or.inl (by unfold fkhOrigNc; omega)), honc2]
                have hnc3 : nc.toNat ≤ (scr3[fkhNc]?.getD 0#32).toNat := by
                  rw [hag23' fkhNc (by unfold fkhNc; unfold m8MinCap at hcap; omega)
                    (Or.inl (by unfold fkhNc; omega))]
                  simpa only [h4194_1, Option.getD_some] using hnc_s
                have haux3 : ∀ cid < nc.toNat,
                    let raw := scr3[4224 + 37 * mv_s.toNat + cid]?.getD 0#32
                    raw.toNat < 4096 ∧ (raw &&& 2047#32).toNat < 2001 := fun cid hcid => by
                  have hmv1_eq : (scr1[fkhMaxV]?.getD 0#32).toNat = mv_s.toNat := by
                    rw [h4214_1]; rfl
                  have hfit2 : 4224 + 47 * mv_s.toNat ≤ scr2.length := by
                    have := hok2.2.2.1; rw [hmv2] at this; dsimp only [Option.getD_some] at this
                    omega
                  have h1 : scr3[4224 + 37 * mv_s.toNat + cid]? =
                      scr2[4224 + 37 * mv_s.toNat + cid]? :=
                    hag23' _ (by omega) (Or.inr (Or.inr (by omega)))
                  have h2 : scr2[4224 + 37 * mv_s.toNat + cid]? =
                      scr1[4224 + 37 * mv_s.toNat + cid]? := by
                    have hs := haux_s cid (by rw [h4194_1]; exact hcid)
                    simpa only [hmv1_eq] using hs
                  have h3 : scr1[4224 + 37 * mv_s.toNat + cid]? =
                      vs.scratch_buf[4224 + 37 * mv_s.toNat + cid]? :=
                    hag1 _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
                  dsimp only; rw [h1, h2, h3]; exact haux cid hcid
                let vs3 : ArrVals := { vs with scratch_buf := scr3 }
                have hm3' : (Eq (h2.At hp) ⋆ ArrSet h2 defExtractArrs vs3 ⋆
                    F hp h2 vs3 ⋆ R) m3 := hm3
                have hm3_c : (array (t := i32) h.scratch_buf scr3 ⋆
                    (Eq (h2.At hp) ⋆ ArrSet h2 extractNonScrArrs vs3 ⋆ F hp h2 vs3 ⋆ R)) m3 := by
                  rw [arrSet_carve_extract_scr] at hm3'
                  have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
                  rw [hsp2] at hm3'; framecalc
                refine fc_core_bitmap_wp (by omega) hok3 hmv3 honc3 hnc3 ho33 ho37 haux3 hm3_c ?_
                intro r scr4 m4 hr_eq hlen4 hlo4 hhi4 hcov4 hm4
                have hlen4_cap : scr4.length = h.scratch_cap.toNat := by rw [hlen4, hlen3_cap]
                let vs4 : ArrVals := { vs with scratch_buf := scr4 }
                have hm4_f : (Eq (h2.At hp) ⋆ ArrSet h2 defExtractArrs vs4 ⋆
                    F hp h2 vs4 ⋆ R) m4 := by
                  have hF4 : ∀ m_f, F hp h2 vs3 m_f → F hp h2 vs4 m_f := fun m_f hmf =>
                    @hOps.pres_work hp h2 vs3 vs3.tmp_lits vs3.wsort vs3.tarjan_mark scr4 m_f
                      rfl rfl rfl hlen4 hmf
                  rw [arrSet_carve_extract_scr]
                  have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
                  rw [hsp2]
                  have h_arr_eq : ArrSet h2 extractNonScrArrs vs4 =
                      ArrSet h2 extractNonScrArrs vs3 := by
                    refine ArrSet.congr_vals fun a ha => ?_
                    cases a <;> first | rfl | exact absurd ha (by decide)
                  rw [h_arr_eq]
                  have hm4'' : (F hp h2 vs4 ⋆ (Eq (h2.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆
                      ArrSet h2 extractNonScrArrs vs3 ⋆ R)) m4 := sep_mono hF4 (by framecalc)
                  framecalc
                have hmv4 : scr4[fkhMaxV]? = some mv_s := by
                  rw [hhi4 fkhMaxV (by decide), hmv3]
                have honc4 : scr4[fkhOrigNc]? = some nc := by
                  rw [hhi4 fkhOrigNc (by decide), honc3]
                have hnc4 : nc.toNat ≤ (scr4[fkhNc]?.getD 0#32).toNat := by
                  rw [hhi4 fkhNc (by decide)]; exact hnc3
                have hnv4 : scr4[fkhNv]? = vs.scratch_buf[fkhNv]? := by
                  rw [hhi4 fkhNv (by decide),
                    hag23' fkhNv (by unfold fkhNv; unfold m8MinCap at hcap; omega)
                      (Or.inl (by unfold fkhNv; omega)),
                    hnv_s,
                    hag1 fkhNv (by unfold fkhNv; unfold m8MinCap at hcap; omega)
                      (Or.inl (by unfold fkhNv; omega))]
                obtain ⟨hinv4, hcu4, hmap4⟩ :=
                  fc_dk6_of_pres_ge4132 hinv3 hcu3 hmap3 hlen4 hhi4
                refine hQ r fuel' scr4 m4 (defArrLensOk_set_scr hlen hlen4_cap) htmk hfuel hr_eq
                  (fun _ => ⟨hinv4.1, hmv4, honc4, hnc4, hnv4, hinv4, hcu4, hcov4, hmap4⟩)
                  ?_ ?_ hm4_f
                · intro i hi
                  rw [hlo4 i hi,
                    hag23' i (by unfold m8PosMask at hi; unfold m8MinCap at hcap; omega)
                      (Or.inl (by unfold m8PosMask at hi; omega)), hpre0_2 i hi]
                · intro i h1 h2
                  rw [hhi4 i h1,
                    hag23' i (by unfold fidK6Base at h2; unfold m8MinCap at hcap; omega)
                      (Or.inl (by unfold fidK6Base at h2; omega)), hpre1_2 i h1 h2]

/-! ## 3. Full Post-Loop Driver -/

private theorem fc_init_guards_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {triv_unit nv nc : BitVec 32} {abort : Bool}
    {K_triv K_solve : Expr Val Cont [i64]} {m : Mem 64}
    (hTriv : triv_unit ≠ 4294967295#32 → wp Γ Q X K_triv m)
    (hRetZero : Q (0#64, ()) m)
    (hSolve : nv ≠ 0#32 → wp Γ Q X K_solve m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
        (Arg.var triv_unit, Arg.imm 4294967295, ())) fun p_73 =>
      Expr.jnz (Arg.var p_73.fst) K_triv
        (Expr.jnz (Arg.var abort) (Expr.ret (Arg.imm (t := i64) 0, ()))
          (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var nv, Arg.imm 0, ()))
            fun p_74 =>
          Expr.jnz (Arg.var p_74.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
            (Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var nc, Arg.imm 2, ()))
              fun p_75 =>
            Expr.jnz (Arg.var p_75.fst) (Expr.ret (Arg.imm (t := i64) 0, ())) K_solve)))) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hTriv (by assumption)
    · ftactic => exact hSolve (by assumption)

public theorem fc_init_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefExtractFrameOps F)
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith F))
    (hSolve : Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith F))
    (hCore : Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat} {tmp wsort tmk scr : List (BitVec 32)}
    {mv_s mv4 mv2 o_rsn o_qprev o_qnext o_qst o_flags o_vals o_whead
      o_cl_off o_cl_meta o_cl_aux o_wtail o_arena acap_s nv nc alen n_units triv_unit tick_lim :
      BitVec 32}
    {abort : Bool}
    (hb : DefHdrBounds h) (hlen0 : DefArrLensOk h defExtractArrs vs)
    (hcap : m8MinCap ≤ h.scratch_cap.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hacap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (ho1 : o_rsn = 4224#32 + mv_s) (ho2 : o_qprev = 4224#32 + 2#32 * mv_s)
    (ho3 : o_qnext = 4224#32 + 3#32 * mv_s) (ho4 : o_qst = 4224#32 + 4#32 * mv_s)
    (ho6 : o_flags = 4224#32 + 6#32 * mv_s) (ho9 : o_vals = 4224#32 + 9#32 * mv_s)
    (ho11 : o_whead = 4224#32 + 11#32 * mv_s) (ho29 : o_cl_off = 4224#32 + 29#32 * mv_s)
    (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s) (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (ho45 : o_wtail = 4224#32 + 45#32 * mv_s) (ho47 : o_arena = 4224#32 + 47#32 * mv_s)
    (htmp : tmp.length = h.max_vars.toNat) (hwsort : wsort.length = 2 * h.max_vars.toNat)
    (htmk : tmk.length = 2 * h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnc_le : nc.toNat ≤ 2 * mv_s.toNat)
    (halen_le : alen.toNat ≤ acap_s.toNat)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat wsort tmk)
    (htriv : FcTrivOk vs.arena vs.scratch_buf v_var np nn triv_unit)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk vs.arena vs.scratch_buf v_var np nn mv_s.toNat nv.toNat nc.toNat
      n_units.toNat wsort scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = vs.scratch_buf[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = vs.scratch_buf[i]?)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ F hp h vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (fuel' : BitVec 64)
      (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := h.set_fuel fuel'
      let vs' :=
        { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
      DefArrLensOk h' defExtractArrs vs' → TmkZeroArr tmk' h.cur_vars.toNat →
      fuel'.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 1#64 →
        let mv := (scr'[fkhMaxV]?.getD 0#32).toNat
        FidK6BufOk scr' ∧
        0 < (scr'[fkhNv]?.getD 0#32).toNat ∧
        (scr'[fkhNv]?.getD 0#32).toNat ≤ mv ∧
        (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
        (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
        DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
        ∃ exp : Nat → Nat,
          DefK6OrigMapped vs.arena vs.scratch_buf v_var np nn exp scr') →
      (r = 2#64 → DefK6TrivOk vs.arena vs.scratch_buf scr' v_var np nn) →
      (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (fcTmkClearExpr h.wsort h.tarjan_mark nv
        (Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl)
          (Arg.var triv_unit, Arg.imm 4294967295, ())) fun p_73 =>
        Expr.jnz (Arg.var p_73.fst) (fcTrivUnitExpr h.scratch_buf triv_unit)
          (Expr.jnz (Arg.var abort) (Expr.ret (Arg.imm (t := i64) 0, ()))
            (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var nv, Arg.imm 0, ()))
              fun p_74 =>
            Expr.jnz (Arg.var p_74.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
              (Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var nc, Arg.imm 2, ()))
                fun p_75 =>
              Expr.jnz (Arg.var p_75.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (fcScalarsExpr h.scratch_buf mv_s mv4 mv2 acap_s nv nc alen n_units tick_lim
                  (fcInitVarsExpr h.scratch_buf nv o_rsn o_qprev o_qnext o_qst o_flags
                    (fcInitLitsExpr h.scratch_buf nv o_vals o_whead o_wtail
                      (fcWatchSolveExpr hp h.scratch_buf nc tick_lim
                        o_cl_off o_cl_meta o_cl_aux o_arena))))))))) m := by
  have hcur_le := hb.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * Ref.dimacsBound := hb.max_vars_lt
  have hsc_lt : h.scratch_cap.toNat < Ref.dimacsBound := hb.scratch_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hm_clr : (array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits tmp ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf scr ⋆
        F hp h vs ⋆ R)) m := by framecalc
  refine fc_tmk_clear_wp (by omega) (by omega) (by omega) (by omega) htreg hm_clr ?_
  intro tmk1 m1 htmk1_len htmk1_z hm1
  have htmk1_mv : tmk1.length = 2 * h.max_vars.toNat := by rw [htmk1_len, htmk]
  have hscr_lt : scr.length < 2 ^ 30 := by omega
  have hpack : ∀ (scr_f : List (BitVec 32)) (m_f : Mem 64),
      scr_f.length = h.scratch_cap.toNat →
      (array (t := i32) h.scratch_buf scr_f ⋆
        (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits tmp ⋆
          array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.wsort wsort ⋆
          array (t := i32) h.tarjan_mark tmk1 ⋆ F hp h vs ⋆ R)) m_f →
      let vs_f := { vs with tmp_lits := tmp, wsort := wsort, tarjan_mark := tmk1,
                            scratch_buf := scr_f }
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs_f ⋆ F hp h vs_f ⋆ R) m_f := by
    intro scr_f m_f hlen_f hm_f
    let vs_f : ArrVals := { vs with tmp_lits := tmp, wsort := wsort, tarjan_mark := tmk1,
                                    scratch_buf := scr_f }
    have hF_f : ∀ mf, F hp h vs mf → F hp h vs_f mf := fun mf hmf =>
      hOps.pres_work (by rw [htmp]; exact (hlen0 .tmp_lits (by decide)).symm)
        (by rw [hwsort]; exact (hlen0 .wsort (by decide)).symm)
        (by rw [htmk1_mv]; exact (hlen0 .tarjan_mark (by decide)).symm)
        (by rw [hlen_f]; exact (hlen0 .scratch_buf (by decide)).symm) hmf
    dsimp only
    rw [arrSet_defExtract_unfold]
    have hm_f'' : (F hp h vs_f ⋆ (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆
        array (t := i32) h.scratch_buf scr_f ⋆ R)) m_f := sep_mono hF_f (by framecalc)
    dsimp only [vs_f] at hm_f'' ⊢
    framecalc
  let P1 : Mem 64 → Prop := array (t := i32) h.scratch_buf scr ⋆
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.wsort wsort ⋆
      array (t := i32) h.tarjan_mark tmk1 ⋆ F hp h vs ⋆ R)
  have hp1_m : P1 m1 := by dsimp only [P1]; framecalc
  clear hm1 hm_clr hm
  have hlen_w : DefArrLensOk h defExtractArrs
      { vs with tmp_lits := tmp, wsort := wsort, tarjan_mark := tmk1, scratch_buf := scr } :=
    defArrLensOk_set_extract_work hlen0 htmp hwsort htmk1_mv hscr
  have hSolveBranch : nv ≠ 0#32 →
      wp Γ Q X (fcScalarsExpr h.scratch_buf mv_s mv4 mv2 acap_s nv nc alen n_units tick_lim
        (fcInitVarsExpr h.scratch_buf nv o_rsn o_qprev o_qnext o_qst o_flags
          (fcInitLitsExpr h.scratch_buf nv o_vals o_whead o_wtail
            (fcWatchSolveExpr hp h.scratch_buf nc tick_lim
              o_cl_off o_cl_meta o_cl_aux o_arena)))) m1 := fun hnv_nz => by
    refine fc_scalars_wp (by omega) hp1_m ?_
    intro scr_sc m_sc hlen_sc hpre_sc hhi_sc h4192_sc h4193_sc h4194_sc
      h4195_sc h4197_sc h4199_sc h4206_sc h4207_sc h4211_sc h4214_sc hm_sc
    refine fc_init_vars_wp hmv_hi (by omega) hnv_le ho1 ho2 ho3 ho4 ho6 hm_sc ?_
    intro scr_v m_v hlen_v hag_v hvars_v hm_v
    refine fc_init_lits_wp hmv_hi (by omega) (by omega) hnv_le ho9 ho11 ho45 hm_v ?_
    intro scr_l m_l hlen_l hag_l hlits_l hm_l
    have hlen_l_cap : scr_l.length = h.scratch_cap.toNat := by
      rw [hlen_l, hlen_v, hlen_sc, hscr]
    have hag_sem : ∀ idx,
        ((4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr_l[idx]? = scr[idx]? := fun idx hbd => by
      by_cases hlt : idx < scr.length
      · have hbd' : idx < 4224 + 9 * mv_s.toNat ∨
            (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
            4224 + 47 * mv_s.toNat ≤ idx := by
          rcases hbd with ⟨h1, h2⟩ | h
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h)
        rw [hag_l idx (by omega) hbd',
          hag_v idx (by omega) (Or.inr (by rcases hbd with ⟨h1, _⟩ | h <;> omega)),
          hhi_sc idx (by rcases hbd with ⟨h1, _⟩ | h <;> omega)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hcls_l : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr_l :=
      fc_clsOk_frame hcls fun idx h1 h2 => hag_sem idx (Or.inl ⟨h1, by omega⟩)
    have hsem_l : FcSemClsOk vs.arena vs.scratch_buf v_var np nn mv_s.toNat nv.toNat nc.toNat
        n_units.toNat wsort scr_l :=
      fc_semClsOk_frame hsem hag_sem (by omega) (by have := hcls.2.2; omega)
    have h4192_l : scr_l[fkhNv]? = some nv := by
      rw [hag_l fkhNv (by unfold fkhNv; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNv; omega)),
        hag_v fkhNv (by unfold fkhNv; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNv; omega)),
        h4192_sc]
    have h4193_l : scr_l[fkhNc]? = some nc := by
      rw [hag_l fkhNc (by unfold fkhNc; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNc; omega)),
        hag_v fkhNc (by unfold fkhNc; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNc; omega)),
        h4193_sc]
    have h4194_l : scr_l[fkhOrigNc]? = some nc := by
      rw [hag_l fkhOrigNc (by unfold fkhOrigNc; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhOrigNc; omega)),
        hag_v fkhOrigNc (by unfold fkhOrigNc; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhOrigNc; omega)),
        h4194_sc]
    have h4195_l : scr_l[fkhLvl]? = some 0#32 := by
      rw [hag_l fkhLvl (by unfold fkhLvl; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhLvl; omega)),
        hag_v fkhLvl (by unfold fkhLvl; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhLvl; omega)),
        h4195_sc]
    have h4197_l : scr_l[fkhTrlEnd]? = some 0#32 := by
      rw [hag_l fkhTrlEnd (by unfold fkhTrlEnd; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhTrlEnd; omega)),
        hag_v fkhTrlEnd (by unfold fkhTrlEnd; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhTrlEnd; omega)),
        h4197_sc]
    have h4199_l : scr_l[fkhIncons]? = some 0xFFFFFFFF#32 := by
      rw [hag_l fkhIncons (by unfold fkhIncons; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhIncons; omega)),
        hag_v fkhIncons (by unfold fkhIncons; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhIncons; omega)),
        h4199_sc]
    have h4206_l : scr_l[fkhAlen]? = some alen := by
      rw [hag_l fkhAlen (by unfold fkhAlen; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhAlen; omega)),
        hag_v fkhAlen (by unfold fkhAlen; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhAlen; omega)),
        h4206_sc]
    have h4207_l : scr_l[fkhAcap]? = some acap_s := by
      rw [hag_l fkhAcap (by unfold fkhAcap; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhAcap; omega)),
        hag_v fkhAcap (by unfold fkhAcap; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhAcap; omega)),
        h4207_sc]
    have h4211_l : scr_l[fkhNunits]? = some n_units := by
      rw [hag_l fkhNunits (by unfold fkhNunits; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNunits; omega)),
        hag_v fkhNunits (by unfold fkhNunits; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhNunits; omega)),
        h4211_sc]
    have h4214_l : scr_l[fkhMaxV]? = some mv_s := by
      rw [hag_l fkhMaxV (by unfold fkhMaxV; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhMaxV; omega)),
        hag_v fkhMaxV (by unfold fkhMaxV; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold fkhMaxV; omega)),
        h4214_sc]
    have hok_l : FidK6BufOk scr_l :=
      fc_bufOk_of_init hmv_lo hmv_hi (by omega) (by omega)
        h4193_l h4206_l h4207_l h4214_l (by omega) halen_le hcls_l
    have hvars_l : ∀ u < nv.toNat,
        scr_l[4224 + u]?.getD 0#32 = 0#32 ∧
        scr_l[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr_l[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32 := fun u hu => by
      rw [hag_l _ (by omega) (Or.inl (by omega)), hag_l _ (by omega) (Or.inl (by omega)),
        hag_l _ (by omega) (Or.inl (by omega))]
      exact hvars_v u hu
    have hinit_l := fc_defK6_of_init h4214_l h4192_l h4193_l h4194_l h4195_l h4197_l h4199_l
      h4206_l h4211_l hnv_le hnc_le hcls_l hsem_l hvars_l hlits_l
    have hpre0_l : ∀ i < m8PosMask, scr_l[i]? = vs.scratch_buf[i]? := fun i hi => by
      rw [hag_l i (by unfold m8PosMask at hi; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold m8PosMask at hi; omega)),
        hag_v i (by unfold m8PosMask at hi; unfold m8MinCap at hcap; omega)
          (Or.inl (by unfold m8PosMask at hi; omega)),
        hpre_sc i (by unfold m8PosMask at hi; omega), hpre0 i hi]
    have hpre1_l : ∀ i, 4132 ≤ i → i < fidK6Base → scr_l[i]? = vs.scratch_buf[i]? :=
      fun i h1 h2 => by
        rw [hag_l i (by unfold fidK6Base at h2; unfold m8MinCap at hcap; omega)
            (Or.inl (by unfold fidK6Base at h2; omega)),
          hag_v i (by unfold fidK6Base at h2; unfold m8MinCap at hcap; omega)
            (Or.inl (by unfold fidK6Base at h2; omega)),
          hpre_sc i h2, hpre1 i h1 h2]
    have haux_l : ∀ cid < nc.toNat,
        let raw := scr_l[4224 + 37 * mv_s.toNat + cid]?.getD 0#32
        raw.toNat < 4096 ∧ (raw &&& 2047#32).toNat < 2001 := fun cid hcid => by
      have hc' := hcls_l.2.1 cid hcid
      exact ⟨hc'.2.2.1, hc'.2.2.2⟩
    exact fc_watch_solve_wp hOps hWatch hSolve hCore
      (defArrLensOk_set_extract_work hlen0 htmp hwsort htmk1_mv hlen_l_cap)
      hcap htmk1_z hmv_lo hmv_hi ho29 ho33 ho37 ho47 hok_l
      h4193_l h4194_l h4214_l haux_l
      ⟨hinit_l.1, hinit_l.2.1, by rw [h4192_l, Option.getD_some]; exact hinit_l.2.2.1,
        hinit_l.2.2.2.1, hinit_l.2.2.2.2.1, hinit_l.2.2.2.2.2⟩
      hpre0_l hpre1_l (hpack scr_l m_l hlen_l_cap hm_l)
      (fun r fuel' scr' m' hl' ht' hf' hr_eq h1_eq hp0' hp1' hm' =>
        hQ r fuel' tmp wsort tmk1 scr' m' hl' ht' hf'
          (by rcases hr_eq with rfl | rfl <;> simp)
          (fun hr1 => by
            obtain ⟨hok', hmv', honc', hnc', hnv', hinv', hcu', hcov', hmap'⟩ := h1_eq hr1
            dsimp only
            rw [hmv', honc', hnv', h4192_l, Option.getD_some, Option.getD_some]
            have hnv_pos : 0 < nv.toNat := by grind
            exact ⟨hok', hnv_pos, hnv_le, hnc_le, hnc', hinv', hcu', hcov',
              ⟨fun k => (wsort[k]?.getD 0#32).toNat, hmap'⟩⟩)
          (fun hr2 => by rcases hr_eq with rfl | rfl <;> cases hr2)
          hp0' hp1' hm')
  refine fc_init_guards_wp (fun hne => ?_) ?_ hSolveBranch
  · refine fc_triv_unit_wp (by omega) hscr_lt hne htriv hp1_m ?_
    intro scr' m' hlen' hlo' hhi' htriv_ok hm'
    have hlen'_cap : scr'.length = h.scratch_cap.toNat := by rw [hlen', hscr]
    exact hQ 2#64 h.fuel tmp wsort tmk1 scr' m'
      (defArrLensOk_set_extract_work hlen0 htmp hwsort htmk1_mv hlen'_cap)
      htmk1_z (Nat.le_refl _) (Or.inr (Or.inr rfl))
      (fun h1 => absurd h1 (by decide))
      (fun _ => htriv_ok)
      (fun i hi => by rw [hlo' i hi, hpre0 i hi])
      (fun i h1 h2 => by rw [hhi' i h1, hpre1 i h1 h2])
      (hpack scr' m' hlen'_cap hm')
  · exact hQ 0#64 h.fuel tmp wsort tmk1 scr m1 hlen_w htmk1_z (Nat.le_refl _)
      (Or.inl rfl) (fun h1 => absurd h1 (by decide)) (fun h2 => absurd h2 (by decide))
      hpre0 hpre1 (hpack scr m1 hscr hp1_m)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
