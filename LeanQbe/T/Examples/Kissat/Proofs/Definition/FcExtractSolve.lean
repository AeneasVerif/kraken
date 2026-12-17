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
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff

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
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

@[expose] public noncomputable def fcCoreBitmapExpr (scrPtr : BitVec 64)
    (o_cl_meta o_cl_aux : BitVec 32) :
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

@[expose] public noncomputable def fcWatchSolveExpr (hp scrPtr : BitVec 64)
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

/-! ## 2. Pure Bounds, Scratch-Preservation & C0 Step Micro-Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem ge4132_k1 {a : Nat} : 4132 ≤ 4224 + a :=
  Nat.le_trans (d_true rfl) (Nat.le_add_right _ _)

private theorem ge4132_k2 {a b : Nat} : 4132 ≤ 4224 + a + b :=
  Nat.le_trans ge4132_k1 (Nat.le_add_right _ _)

private theorem ge4132_k3 {a b c : Nat} : 4132 ≤ 4224 + a + b + c :=
  Nat.le_trans ge4132_k2 (Nat.le_add_right _ _)

private theorem emp_arr_in {A R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ R) m) :
    (emp ⋆ A ⋆ R) m := by rwa [emp_sep]

private theorem emp_arr_out {A R : Mem 64 → Prop} {m : Mem 64} (h : (emp ⋆ A ⋆ R) m) :
    (A ⋆ R) m := by rwa [emp_sep] at h

private theorem scr_jnz_uge_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X e₁ m) (hf : a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => ht (d_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem scr_jnz_ne_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X e₁ m) (hf : a = b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var a, Arg.imm b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => ht (bne_iff_ne.mp h)) (fun h => hf (bne_eq_false_iff_eq.mp h))

private theorem pres_lt4224 {scr scr' : List (BitVec 32)} {B i : Nat}
    (hcap : m8MinCap ≤ scr.length) (hB : 4224 ≤ B) (hi : i < 4224)
    (hag : ∀ idx < scr.length, idx < B → scr'[idx]? = scr[idx]?) :
    scr'[i]? = scr[i]? :=
  hag i (Nat.lt_of_lt_of_le hi (Nat.le_trans (d_true rfl) hcap)) (Nat.lt_of_lt_of_le hi hB)

private theorem mul2_add1_div2 (n : Nat) : (2 * n + 1) / 2 = n := by
  have h := Nat.add_mul_div_left 1 n (d_true rfl : 0 < 2)
  rwa [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h

private theorem fc_mask_or_bit_ne0 (cur : BitVec 32) (b : Nat) (hb : b < 32) :
    (cur ||| (1#32 <<< b)) ≠ 0#32 := by
  intro h
  have h1 := congrArg (fun x : BitVec 32 => x.getLsbD b) h
  simp [hb] at h1

private theorem mask_widx_props {pm rawv : BitVec 32}
    (hpm : (pm = 4002#32 ∧ rawv.toNat / 2048 = 0) ∨ (pm = 4066#32 ∧ rawv.toNat / 2048 ≠ 0)) :
    let widx := (pm + ((rawv &&& 2047#32) >>> (5 : Nat))).toNat
    4002 ≤ widx ∧ widx < 4130 ∧
      widx = (if rawv.toNat / 2048 = 0 then m8PosMask else m8NegMask) +
        (rawv.toNat % 2048) / 32 := by
  have hand : (rawv &&& 2047#32).toNat = rawv.toNat % 2048 := by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hshr : ((rawv &&& 2047#32) >>> (5 : Nat)).toNat = (rawv.toNat % 2048) / 32 := by
    rw [BitVec.toNat_ushiftRight, hand, Nat.shiftRight_eq_div_pow]
  have hlt64 : (rawv.toNat % 2048) / 32 < 64 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (d_true rfl))
  dsimp only
  rcases hpm with ⟨hp, hs0⟩ | ⟨hp, hs1⟩
  · rw [hp, ite_eq_left hs0, BitVec.toNat_add, hshr,
      show (4002#32 : BitVec 32).toNat = m8PosMask from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hlt64 m8PosMask) (d_true rfl))]
    exact ⟨Nat.le_add_right _ _,
      Nat.lt_trans (Nat.add_lt_add_left hlt64 m8PosMask) (d_true rfl), rfl⟩
  · rw [hp, ite_eq_right hs1, BitVec.toNat_add, hshr,
      show (4066#32 : BitVec 32).toNat = m8NegMask from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hlt64 m8NegMask) (d_true rfl))]
    exact ⟨Nat.le_trans (d_true rfl) (Nat.le_add_right _ _),
      Nat.add_lt_add_left hlt64 m8NegMask, rfl⟩

private theorem m8_mask_slot_lt4130 (eid : Nat) :
    (if eid / 2048 = 0 then m8PosMask else m8NegMask) + (eid % 2048) / 32 < 4130 := by
  have h64 : (eid % 2048) / 32 < 64 := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (d_true rfl))
  by_cases h0 : eid / 2048 = 0
  · rw [ite_eq_left h0]; exact Nat.lt_trans (Nat.add_lt_add_left h64 m8PosMask) (d_true rfl)
  · rw [ite_eq_right h0]; exact Nat.add_lt_add_left h64 m8NegMask

/-! ## 3. Core Bitmap & Watch/Solve WP Lemmas -/

private theorem fc_dk6_wchain_congr {scr scr' : List (BitVec 32)} {mv : Nat}
    (hge : ∀ i, 4132 ≤ i → scr'[i]? = scr[i]?)
    {w : BitVec 32} {ws : List Nat} (hc : DefK6WChain scr mv w ws) :
    DefK6WChain scr' mv w ws := by
  induction hc with
  | nil => exact DefK6WChain.nil
  | cons hw _ ih =>
    apply DefK6WChain.cons hw
    rw [hge _ ge4132_k2]; exact ih

private theorem fc_dk6_of_pres_ge4132 {ar scr0 scr scr' : List (BitVec 32)}
    {v np nn : Nat} {exp : Nat → Nat}
    (hinv : DefK6Inv scr) (hcu : DefK6CoreUnsat scr)
    (hmap : DefK6OrigMapped ar scr0 v np nn exp scr)
    (hlen : scr'.length = scr.length)
    (hge : ∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) :
    DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6OrigMapped ar scr0 v np nn exp scr' := by
  obtain ⟨hok, hcl, hun, ⟨chains, hwat⟩, htrl, hfl⟩ := hinv
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hge fkhMaxV (d_true rfl)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hge fkhNv (d_true rfl)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hge fkhNc (d_true rfl)
  have honc' : scr'[fkhOrigNc]? = scr[fkhOrigNc]? := hge fkhOrigNc (d_true rfl)
  have hal' : scr'[fkhAlen]? = scr[fkhAlen]? := hge fkhAlen (d_true rfl)
  have hac' : scr'[fkhAcap]? = scr[fkhAcap]? := hge fkhAcap (d_true rfl)
  have hnu' : scr'[fkhNunits]? = scr[fkhNunits]? := hge fkhNunits (d_true rfl)
  have hlv' : scr'[fkhLvl]? = scr[fkhLvl]? := hge fkhLvl (d_true rfl)
  have hte' : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]? := hge fkhTrlEnd (d_true rfl)
  have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? := hge fkhIncons (d_true rfl)
  have hg1 : ∀ a, scr'[4224 + a]? = scr[4224 + a]? := fun _ => hge _ ge4132_k1
  have hg2 : ∀ a b, scr'[4224 + a + b]? = scr[4224 + a + b]? := fun _ _ => hge _ ge4132_k2
  have hg3 : ∀ a b c, scr'[4224 + a + b + c]? = scr[4224 + a + b + c]? :=
    fun _ _ _ => hge _ ge4132_k3
  have hok' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' hal' hac' fun _ _ =>
      ⟨hg2 _ _, congrArg (· &&& 0xFFFF#32) (congrArg (Option.getD · 0#32) (hg2 _ _)),
       congrArg (· &&& 0x40000000#32) (congrArg (Option.getD · 0#32) (hg2 _ _)), hg2 _ _⟩
  have hdk_eq : ∀ c,
      dk6Off scr' c = dk6Off scr c ∧ dk6Sz scr' c = dk6Sz scr c ∧
      dk6End scr' c = dk6End scr c ∧ dk6IsLrn scr' c = dk6IsLrn scr c ∧
      dk6Aux scr' c = dk6Aux scr c ∧
      (∀ k, dk6Lit scr' c k = dk6Lit scr c k) ∧
      (∀ j, dk6Ant scr' c j = dk6Ant scr c j) := fun c =>
    ⟨by unfold dk6Off; dsimp only; rw [hmv', hg2],
     by unfold dk6Sz dk6Meta; dsimp only; rw [hmv', hg2],
     by simp only [dk6End, dk6Off, dk6Sz, dk6Aux, dk6Meta, hmv',
       hg2 (29 * _) c, hg2 (33 * _) c, hg2 (37 * _) c]; rfl,
     by unfold dk6IsLrn dk6Meta; dsimp only; rw [hmv', hg2],
     by unfold dk6Aux; dsimp only; rw [hmv', hg2],
     fun k => by unfold dk6Lit dk6Off; dsimp only; rw [hmv', hg2, hg3],
     fun j => by
       unfold dk6Ant dk6Off dk6Sz dk6Meta; dsimp only
       rw [hmv', hg2, hg2, hge _ (Nat.le_trans ge4132_k3 (Nat.le_add_right _ _))]⟩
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
        rw [hant] at hk hvk; have hda := hdk_eq (dk6Ant scr c j)
        exact ⟨k, by rw [← hda.2.1]; exact hk, by rw [← hda.2.2.2.2.2.1]; exact hvk⟩
      obtain ⟨k, hk, hvk⟩ := ha2 β hsat0
      exact ⟨k, by rw [hsz]; exact hk, by rw [hlit]; exact hvk⟩
    · rw [hnc'] at h2; rw [(hdk_eq c1).2.2.1, (hdk_eq c2).1]; exact hcl.2.2.2 c1 c2 h12 h2
  have hun' : DefK6UnitsOk scr' := by
    refine ⟨by rw [hnu', hmv']; exact hun.1, fun ui hui => ?_⟩
    rw [hnu'] at hui; dsimp only; rw [hmv', hg2, hnc', (hdk_eq _).2.1]; exact hun.2 ui hui
  have hwat' : DefK6WatchesOkWith scr' chains := by
    refine ⟨by rw [hnv']; exact hwat.1, hwat.2.1,
      fun l hl => by
        rw [hnv'] at hl; rw [hmv', hg2, hg2]
        exact ⟨fc_dk6_wchain_congr hge (hwat.2.2.1 l hl).1, (hwat.2.2.1 l hl).2⟩,
      fun l hl w hw => by
        rw [hnv'] at hl
        rw [hnc', (hdk_eq _).2.1, (hdk_eq _).2.2.2.2.2.1, (hdk_eq _).2.2.2.2.2.1, hmv', hg2]
        exact hwat.2.2.2.1 l hl w hw,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => by
        rw [hnv'] at hl1 hl2; rw [(hdk_eq _).2.2.2.2.2.1, (hdk_eq _).2.2.2.2.2.1]
        exact hwat.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv⟩
  have htrl' : DefK6TrailOk scr' := by
    unfold DefK6TrailOk DefK6TrailOkAt at htrl ⊢
    rw [hmv', hnv', hnc', hlv', hte', hinc']
    refine ⟨htrl.1, htrl.2.1,
      fun l hl => by rw [hg2]; exact htrl.2.2.1 l hl,
      fun l hl => by rw [hg2, hg2]; exact htrl.2.2.2.1 l hl,
      fun l hl => by
        rw [hg2]
        exact ⟨fun hne => let ⟨i, hi, heq⟩ := (htrl.2.2.2.2.1 l hl).mp hne
          ⟨i, hi, by rw [hg2]; exact heq⟩,
          fun ⟨i, hi, heq⟩ => (htrl.2.2.2.2.1 l hl).mpr ⟨i, hi, by rwa [hg2] at heq⟩⟩,
      fun i hi => by dsimp only; rw [hg2, hg2, hg2, hg1]; exact htrl.2.2.2.2.2.1 i hi,
      fun i j hij hj => by dsimp only; rw [hg2, hg2, hg1, hg1]; exact htrl.2.2.2.2.2.2.1 i j hij hj,
      fun u hu hv0 => by rw [hg2] at hv0; rw [hg1, hg2]; exact htrl.2.2.2.2.2.2.2.1 u hu hv0,
      fun i j hji hi => by
        dsimp only; rw [hg2, hg2, hg1, hg1, hg2]; exact htrl.2.2.2.2.2.2.2.2.1 i j hji hi,
      fun i hi => by
        dsimp only; rw [hg2, hg2, hg1]
        rcases htrl.2.2.2.2.2.2.2.2.2.1 i hi with hr0 | ⟨hrc, ⟨k, hk, hkl⟩, hall⟩
        · exact Or.inl hr0
        · refine Or.inr ⟨hrc, ⟨k, by rw [(hdk_eq _).2.1]; exact hk,
            by rw [(hdk_eq _).2.2.2.2.2.1]; exact hkl⟩, fun k hk hne => ?_⟩
          rw [(hdk_eq _).2.1] at hk; rw [(hdk_eq _).2.2.2.2.2.1] at hne
          obtain ⟨j, hj, hjl⟩ := hall k hk hne
          exact ⟨j, hj, by rw [hg2, (hdk_eq _).2.2.2.2.2.1]; exact hjl⟩,
      fun hne => by
        obtain ⟨hinc_lt, hall⟩ := htrl.2.2.2.2.2.2.2.2.2.2 hne
        refine ⟨hinc_lt, fun k hk => ?_⟩
        rw [(hdk_eq _).2.1] at hk; rw [(hdk_eq _).2.2.2.2.2.1]
        obtain ⟨j, hj, hjl, hlv0⟩ := hall k hk
        exact ⟨j, hj, by rw [hg2]; exact hjl, by rw [hg1]; exact hlv0⟩⟩
  have hfl' : DefK6FlagsClean scr' := fun u hu => by
    rw [hnv'] at hu; rw [hmv', hg2]; exact hfl u hu
  have hcu' : DefK6CoreUnsat scr' := fun β hsat => hcu β fun cid hcid hcore => by
    have hcore' : dk6IsCore scr' cid := by
      unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢; rw [hmv', hg2]; exact hcore
    obtain ⟨k, hk, hvk⟩ := hsat cid (by rw [honc']; exact hcid) hcore'
    exact ⟨k, by rw [← (hdk_eq cid).2.1]; exact hk, by rw [← (hdk_eq cid).2.2.2.2.2.1]; exact hvk⟩
  have hmap' : DefK6OrigMapped ar scr0 v np nn exp scr' :=
    dk6_origMapped_of_origPres hmap
      ⟨honc', hmv', fun c _ =>
        ⟨(hdk_eq c).2.2.2.2.1, (hdk_eq c).2.1,
         fun k hk => ⟨k, by rw [(hdk_eq c).2.1]; exact hk, (hdk_eq c).2.2.2.2.2.1 k⟩⟩⟩
  exact ⟨⟨hok', hcl', hun', ⟨chains, hwat'⟩, htrl', hfl'⟩, hcu', hmap'⟩

private theorem flatten_set_append_sub {cs : List (List Nat)} {idx : Nat} {extra : List Nat}
    {x : Nat} (hx : x ∈ (cs.set idx (cs[idx]?.getD [] ++ extra)).flatten) :
    x ∈ cs.flatten ∨ x ∈ extra := by
  obtain ⟨ys, hys, hxy⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hys
  rw [List.length_set] at hi
  by_cases heq : idx = i
  · subst heq; rw [List.getElem_set_self] at hget; subst hget
    rcases List.mem_append.mp hxy with ha | hb
    · rw [List.getElem?_eq_getElem hi, Option.getD_some] at ha
      exact Or.inl (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, ha⟩)
    · exact Or.inr hb
  · rw [List.getElem_set_ne heq] at hget
    exact Or.inl (List.mem_flatten.mpr ⟨ys, hget ▸ List.getElem_mem hi, hxy⟩)

private theorem fc_dk6WatchChains_flatten_lt {chains : List (List Nat)} {l0 l1 cid : Nat}
    (hlt : ∀ w ∈ chains.flatten, w / 2 < cid) :
    ∀ w ∈ (dk6WatchChains chains l0 l1 cid).flatten, w / 2 < cid + 1 := by
  intro w hw
  rcases flatten_set_append_sub hw with h1 | h2
  · rcases flatten_set_append_sub h1 with h3 | h4
    · exact Nat.lt_succ_of_lt (hlt w h3)
    · rw [List.mem_singleton.mp h4]
      exact n_div2_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self cid) (d_true rfl))
  · rw [List.mem_singleton.mp h2]
    exact n_div2_lt (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (d_true rfl) _)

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
  have hge : ∀ i, 4132 ≤ i → scr3[i]? = scr2[i]? :=
    fun _ hi => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hw_lt hi))
  have haux_e : dk6Aux scr3 cid = dk6Aux scr2 cid := by
    unfold dk6Aux; dsimp only; rw [hge fkhMaxV (d_true rfl), hge _ ge4132_k2]
  have hcor_e : dk6IsCore scr2 cid := by
    unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢
    rw [hge fkhMaxV (d_true rfl), hge _ ge4132_k2] at hcore; exact hcore
  dsimp only; rw [haux_e]
  by_cases hcur : cid < pc.toNat
  · obtain ⟨hix, hnz⟩ := hcov2 cid hcur hcor_e
    refine ⟨hix, ?_⟩
    by_cases hsame : widx = (if dk6Aux scr2 cid / 2048 = 0 then m8PosMask else m8NegMask) +
        dk6Aux scr2 cid % 2048 / 32
    · rw [← hsame, List.getElem?_set_self hw_len, Option.getD_some]; exact hbit _
    · rw [List.getElem?_set_ne hsame]; exact hnz
  · have heq := n_eq_of_lt_succ hcid hcur
    subst heq
    have haux_pc : dk6Aux scr2 pc.toNat = rawv.toNat := by
      unfold dk6Aux; dsimp only
      rw [hmv, Option.getD_some, List.getElem?_eq_getElem hl37, Option.getD_some, hraw]
    rw [haux_pc, ← hw_nat, List.getElem?_set_self hw_len, Option.getD_some]
    exact ⟨Nat.mod_lt _ (d_true rfl), hbit _⟩

private theorem set_4130_4131_cov {scr2 : List (BitVec 32)} (hcov : DefK6MaskCoversCore scr2) :
    DefK6MaskCoversCore ((scr2.set 4130 1#32).set 4131 1#32) := by
  intro cid hcid hcore
  have hne : ∀ j, j ≠ 4130 → j ≠ 4131 →
      ((scr2.set 4130 1#32).set 4131 1#32)[j]? = scr2[j]? :=
    fun _ h1 h2 => by rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hge : ∀ i, 4132 ≤ i → ((scr2.set 4130 1#32).set 4131 1#32)[i]? = scr2[i]? :=
    fun _ hi => hne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) hi))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) hi))
  rw [hge fkhOrigNc (d_true rfl)] at hcid
  have hcore2 : dk6IsCore scr2 cid := by
    unfold dk6IsCore dk6Meta at hcore ⊢; dsimp only at hcore ⊢
    rwa [hge fkhMaxV (d_true rfl), hge _ ge4132_k2] at hcore
  have haux_e : dk6Aux ((scr2.set 4130 1#32).set 4131 1#32) cid = dk6Aux scr2 cid := by
    unfold dk6Aux; dsimp only; rw [hge fkhMaxV (d_true rfl), hge _ ge4132_k2]
  obtain ⟨hix, hnz⟩ := hcov cid hcid hcore2
  have hslt := m8_mask_slot_lt4130 (dk6Aux scr2 cid)
  dsimp only
  rw [haux_e, hne _ (Nat.ne_of_lt hslt) (Nat.ne_of_lt (Nat.lt_trans hslt (d_true rfl)))]
  exact ⟨hix, hnz⟩

private theorem fc_core_bitmap_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv_s nc o_cl_meta o_cl_aux : BitVec 32}
    (hcap : m8MinCap ≤ scr.length) (hok : FidK6BufOk scr)
    (hmv : scr[fkhMaxV]? = some mv_s) (honc : scr[fkhOrigNc]? = some nc)
    (hnc_le : nc.toNat ≤ (scr[fkhNc]?.getD 0#32).toNat)
    (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s) (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hm : (array (t := i32) scrPtr scr ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) →
      scr'.length = scr.length →
      (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
      (∀ i, 4132 ≤ i → scr'[i]? = scr[i]?) →
      DefK6MaskCoversCore scr' →
      (array (t := i32) scrPtr scr' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fcCoreBitmapExpr scrPtr o_cl_meta o_cl_aux) m := by
  unfold fcCoreBitmapExpr
  have hmv_hi : mv_s.toNat ≤ 8192 := by have := hok.2.1; rwa [hmv] at this
  have hfit : 4224 + 47 * mv_s.toNat ≤ scr.length :=
    Nat.le_trans (Nat.le_add_right _ _) (by have := hok.2.2.1; rwa [hmv] at this)
  have hscr_lt : scr.length < 2 ^ 30 := hok.2.2.2.1
  have hnc_4mv : nc.toNat ≤ 4 * mv_s.toNat :=
    Nat.le_trans hnc_le (by have := hok.2.2.2.2.1; rwa [hmv] at this)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := ho33 ▸ fc_off_mul hmv_hi (d_true rfl)
  have h37 : o_cl_aux.toNat = 4224 + 37 * mv_s.toNat := ho37 ▸ fc_off_mul hmv_hi (d_true rfl)
  refine wp_while_state1 (fun pz : BitVec 32 => pz) (fun pz => 128 - pz.toNat)
    (fun pz m1 => ∃ scr1 : List (BitVec 32),
      pz.toNat ≤ 128 ∧ scr1.length = scr.length ∧
      (∀ i < m8PosMask, scr1[i]? = scr[i]?) ∧
      (∀ i, 4132 ≤ i → scr1[i]? = scr[i]?) ∧
      (array (t := i32) scrPtr scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl
      (hL 0#32 m ⟨scr, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ => rfl, hm⟩)) ?_
  rintro _ pz m1 ⟨scr1, _, hlen1, hlo1, hhi1, hm1⟩ ih1
  rw [Blocks.get_here]
  have hcap1 : m8MinCap ≤ scr1.length := hlen1.symm ▸ hcap
  refine scr_jnz_ult_imm (fun hpz_lt => ?_) (fun _ => ?_)
  · have hp1 : (pz + 1#32).toNat = pz.toNat + 1 :=
      scr_bv32_add1 (Nat.lt_trans (Nat.add_lt_add_right hpz_lt 1) (d_true rfl))
    have ha : (4002#32 + pz).toNat = 4002 + pz.toNat :=
      scr_bv32_add (Nat.lt_trans (Nat.add_lt_add_left hpz_lt 4002) (d_true rfl))
    have hlt_z : 4002 + pz.toNat < scr1.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpz_lt 4002) (Nat.le_trans (d_true rfl) hcap1)
    refine scr_imm_off_store_imm_wp ha hlt_z (emp_arr_in hm1) fun m1' hm1' =>
      head_wp_add (va := pz) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
      ih1 (pz + 1#32) m1' (hp1 ▸ Nat.sub_lt_sub_left hpz_lt (Nat.lt_succ_self _))
        ⟨_, hp1 ▸ Nat.succ_le_of_lt hpz_lt, List.length_set.trans hlen1,
          fun i hi => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt
              (Nat.lt_of_lt_of_le hi (Nat.le_add_right 4002 _))), hlo1 i hi],
          fun i hi => by
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
              (Nat.lt_trans (Nat.add_lt_add_left hpz_lt 4002) (d_true rfl)) hi)), hhi1 i hi],
          emp_arr_out hm1'⟩
  · have hlt_onc : 4194 < scr1.length := Nat.lt_of_lt_of_le (d_true rfl) hcap1
    have honc1 : scr1[4194]'hlt_onc = nc := Option.some.inj
      ((List.getElem?_eq_getElem hlt_onc).symm.trans ((hhi1 4194 (d_true rfl)).trans honc))
    refine scr_imm_load_wp (n := 4194) rfl hlt_onc (emp_arr_in hm1) ?_
    rw [honc1]
    let ScanSt (n : Nat) (scr2 : List (BitVec 32)) (m2 : Mem 64) : Prop :=
      scr2.length = scr.length ∧
      (∀ i < m8PosMask, scr2[i]? = scr[i]?) ∧
      (∀ i, 4132 ≤ i → scr2[i]? = scr[i]?) ∧
      (∀ cid < n, dk6IsCore scr2 cid →
        let eid := dk6Aux scr2 cid
        let idx := eid % 2048
        let mbase := if eid / 2048 = 0 then m8PosMask else m8NegMask
        idx < 2048 ∧ (scr2[mbase + idx / 32]?.getD 0#32) ≠ 0#32) ∧
      (array (t := i32) scrPtr scr2 ⋆ R) m2
    refine wp_while_state (ts := [i32, Ty.bool])
      (fun st : BitVec 32 × Bool => (st.1, st.2, ())) (fun st => nc.toNat - st.1.toNat)
      (fun st m2 => ∃ scr2 : List (BitVec 32), st.1.toNat ≤ nc.toNat ∧ ScanSt st.1.toNat scr2 m2)
      (fun _ hL2 => head_wp_jump rfl rfl (hL2 (0#32, false) m1
        ⟨scr1, Nat.zero_le _, hlen1, hlo1, hhi1,
          fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩)) ?_
    rintro _ ⟨pc, any⟩ m2 ⟨scr2, hpc_le, hlen2, hlo2, hhi2, hcov2, hm2⟩ ih2
    dsimp only at hpc_le hcov2 ih2; rw [Blocks.get_here]; dsimp only
    have hfit2 : 4224 + 47 * mv_s.toNat ≤ scr2.length := hlen2.symm ▸ hfit
    have hscr2_lt : scr2.length < 2 ^ 30 := hlen2.symm ▸ hscr_lt
    refine scr_jnz_ult (fun hpc_lt => ?_) (fun hpc_ge => ?_)
    · have hpc_4 : pc.toNat < 4 * mv_s.toNat := Nat.lt_of_lt_of_le hpc_lt hnc_4mv
      have hpc1 : (pc + 1#32).toNat = pc.toNat + 1 :=
        scr_bv32_add1 (n_succ_lt_u32 4 hpc_4 hmv_hi rfl)
      have hl33 : 4224 + 33 * mv_s.toNat + pc.toNat < scr2.length :=
        k_reg_lt_len0 33 4 hpc_4 hfit2 rfl
      have hl37 : 4224 + 37 * mv_s.toNat + pc.toNat < scr2.length :=
        k_reg_lt_len0 37 4 hpc_4 hfit2 rfl
      refine wp_join_group (ts := [Ty.bool])
        (fun _ m3 => ∃ scr3 : List (BitVec 32), ScanSt (pc.toNat + 1) scr3 m3)
        (fun _ pn m3 ⟨scr3, hs3⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add (va := pc) (vb := 1#32) rfl rfl (head_wp_jump rfl rfl
            (ih2 (pc + 1#32, pn.fst) m3 (hpc1 ▸ Nat.sub_lt_sub_left hpc_lt (Nat.lt_succ_self _))
              ⟨scr3, hpc1 ▸ Nat.succ_le_of_lt hpc_lt, hpc1 ▸ hs3⟩)))
        (fun _ hJ3 => ?_)
      refine scr_off_load_wp (scr_base_add_lt h33 hl33 hscr2_lt) hl33 (emp_arr_in hm2) ?_
      refine scr_jnz_and_ne0 (fun _ => ?_) (fun hncore =>
        head_wp_jump rfl rfl (hJ3 (any, ()) m2 ⟨scr2, hlen2, hlo2, hhi2, fun cid hcid hcore => by
          by_cases hcur : cid < pc.toNat
          · exact hcov2 cid hcur hcore
          · have heq := n_eq_of_lt_succ hcid hcur
            subst heq
            have hmv2' : scr2[fkhMaxV]? = some mv_s := (hhi2 fkhMaxV (d_true rfl)).trans hmv
            unfold dk6IsCore dk6Meta at hcore; dsimp only at hcore
            rw [hmv2', Option.getD_some, List.getElem?_eq_getElem hl33, Option.getD_some] at hcore
            exact absurd hncore hcore, hm2⟩))
      refine scr_off_load_wp (scr_base_add_lt h37 hl37 hscr2_lt) hl37 (emp_arr_in hm2) ?_
      generalize hraw : scr2[4224 + 37 * mv_s.toNat + pc.toNat]'hl37 = rawv
      refine head_wp_and (va := rawv) (vb := 2047#32) rfl rfl ?_; dsimp only
      refine wp_join_group (ts := [i32])
        (fun pm m_p =>
          ((pm.fst = 4002#32 ∧ rawv.toNat / 2048 = 0) ∨
            (pm.fst = 4066#32 ∧ rawv.toNat / 2048 ≠ 0)) ∧ m_p = m2)
        (fun _ pm m_p ⟨hpm, hmp⟩ => by
          subst hmp; rw [Blocks.get_here]
          obtain ⟨hw_lo, hw_hi, hw_nat⟩ := mask_widx_props hpm
          have hw_len : (pm.fst + ((rawv &&& 2047#32) >>> (5 : Nat))).toNat < scr2.length :=
            Nat.lt_of_lt_of_le (Nat.lt_trans hw_hi (d_true rfl)) (hlen2.symm ▸ hcap)
          refine head_wp_lshr_imm (va := rawv &&& 2047#32) (c := 5) rfl rfl <|
            head_wp_add (va := pm.fst) (vb := (rawv &&& 2047#32) >>> (5 : Nat)) rfl rfl <|
            scr_ptr_wp rfl <| scr_ptr_wp rfl <| scr_load_at_wp hw_len (emp_arr_in hm2) <|
            head_wp_and (va := rawv &&& 2047#32) (vb := 31#32) rfl rfl <|
            head_wp_shl (va := 1#32) (vb := (rawv &&& 2047#32) &&& 31#32) rfl rfl <|
            head_wp_or rfl rfl <| scr_store_at_wp hw_len (emp_arr_in hm2) fun m4 hm4 =>
            head_wp_jump rfl rfl (hJ3 (true, ()) m4 ⟨_, List.length_set.trans hlen2,
              fun i hi => by
                rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hw_lo)), hlo2 i hi],
              fun i hi => by
                rw [List.getElem?_set_ne (Nat.ne_of_lt
                  (Nat.lt_of_lt_of_le (Nat.lt_trans hw_hi (d_true rfl)) hi)), hhi2 i hi],
              fun cid hcid hcore =>
                fc_core_bitmap_set_cov ((hhi2 fkhMaxV (d_true rfl)).trans hmv) hl37 hraw
                  (Nat.lt_trans hw_hi (d_true rfl)) hw_len hw_nat
                  (fun cur => fc_mask_or_bit_ne0 cur _ (Nat.mod_lt _ (d_true rfl)))
                  hcov2 hcid hcore,
              emp_arr_out hm4⟩))
        (fun _ hJ4 => by
          refine head_wp_lshr_imm (va := rawv) (c := 11) rfl rfl ?_; dsimp only
          have hsh11 : (rawv >>> (11 : Nat)).toNat = rawv.toNat / 2048 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          exact scr_jnz_eq_imm
            (fun hz => head_wp_jump rfl rfl (hJ4 (4002#32, ()) m2
              ⟨Or.inl ⟨rfl, by rw [← hsh11, hz]; rfl⟩, rfl⟩))
            (fun hnz => head_wp_jump rfl rfl (hJ4 (4066#32, ()) m2
              ⟨Or.inr ⟨rfl, fun h0 => hnz (BitVec.eq_of_toNat_eq (by rw [hsh11, h0]; rfl))⟩,
                rfl⟩)))
    · have hpceq : pc.toNat = nc.toNat := Nat.le_antisymm hpc_le hpc_ge
      have hcov2_all : DefK6MaskCoversCore scr2 := fun cid hcid hcore => by
        rw [(hhi2 fkhOrigNc (d_true rfl)).trans honc, Option.getD_some, ← hpceq] at hcid
        exact hcov2 cid hcid hcore
      refine wp_join0
        (fun m3 => ∃ scr3 : List (BitVec 32),
          scr3.length = scr.length ∧
          (∀ i < m8PosMask, scr3[i]? = scr[i]?) ∧
          (∀ i, 4132 ≤ i → scr3[i]? = scr[i]?) ∧
          DefK6MaskCoversCore scr3 ∧ (array (t := i32) scrPtr scr3 ⋆ R) m3)
        (fun _ m3 ⟨scr3, hl3, hlo3, hhi3, hcov3, hm3⟩ => by
          rw [Blocks.get_here]
          exact wp_join_group (ts := [i64])
            (fun r' m_r => (r'.fst = 0#64 ∨ r'.fst = 1#64) ∧ m_r = m3)
            (fun _ r' _ ⟨hr', hmr⟩ => by
              cases hmr; rw [Blocks.get_here]
              exact head_wp_ret rfl (hQ r'.fst scr3 m3 hr' hl3 hlo3 hhi3 hcov3 hm3))
            (fun _ hJr => head_wp_jnz (vc := any) rfl
              (fun _ => head_wp_jump rfl rfl (hJr (1#64, ()) m3 ⟨Or.inr rfl, rfl⟩))
              (fun _ => head_wp_jump rfl rfl (hJr (0#64, ()) m3 ⟨Or.inl rfl, rfl⟩))))
        (fun _ hJ3 => head_wp_jnz (vc := any) rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ3 m2 ⟨scr2, hlen2, hlo2, hhi2, hcov2_all, hm2⟩)))
      have h4130 : 4130 < scr2.length := k_hdr_lt0 hfit2 rfl
      have h4131 : 4131 < scr2.length := k_hdr_lt0 hfit2 rfl
      exact scr_imm_store_imm_wp (n := 4130) rfl h4130 (emp_arr_in hm2) fun _ hm3a =>
        scr_imm_store_imm_wp (n := 4131) rfl (scr_len_set_lt h4131) hm3a fun m3b hm3b =>
        head_wp_jump rfl rfl (hJ3 m3b ⟨_, by simp only [List.length_set, hlen2],
          fun i hi => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi (d_true rfl))),
              List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi (d_true rfl))), hlo2 i hi],
          fun i hi => by
            rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true rfl) hi)),
              List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true rfl) hi)),
              hhi2 i hi],
          set_4130_4131_cov hcov2_all, emp_arr_out hm3b⟩)

private theorem fc_watch_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
    (hmv_hi : mv_s.toNat ≤ 8192)
    (ho29 : o_cl_off = 4224#32 + 29#32 * mv_s) (ho33 : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (ho37 : o_cl_aux = 4224#32 + 37#32 * mv_s) (ho47 : o_arena = 4224#32 + 47#32 * mv_s)
    (hok : FidK6BufOk vs.scratch_buf)
    (h4193 : vs.scratch_buf[fkhNc]? = some nc) (h4194 : vs.scratch_buf[fkhOrigNc]? = some nc)
    (h4214 : vs.scratch_buf[fkhMaxV]? = some mv_s)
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
  unfold fcWatchSolveExpr
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (d_true rfl)
  have hcap_vs : m8MinCap ≤ vs.scratch_buf.length := hscr_len.symm ▸ hcap
  have h29 : o_cl_off.toNat = 4224 + 29 * mv_s.toNat := ho29 ▸ fc_off_mul hmv_hi (d_true rfl)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := ho33 ▸ fc_off_mul hmv_hi (d_true rfl)
  have h47 : o_arena.toNat = 4224 + 47 * mv_s.toNat := ho47 ▸ fc_off_mul hmv_hi (d_true rfl)
  have hnc_4mv : nc.toNat ≤ 4 * mv_s.toNat := by
    have := hok.2.2.2.2.1; rwa [h4193, h4214] at this
  let WatchSt (n : Nat) (scr1 : List (BitVec 32)) (m1 : Mem 64) : Prop :=
    ∃ chains : List (List Nat),
      let vs1 := { vs with scratch_buf := scr1 }
      scr1.length = vs.scratch_buf.length ∧ FidK6BufOk scr1 ∧
      (∀ idx < vs.scratch_buf.length,
        (idx < 4224 + 11 * mv_s.toNat ∨
          (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr1[idx]? = vs.scratch_buf[idx]?) ∧
      DefK6ClausesOk scr1 ∧ DefK6UnitsOk scr1 ∧
      DefK6WatchesOkWith scr1 chains ∧ (∀ w ∈ chains.flatten, w / 2 < n) ∧
      DefK6TrailOk scr1 ∧ DefK6FlagsClean scr1 ∧
      DefK6OrigMapped vs.arena scr0 v_var np nn exp scr1 ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs1 ⋆ F hp h vs1 ⋆ R) m1
  refine wp_while_state1 (fun p : BitVec 32 => p) (fun p => nc.toNat - p.toNat)
    (fun p m1 => ∃ scr1 : List (BitVec 32), p.toNat ≤ nc.toNat ∧ WatchSt p.toNat scr1 m1)
    (fun _ hL => by
      have hfl0 : (List.replicate (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat)
          ([] : List Nat)).flatten = [] := by
        induction (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat) with
        | zero => rfl
        | succ _ ih => simp [List.replicate_succ, ih]
      exact head_wp_jump rfl rfl (hL 0#32 m ⟨vs.scratch_buf, Nat.zero_le _,
        List.replicate (2 * (vs.scratch_buf[fkhNv]?.getD 0#32).toNat) [],
        rfl, hok, fun _ _ _ => rfl, hinit.1, hinit.2.1, hinit.2.2.1,
        (fun _ hw => by rw [hfl0] at hw; cases hw),
        hinit.2.2.2.1, hinit.2.2.2.2.1, hinit.2.2.2.2.2, hm⟩)) ?_
  rintro _ p m1 ⟨scr1, _, chains, hlen1, hok1, hag1,
    hcl1, hun1, hwat1, hch_lt1, htrl1, hfl1, hmap1, hm1⟩ ih
  rw [Blocks.get_here]
  let vs1 : ArrVals := { vs with scratch_buf := scr1 }
  have hlen_vs1 : DefArrLensOk h defExtractArrs vs1 :=
    defArrLensOk_set_scr hlen (hlen1.trans hscr_len)
  have hhdr1 : ∀ i, i < 4224 → scr1[i]? = vs.scratch_buf[i]? := fun i hi =>
    pres_lt4224 hcap_vs (Nat.le_add_right _ _) hi fun j hj h => hag1 j hj (Or.inl h)
  have h4214_1 : scr1[fkhMaxV]? = some mv_s := (hhdr1 _ (d_true rfl)).trans h4214
  have h4193_1 : scr1[fkhNc]? = some nc := (hhdr1 _ (d_true rfl)).trans h4193
  have h4194_1 : scr1[fkhOrigNc]? = some nc := (hhdr1 _ (d_true rfl)).trans h4194
  have hfit1 : 4224 + 47 * mv_s.toNat + (scr1[fkhAcap]?.getD 0#32).toNat ≤ scr1.length := by
    have := hok1.2.2.1; rwa [h4214_1] at this
  refine scr_jnz_ult (fun hp_lt => ?_) (fun _ => ?_)
  · have hp_4 : p.toNat < 4 * mv_s.toNat := Nat.lt_of_lt_of_le hp_lt hnc_4mv
    have hp1 : (p + 1#32).toNat = p.toNat + 1 := scr_bv32_add1 (n_succ_lt_u32 4 hp_4 hmv_hi rfl)
    have hscr1_lt : scr1.length < 2 ^ 30 := hok1.2.2.2.1
    have hl33 : 4224 + 33 * mv_s.toNat + p.toNat < scr1.length := k_reg_lt_len 33 4 hp_4 hfit1 rfl
    have hm1_c : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆
        (ArrSet h extractNonScrArrs vs1 ⋆ F hp h vs1 ⋆ R)) m1 := by
      rw [arrSet_carve_extract_scr] at hm1; simpa only [sep_assoc] using hm1
    refine scr_off_load_wp (scr_base_add_lt h33 hl33 hscr1_lt) hl33 hm1_c ?_
    generalize hld_eq : scr1[4224 + 33 * mv_s.toNat + p.toNat]'hl33 = ld
    refine head_wp_and (va := ld) (vb := 65535#32) rfl rfl ?_; dsimp only
    refine wp_join0 (fun m2 => ∃ scr2 : List (BitVec 32), WatchSt (p.toNat + 1) scr2 m2)
      (fun _ m2 ⟨scr2, hs2⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add (va := p) (vb := 1#32) rfl rfl (head_wp_jump rfl rfl
          (ih (p + 1#32) m2 (hp1 ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _))
            ⟨scr2, hp1 ▸ Nat.succ_le_of_lt hp_lt, hp1 ▸ hs2⟩)))
      (fun _ hJ1 => scr_jnz_uge_imm (fun hsz_ge => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ1 m1 ⟨scr1, chains, hlen1, hok1, hag1, hcl1, hun1, hwat1,
          fun w hw => Nat.lt_succ_of_lt (hch_lt1 w hw), htrl1, hfl1, hmap1, hm1⟩)))
    have hl29 : 4224 + 29 * mv_s.toNat + p.toNat < scr1.length := k_reg_lt_len 29 4 hp_4 hfit1 rfl
    refine scr_off_load_wp (scr_base_add_lt h29 hl29 hscr1_lt) hl29 hm1_c ?_
    generalize hoff_eq : scr1[4224 + 29 * mv_s.toNat + p.toNat]'hl29 = off_p
    have hcl_sz : off_p.toNat + (ld &&& 65535#32).toNat ≤ (scr1[fkhAcap]?.getD 0#32).toNat := by
      have hcl_p := (hok1.2.2.2.2.2.2 p.toNat (by rw [h4193_1]; exact hp_lt)).1
      rw [h4214_1, Option.getD_some, List.getElem?_eq_getElem hl29, List.getElem?_eq_getElem hl33,
        Option.getD_some, Option.getD_some, hoff_eq, hld_eq] at hcl_p
      exact hcl_p
    have hoff2 : off_p.toNat + 2 ≤ (scr1[fkhAcap]?.getD 0#32).toNat :=
      Nat.le_trans (Nat.add_le_add_left hsz_ge off_p.toNat) hcl_sz
    have hl47_0 : 4224 + 47 * mv_s.toNat + off_p.toNat < scr1.length :=
      k_ar_lt_len (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl)) hoff2) hfit1
    have hl47_1 : 4224 + 47 * mv_s.toNat + off_p.toNat + 1 < scr1.length :=
      k_ar2_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) _) hoff2) hfit1
    refine scr_off_load_wp (scr_base_add_lt h47 hl47_0 hscr1_lt) hl47_0 hm1_c ?_
    refine scr_add2_imm_load_wp (n := 4224 + 47 * mv_s.toNat + off_p.toNat + 1)
      (scr_base_add2_lt h47 hl47_1 hscr1_lt) hl47_1 hm1_c ?_
    refine wp_call_of_spec _ _ (hWatch _ _ _ X ?_)
    dsimp only [defKittenWatchCallSpecWith, vals, Arg.val]
    refine ⟨h, vs1, R, hlen_vs1, hok1, hm1, fun scr2 m2 hlen2 hag12 hpost hm2 => ?_⟩
    dsimp only [vs1] at hlen2 hag12 hpost hm2
    have hmv_eq : mv_s.toNat = (scr1[fkhMaxV]?.getD 0#32).toNat := by rw [h4214_1]; rfl
    have hag12' : ∀ idx < scr1.length,
        (idx < 4224 + 11 * mv_s.toNat ∨
          (4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr2[idx]? = scr1[idx]? := by simpa only [← hmv_eq] using hag12
    have hok2 : FidK6BufOk scr2 := fc_bufOk_watch_frame hok1 hlen2 hmv_eq hag12'
    have hnonw2 := dk6_watch_pres_nonwatch hok1 hlen2 hmv_eq hag12' hcl1 hun1 htrl1 hfl1 hmap1
    have hsz_eq : dk6Sz scr1 p.toNat = (ld &&& 65535#32).toNat := by
      unfold dk6Sz dk6Meta; dsimp only
      rw [h4214_1, Option.getD_some, List.getElem?_eq_getElem hl33, Option.getD_some, hld_eq]
    have hlit0_eq : dk6Lit scr1 p.toNat 0 =
        (scr1[4224 + 47 * mv_s.toNat + off_p.toNat]'hl47_0).toNat := by
      unfold dk6Lit dk6Off; dsimp only
      rw [h4214_1, Option.getD_some, List.getElem?_eq_getElem hl29, Option.getD_some, hoff_eq,
        Nat.add_zero, List.getElem?_eq_getElem hl47_0, Option.getD_some]
    have hlit1_eq : dk6Lit scr1 p.toNat 1 =
        (scr1[4224 + 47 * mv_s.toNat + off_p.toNat + 1]'hl47_1).toNat := by
      unfold dk6Lit dk6Off; dsimp only
      rw [h4214_1, Option.getD_some, List.getElem?_eq_getElem hl29, Option.getD_some, hoff_eq,
        List.getElem?_eq_getElem hl47_1, Option.getD_some]
    have hcl1_p := hcl1.2.2.1 p.toNat (by rw [h4193_1]; exact hp_lt)
    have hwat2 := hpost chains hwat1 hcl1.1 (by rw [h4193_1]; exact hp_lt)
      (by rw [← hlit0_eq]; exact hcl1_p.2.1 0 (Nat.lt_of_lt_of_le (d_true rfl) (hsz_eq ▸ hsz_ge)))
      (by rw [← hlit1_eq]; exact hcl1_p.2.1 1 (Nat.lt_of_lt_of_le (d_true rfl) (hsz_eq ▸ hsz_ge)))
      (hsz_eq ▸ hsz_ge) hsz_eq.symm hlit0_eq.symm hlit1_eq.symm
      (fun hm' => by
        have h := hch_lt1 _ hm'; rw [Nat.mul_div_right p.toNat (by decide)] at h
        exact Nat.lt_irrefl _ h)
      (fun hm' => by
        have h := hch_lt1 _ hm'; rw [mul2_add1_div2] at h; exact Nat.lt_irrefl _ h)
    exact head_wp_jump rfl rfl (hJ1 m2 ⟨scr2, _, hlen2.trans hlen1, hok2,
      fun idx hix hbd => (hag12' idx (hlen1.symm ▸ hix) hbd).trans (hag1 idx hix hbd),
      hnonw2.1, hnonw2.2.1, hwat2, fc_dk6WatchChains_flatten_lt hch_lt1,
      hnonw2.2.2.1, hnonw2.2.2.2.1, hnonw2.2.2.2.2, hm2⟩)
  · have hinv1 : DefK6Inv scr1 := ⟨hok1, hcl1, hun1, ⟨chains, hwat1⟩, htrl1, hfl1⟩
    refine wp_call_of_spec _ _ (hSolve _ _ _ X ?_)
    dsimp only [defKittenSolveCallSpecWith, vals, Arg.val]
    refine ⟨h, vs1, R, hlen_vs1, hok1, by rw [h4194_1, h4193_1]; exact Nat.le_refl _, hm1, ?_⟩
    intro r scr2 fuel' m2 hok2 hlen2 hpre_s honc_s hmv_s hnc_s _ hnv_s hfuel hsem_s hm2
    dsimp only [vs1] at hlen2 hpre_s honc_s hmv_s hnc_s hsem_s hm2
    obtain ⟨hinv2, horig12, hinc2⟩ := hsem_s hinv1
    have hmap2 := dk6_origMapped_of_origPres hmap1 horig12
    let h2 := h.set_fuel fuel'
    let vs2 : ArrVals := { vs with scratch_buf := scr2 }
    have hscr2_len : scr2.length = h.scratch_cap.toNat := hlen2.trans (hlen1.trans hscr_len)
    have hlen_vs2 : DefArrLensOk h2 defExtractArrs vs2 := defArrLensOk_set_scr hlen hscr2_len
    have hmv2 : scr2[fkhMaxV]? = some mv_s := hmv_s.trans h4214_1
    have honc2 : scr2[fkhOrigNc]? = some nc := honc_s.trans h4194_1
    have hpre0_2 : ∀ i < m8PosMask, scr2[i]? = scr0[i]? := fun i hi => by
      rw [hpre_s i (Nat.lt_trans hi (d_true rfl)),
        hhdr1 i (Nat.lt_trans hi (d_true rfl)), hpre0 i hi]
    have hpre1_2 : ∀ i, 4132 ≤ i → i < fidK6Base → scr2[i]? = scr0[i]? := fun i h1 h2 => by
      rw [hpre_s i h2, hhdr1 i (Nat.lt_trans h2 (d_true rfl)), hpre1 i h1 h2]
    refine scr_jnz_ne64_imm
      (fun _ => head_wp_ret rfl (hQ 0#64 fuel' scr2 m2 hlen_vs2 htmk hfuel (Or.inl rfl)
        (fun h0 => absurd h0 (by decide)) hpre0_2 hpre1_2 hm2))
      (fun hr20 => ?_)
    refine wp_call_of_spec _ _ (hCore _ _ _ X ?_)
    dsimp only [defKittenCoreCallSpecWith, vals, Arg.val]
    refine ⟨h2, vs2, R, hlen_vs2, hok2, hm2, fun scr3 m3 hlen3 hag23 hok3 hsem_c hm3 => ?_⟩
    dsimp only [vs2] at hlen3 hag23 hsem_c hm3
    obtain ⟨hinv3, horig23, hcu3_fn⟩ := hsem_c hinv2
    have hcu3 : DefK6CoreUnsat scr3 := hcu3_fn (hinc2 hr20)
    have hmap3 := dk6_origMapped_of_origPres hmap2 horig23
    have hmv2_eq : mv_s.toNat = (scr2[fkhMaxV]?.getD 0#32).toNat := by rw [hmv2]; rfl
    have hag23' : ∀ idx < scr2.length,
        (idx < 4224 + 6 * mv_s.toNat ∨
          (4224 + 7 * mv_s.toNat ≤ idx ∧ idx < 4224 + 33 * mv_s.toNat) ∨
          4224 + 37 * mv_s.toNat ≤ idx) → scr3[idx]? = scr2[idx]? := by
      simpa only [← hmv2_eq] using hag23
    have hhdr23 : ∀ i, i < 4224 → scr3[i]? = scr2[i]? := fun i hi =>
      pres_lt4224 (hscr2_len.symm ▸ hcap) (Nat.le_add_right _ _) hi fun j hj h =>
        hag23' j hj (Or.inl h)
    have hlen3_cap : scr3.length = h.scratch_cap.toNat := hlen3.trans hscr2_len
    have hmv3 : scr3[fkhMaxV]? = some mv_s := (hhdr23 _ (d_true rfl)).trans hmv2
    have honc3 : scr3[fkhOrigNc]? = some nc := (hhdr23 _ (d_true rfl)).trans honc2
    have hnc3 : nc.toNat ≤ (scr3[fkhNc]?.getD 0#32).toNat := by
      rw [hhdr23 fkhNc (d_true rfl)]
      simpa only [h4194_1, Option.getD_some] using hnc_s
    let vs3 : ArrVals := { vs with scratch_buf := scr3 }
    have hm3' : (Eq (h2.At hp) ⋆ ArrSet h2 defExtractArrs vs3 ⋆ F hp h2 vs3 ⋆ R) m3 := hm3
    have hm3_c : (array (t := i32) h.scratch_buf scr3 ⋆
        (Eq (h2.At hp) ⋆ ArrSet h2 extractNonScrArrs vs3 ⋆ F hp h2 vs3 ⋆ R)) m3 := by
      rw [arrSet_carve_extract_scr] at hm3'
      have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
      rw [hsp2] at hm3'; framecalc
    refine fc_core_bitmap_wp (hlen3_cap.symm ▸ hcap) hok3 hmv3 honc3 hnc3 ho33 ho37 hm3_c ?_
    intro r scr4 m4 hr_eq hlen4 hlo4 hhi4 hcov4 hm4
    have hlen4_cap : scr4.length = h.scratch_cap.toNat := hlen4.trans hlen3_cap
    let vs4 : ArrVals := { vs with scratch_buf := scr4 }
    have hm4_f : (Eq (h2.At hp) ⋆ ArrSet h2 defExtractArrs vs4 ⋆ F hp h2 vs4 ⋆ R) m4 := by
      have hF4 : ∀ m_f, F hp h2 vs3 m_f → F hp h2 vs4 m_f := fun _ hmf =>
        @hOps.pres_work hp h2 vs3 vs3.tmp_lits vs3.wsort vs3.tarjan_mark scr4 _
          rfl rfl rfl hlen4 hmf
      rw [arrSet_carve_extract_scr]
      have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
      have h_arr_eq : ArrSet h2 extractNonScrArrs vs4 = ArrSet h2 extractNonScrArrs vs3 :=
        ArrSet.set_of_not_mem (as := extractNonScrArrs) (a := .scratch_buf) (by decide) scr4
      rw [hsp2, h_arr_eq]
      have hm4'' : (F hp h2 vs4 ⋆ (Eq (h2.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆
          ArrSet h2 extractNonScrArrs vs3 ⋆ R)) m4 := sep_mono hF4 (by framecalc)
      framecalc
    have hmv4 : scr4[fkhMaxV]? = some mv_s := (hhi4 fkhMaxV (d_true rfl)).trans hmv3
    have honc4 : scr4[fkhOrigNc]? = some nc := (hhi4 fkhOrigNc (d_true rfl)).trans honc3
    have hnc4 : nc.toNat ≤ (scr4[fkhNc]?.getD 0#32).toNat := by
      rw [hhi4 fkhNc (d_true rfl)]; exact hnc3
    have hnv4 : scr4[fkhNv]? = vs.scratch_buf[fkhNv]? := by
      rw [hhi4 fkhNv (d_true rfl), hhdr23 fkhNv (d_true rfl), hnv_s, hhdr1 fkhNv (d_true rfl)]
    obtain ⟨hinv4, hcu4, hmap4⟩ := fc_dk6_of_pres_ge4132 hinv3 hcu3 hmap3 hlen4 hhi4
    exact hQ r fuel' scr4 m4 (defArrLensOk_set_scr hlen hlen4_cap) htmk hfuel hr_eq
      (fun _ => ⟨hinv4.1, hmv4, honc4, hnc4, hnv4, hinv4, hcu4, hcov4, hmap4⟩)
      (fun i hi => by
        rw [hlo4 i hi, hhdr23 i (Nat.lt_trans hi (d_true rfl)), hpre0_2 i hi])
      (fun i h1 h2 => by
        rw [hhi4 i h1, hhdr23 i (Nat.lt_trans h2 (d_true rfl)), hpre1_2 i h1 h2])
      hm4_f

/-! ## 4. Full Post-Loop Driver -/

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
            Expr.jnz (Arg.var p_75.fst) (Expr.ret (Arg.imm (t := i64) 0, ())) K_solve)))) m :=
  scr_jnz_ne_imm hTriv fun _ =>
    head_wp_jnz (vc := abort) rfl (fun _ => head_wp_ret rfl hRetZero) fun _ =>
      scr_jnz_eq_imm (fun _ => head_wp_ret rfl hRetZero) fun hnv =>
        scr_jnz_ult_imm (fun _ => head_wp_ret rfl hRetZero) fun _ => hSolve hnv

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
  have h2mv_lt : 2 * h.max_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb.max_vars_lt (d_true rfl)) (d_true rfl)
  have hm_clr : (array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits tmp ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf scr ⋆
        F hp h vs ⋆ R)) m := by framecalc
  refine fc_tmk_clear_wp (hwsort ▸ n_mul2_le hb.cur_vars_le)
    (htmk ▸ Nat.le_trans hb.cur_vars_le (Nat.two_mul h.max_vars.toNat ▸ Nat.le_add_right _ _))
    (hwsort ▸ h2mv_lt) (htmk ▸ h2mv_lt) htreg hm_clr ?_
  intro tmk1 m1 htmk1_len htmk1_z hm1
  have htmk1_mv : tmk1.length = 2 * h.max_vars.toNat := htmk1_len.trans htmk
  have hcap_scr : m8MinCap ≤ scr.length := hscr.symm ▸ hcap
  have hscr_lt : scr.length < 2 ^ 30 := hscr ▸ Nat.lt_trans hb.scratch_cap_lt (d_true rfl)
  have hfit47 : 4224 + 47 * mv_s.toNat ≤ scr.length :=
    Nat.le_trans (Nat.le_add_right _ _) (hscr.symm ▸ hacap)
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
    have hF_f : ∀ mf, F hp h vs mf → F hp h vs_f mf := fun _ hmf =>
      hOps.pres_work (htmp.trans (hlen0 .tmp_lits (d_true rfl)).symm)
        (hwsort.trans (hlen0 .wsort (d_true rfl)).symm)
        (htmk1_mv.trans (hlen0 .tarjan_mark (d_true rfl)).symm)
        (hlen_f.trans (hlen0 .scratch_buf (d_true rfl)).symm) hmf
    dsimp only; rw [arrSet_defExtract_unfold]
    have hm_f'' : (F hp h vs_f ⋆ (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk1 ⋆
        array (t := i32) h.scratch_buf scr_f ⋆ R)) m_f := sep_mono hF_f (by framecalc)
    dsimp only [vs_f] at hm_f'' ⊢; framecalc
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
    refine fc_scalars_wp hcap_scr hp1_m ?_
    intro scr_sc m_sc hlen_sc hpre_sc hhi_sc h4192_sc h4193_sc h4194_sc
      h4195_sc h4197_sc h4199_sc h4206_sc h4207_sc h4211_sc h4214_sc hm_sc
    refine fc_init_vars_wp hmv_hi
      (Nat.le_trans (k_base_le_base 9 47 rfl) (hlen_sc.symm ▸ hfit47))
      hnv_le ho1 ho2 ho3 ho4 ho6 hm_sc ?_
    intro scr_v m_v hlen_v hag_v hvars_v hm_v
    have hlen_v0 : scr_v.length = scr.length := hlen_v.trans hlen_sc
    refine fc_init_lits_wp hmv_hi (hlen_v0.symm ▸ hfit47) (hlen_v0.symm ▸ hscr_lt)
      hnv_le ho9 ho11 ho45 hm_v ?_
    intro scr_l m_l hlen_l hag_l hlits_l hm_l
    have hlen_l0 : scr_l.length = scr.length := hlen_l.trans hlen_v0
    have hlen_l_cap : scr_l.length = h.scratch_cap.toNat := hlen_l0.trans hscr
    have hag_sem : ∀ idx,
        ((4224 + 29 * mv_s.toNat ≤ idx ∧ idx < 4224 + 45 * mv_s.toNat) ∨
          4224 + 47 * mv_s.toNat ≤ idx) →
        scr_l[idx]? = scr[idx]? := fun idx hbd => by
      have hge9 : 4224 + 9 * mv_s.toNat ≤ idx := hbd.elim
        (fun h => Nat.le_trans (k_base_le_base 9 29 rfl) h.1)
        (fun h => Nat.le_trans (k_base_le_base 9 47 rfl) h)
      have hge4 : 4224 ≤ idx := Nat.le_trans (Nat.le_add_right _ _) hge9
      by_cases hlt : idx < scr.length
      · rw [hag_l idx (hlen_v0.symm ▸ hlt) (Or.inr hbd),
          hag_v idx (hlen_sc.symm ▸ hlt) (Or.inr hge9), hhi_sc idx hge4]
      · have hge_len := Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none (hlen_l0.symm ▸ hge_len), List.getElem?_eq_none hge_len]
    have hcls_l : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr_l :=
      fc_clsOk_frame hcls fun idx h1 h2 =>
        hag_sem idx (Or.inl ⟨h1, Nat.lt_of_lt_of_le h2 (k_base_le_base 41 45 rfl)⟩)
    have hsem_l := fc_semClsOk_frame hsem hag_sem hcls.1 (Nat.le_trans hcls.2.2 hcls.1)
    have hlo9_l : ∀ idx < 4224 + 9 * mv_s.toNat, scr_l[idx]? = scr_v[idx]? := fun idx hix =>
      hag_l idx (Nat.lt_of_lt_of_le hix
        (Nat.le_trans (k_base_le_base 9 47 rfl) (hlen_v0.symm ▸ hfit47))) (Or.inl hix)
    have hhdr_lv : ∀ i < 4224, scr_l[i]? = scr_sc[i]? := fun i hi =>
      (hlo9_l i (k_hdr_lt_kbase hi)).trans
        (pres_lt4224 (hlen_sc.symm ▸ hcap_scr) (Nat.le_refl _) hi fun j hj h =>
          hag_v j hj (Or.inl h))
    have h4192_l : scr_l[fkhNv]? = some nv := (hhdr_lv _ (d_true rfl)).trans h4192_sc
    have h4193_l : scr_l[fkhNc]? = some nc := (hhdr_lv _ (d_true rfl)).trans h4193_sc
    have h4194_l : scr_l[fkhOrigNc]? = some nc := (hhdr_lv _ (d_true rfl)).trans h4194_sc
    have h4195_l : scr_l[fkhLvl]? = some 0#32 := (hhdr_lv _ (d_true rfl)).trans h4195_sc
    have h4197_l : scr_l[fkhTrlEnd]? = some 0#32 := (hhdr_lv _ (d_true rfl)).trans h4197_sc
    have h4199_l : scr_l[fkhIncons]? = some 0xFFFFFFFF#32 := (hhdr_lv _ (d_true rfl)).trans h4199_sc
    have h4206_l : scr_l[fkhAlen]? = some alen := (hhdr_lv _ (d_true rfl)).trans h4206_sc
    have h4207_l : scr_l[fkhAcap]? = some acap_s := (hhdr_lv _ (d_true rfl)).trans h4207_sc
    have h4211_l : scr_l[fkhNunits]? = some n_units := (hhdr_lv _ (d_true rfl)).trans h4211_sc
    have h4214_l : scr_l[fkhMaxV]? = some mv_s := (hhdr_lv _ (d_true rfl)).trans h4214_sc
    have hok_l : FidK6BufOk scr_l :=
      fc_bufOk_of_init hmv_lo hmv_hi (hlen_l_cap.symm ▸ hacap) (hlen_l0.symm ▸ hscr_lt)
        h4193_l h4206_l h4207_l h4214_l hcls.1 halen_le hcls_l
    have hvars_l : ∀ u < nv.toNat,
        scr_l[4224 + u]?.getD 0#32 = 0#32 ∧
        scr_l[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
        scr_l[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32 := fun u hu => by
      have hu_m : u < mv_s.toNat := Nat.lt_of_lt_of_le hu hnv_le
      rw [hlo9_l _ (k_reg0_lt_base 9 hu_m rfl), hlo9_l _ (k_reg1_lt_base 9 hu_m rfl),
        hlo9_l _ (k_reg_lt_base 6 1 9 (k_mul1 hu_m) rfl)]
      exact hvars_v u hu
    have hinit_l := fc_defK6_of_init h4214_l h4192_l h4193_l h4194_l h4195_l h4197_l h4199_l
      h4206_l h4211_l hnv_le hnc_le hcls_l hsem_l hvars_l hlits_l
    have hpre0_l : ∀ i < m8PosMask, scr_l[i]? = vs.scratch_buf[i]? := fun i hi => by
      rw [hhdr_lv i (Nat.lt_trans hi (d_true rfl)),
        hpre_sc i (Nat.lt_trans hi (d_true rfl)), hpre0 i hi]
    have hpre1_l : ∀ i, 4132 ≤ i → i < fidK6Base → scr_l[i]? = vs.scratch_buf[i]? :=
      fun i h1 h2 => by
        rw [hhdr_lv i (Nat.lt_trans h2 (d_true rfl)), hpre_sc i h2, hpre1 i h1 h2]
    exact fc_watch_solve_wp hOps hWatch hSolve hCore
      (defArrLensOk_set_extract_work hlen0 htmp hwsort htmk1_mv hlen_l_cap)
      hcap htmk1_z hmv_hi ho29 ho33 ho37 ho47 hok_l h4193_l h4194_l h4214_l
      ⟨hinit_l.1, hinit_l.2.1, by rw [h4192_l, Option.getD_some]; exact hinit_l.2.2.1,
        hinit_l.2.2.2.1, hinit_l.2.2.2.2.1, hinit_l.2.2.2.2.2⟩
      hpre0_l hpre1_l (hpack scr_l m_l hlen_l_cap hm_l)
      (fun r fuel' scr' m' hl' ht' hf' hr_eq h1_eq hp0' hp1' hm' =>
        hQ r fuel' tmp wsort tmk1 scr' m' hl' ht' hf'
          (hr_eq.elim Or.inl (fun h => Or.inr (Or.inl h)))
          (fun hr1 => by
            obtain ⟨hok', hmv', honc', hnc', hnv', hinv', hcu', hcov', hmap'⟩ := h1_eq hr1
            dsimp only
            rw [hmv', honc', hnv', h4192_l, Option.getD_some, Option.getD_some]
            exact ⟨hok', Nat.pos_of_ne_zero fun h0 => hnv_nz (BitVec.eq_of_toNat_eq h0),
              hnv_le, hnc_le, hnc', hinv', hcu', hcov',
              ⟨fun k => (wsort[k]?.getD 0#32).toNat, hmap'⟩⟩)
          (fun hr2 => by rcases hr_eq with rfl | rfl <;> cases hr2)
          hp0' hp1' hm')
  refine fc_init_guards_wp (fun hne => ?_) ?_ hSolveBranch
  · refine fc_triv_unit_wp hcap_scr hscr_lt hne htriv hp1_m ?_
    intro scr' m' hlen' hlo' hhi' htriv_ok hm'
    have hlen'_cap : scr'.length = h.scratch_cap.toNat := hlen'.trans hscr
    exact hQ 2#64 h.fuel tmp wsort tmk1 scr' m'
      (defArrLensOk_set_extract_work hlen0 htmp hwsort htmk1_mv hlen'_cap)
      htmk1_z (Nat.le_refl _) (Or.inr (Or.inr rfl))
      (fun h1 => absurd h1 (by decide)) (fun _ => htriv_ok)
      (fun i hi => by rw [hlo' i hi, hpre0 i hi])
      (fun i h1 h2 => by rw [hhi' i h1, hpre1 i h1 h2])
      (hpack scr' m' hlen'_cap hm')
  · exact hQ 0#64 h.fuel tmp wsort tmk1 scr m1 hlen_w htmk1_z (Nat.le_refl _)
      (Or.inl rfl) (fun h1 => absurd h1 (by decide)) (fun h2 => absurd h2 (by decide))
      hpre0 hpre1 (hpack scr m1 hscr hp1_m)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
