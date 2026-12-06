/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_polar
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_lucky_polar` (`Proofs.Lucky.kissat_lucky_polar`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Src.Lucky
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem polar_watch_loop_wp (Γ : Env) {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {m : Mem 64} {h : FullHdr} (vals : List (BitVec 8)) (wstk : List (BitVec 32))
    {R : Mem 64 → Prop} {flag0 : Val .bool} {off0 endOff : Val i64}
    {J_done : Cont [.bool, i64]}
    (isEq : Bool)
    (hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hcv_lt : 2 * h.cur_vars.toNat ≤ vals.length)
    (hend_le : endOff.toNat ≤ wstk.length)
    (hwstk_lt : wstk.length < 2 ^ 30)
    (hm : (array (t := i8) h.values vals ⋆ array (t := i32) h.watch_stk wstk ⋆ R) m)
    (hDone : ∀ xs m', m = m' → J_done xs m') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[.bool, i64]]) =>
          Blocks.cons
            (fun (p : Tup Val [.bool, i64]) =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                          args := (Arg.var p.snd.fst, Arg.var endOff, ()) } fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.jnz (Arg.var p.fst)
                  (Expr.jump J_done (Arg.var p.fst, Arg.var p.snd.fst, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_2 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var h.watch_stk, Arg.var p_2.fst, ()) } fun p_3 =>
                   Expr.load i32 (Arg.var p_3.fst) fun ld =>
                     Expr.group
                       (fun (_ : Tup Cont [[.bool, i64]]) =>
                         Blocks.cons
                           (fun p_4 => Expr.jump Js.fst (Arg.var p_4.fst, Arg.var p_4.snd.fst, ()))
                           Blocks.nil)
                       fun Js_1 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                 args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_4 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                                 args := (Arg.var p_4.fst, Arg.imm 0, ()) } fun p_5 =>
                     Expr.jnz (Arg.var p_5.fst)
                       (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p_6 =>
                        Expr.group
                          (fun (_ : Tup Cont [[.bool]]) =>
                            Blocks.cons
                              (fun p_7 =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_8 =>
                                Expr.jump Js_1.fst (Arg.var p_7.fst, Arg.var p_8.fst, ()))
                              Blocks.nil)
                          fun Js_2 =>
                        Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var p_6.fst, ()) } fun p_7 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                                    args := (Arg.var p_7.fst, Arg.var (h.cur_vars <<< (1 : Nat)),
                                      ()) } fun p_8 =>
                        Expr.jnz (Arg.var p_8.fst)
                          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (Arg.var p_6.fst, ()) } fun p_9 =>
                           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var h.values, Arg.var p_9.fst, ()) } fun p_10 =>
                           Expr.load i8 (Arg.var p_10.fst) fun ld_1 =>
                             Expr.group
                               (fun (_ : Tup Cont [[.bool]]) =>
                                 Blocks.cons
                                   (fun p_11 => Expr.jump Js_2.fst (Arg.var p_11.fst, ()))
                                   Blocks.nil)
                               fun Js_3 =>
                             Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                         args := (Arg.imm 0, ()) } fun p_11 =>
                             Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                         args := (Arg.var ld_1, ()) } fun p_12 =>
                             Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                         args := (Arg.var p_11.fst, ()) } fun p_13 =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.cmp .slt i32 .bool rfl,
                                         args := (Arg.var p_12.fst, Arg.var p_13.fst, ()) }
                               fun p_14 =>
                             Expr.jnz (Arg.var p_14.fst)
                               (Expr.jump Js_3.fst (Arg.imm true, ()))
                               (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                            args := (Arg.imm 0, ()) } fun p_15 =>
                                Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                            args := (Arg.var ld_1, ()) } fun p_16 =>
                                Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                            args := (Arg.var p_15.fst, ()) } fun p_17 =>
                                Expr.let_ { sig := [i32, i32],
                                            code := OpCode.cmp .eq i32 .bool rfl,
                                            args := (Arg.var p_16.fst, Arg.var p_17.fst, ()) }
                                  fun p_18 =>
                                Expr.jnz (Arg.var p_18.fst)
                                  (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                               args := (Arg.var p_6.fst, Arg.imm 1, ()) }
                                     fun p_19 =>
                                   Expr.let_ { sig := [i32, i32],
                                               code := (match isEq with
                                                 | true => OpCode.cmp .eq i32 .bool rfl
                                                 | false => OpCode.cmp .ne i32 .bool rfl
                                                   : OpCode [i32, i32] [.bool]),
                                               args := (Arg.var p_19.fst, Arg.imm 0, ()) }
                                     fun p_20 =>
                                   Expr.jnz (Arg.var p_20.fst)
                                     (Expr.jump Js_3.fst (Arg.imm true, ()))
                                     (Expr.jump Js_3.fst (Arg.var p.fst, ())))
                                  (Expr.jump Js_3.fst (Arg.var p.fst, ()))))
                          (Expr.jump Js_2.fst (Arg.var p.fst, ())))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.snd.fst, Arg.imm 2, ()) } fun p_6 =>
                        Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_6.fst, ()))))
                (Expr.jump J_done (Arg.var p.fst, Arg.var p.snd.fst, ())))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var flag0, Arg.var off0, ()))) m := by
  refine wp_loop_inv (ts := [.bool, i64])
    (fun _ ml => m = ml) (fun (_, o, ()) _ => endOff.toNat - o.toNat) ?_ ?_
  · intro _ hW
    sym =>
      fsteps_nogrp
      ftactic => exact rfl
  · rintro _ ⟨fl, o, ⟨⟩⟩ ml rfl hW
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic => exact rfl
      · ftactic =>
          have ho_lt : o.toNat < endOff.toNat := by assumption
          refine wp_join_group (ts := [.bool, i64])
            (fun (_, o', ()) mx => m = mx ∧ o.toNat < o'.toNat) ?_ ?_
          · rintro _ ⟨fl', o', ⟨⟩⟩ mx ⟨rfl, hgt⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => omega
              · ftactic => exact rfl
          · intro _ hStep
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group (ts := [.bool]) (fun _ mx => m = mx) ?_ ?_
                  · rintro _ ⟨fl', ⟨⟩⟩ mx rfl
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, by grind⟩
                  · intro _ hBin
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_group (ts := [.bool]) (fun _ mx => m = mx) ?_ ?_
                          · rintro _ ⟨_, ⟨⟩⟩ mx rfl
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic => exact rfl
                          · intro _ hOr
                            cases isEq <;> dsimp only
                            · sym =>
                                fsteps_nogrp
                                all_goals ftactic => exact rfl
                            · sym =>
                                fsteps_nogrp
                                all_goals ftactic => exact rfl
                      · ftactic => exact rfl
              · ftactic => exact ⟨rfl, by grind⟩
      · ftactic => exact rfl

private theorem polar_lit_loop_wp (Γ : Env) {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {m : Mem 64} {h : FullHdr} (vals : List (BitVec 8)) (ar : List (BitVec 32))
    {R : Mem 64 → Prop} {p : Val i64} {sz : BitVec 32}
    {J_done : Cont [.bool, .bool, .bool, i32]}
    (hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hcv_lt : 2 * h.cur_vars.toNat ≤ vals.length)
    (hp3sz : p.toNat + 3 + sz.toNat ≤ ar.length)
    (hm : (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆ R) m)
    (hDone : ∀ xs m', m = m' → J_done xs m') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[.bool, .bool, i32]]) =>
          Blocks.cons
            (fun (st : Tup Val [.bool, .bool, i32]) =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                          args := (Arg.var st.snd.snd.fst, Arg.var sz, ()) } fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p, Arg.imm 3, ()) } fun p_2 =>
                 Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var st.snd.snd.fst, ()) } fun p_3 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p_2.fst, Arg.var p_3.fst, ()) } fun p_4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var h.arena, Arg.var p_5.fst, ()) } fun p_6 =>
                 Expr.load i32 (Arg.var p_6.fst) fun ld =>
                   Expr.group
                     (fun (_ : Tup Cont [[.bool, .bool, .bool]]) =>
                       Blocks.cons
                         (fun p_7 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var st.snd.snd.fst, Arg.imm 1, ()) } fun p_8 =>
                           Expr.jump Js.fst (Arg.var p_7.snd.fst, Arg.var p_7.snd.snd.fst,
                             Arg.var p_8.fst, ()))
                         Blocks.nil)
                     fun Js_1 =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var ld, ()) } fun p_7 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                               args := (Arg.var p_7.fst, Arg.var (h.cur_vars <<< (1 : Nat)),
                                 ()) } fun p_8 =>
                   Expr.jnz (Arg.var p_8.fst)
                     (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld, ()) } fun p_9 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.values, Arg.var p_9.fst, ()) } fun p_10 =>
                      Expr.load i8 (Arg.var p_10.fst) fun ld_1 =>
                        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                    args := (Arg.imm 0, ()) } fun p_11 =>
                        Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                    args := (Arg.var ld_1, ()) } fun p_12 =>
                        Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                    args := (Arg.var p_11.fst, ()) } fun p_13 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp .sgt i32 .bool rfl,
                                    args := (Arg.var p_12.fst, Arg.var p_13.fst, ()) } fun p_14 =>
                        Expr.jnz (Arg.var p_14.fst)
                          (Expr.jump J_done (Arg.imm true, Arg.var st.fst, Arg.var st.snd.fst,
                            Arg.var st.snd.snd.fst, ()))
                          (Expr.group
                            (fun (_ : Tup Cont [[.bool, .bool]]) =>
                              Blocks.cons
                                (fun p_15 =>
                                  Expr.jump Js_1.fst (Arg.imm false, Arg.var p_15.fst,
                                    Arg.var p_15.snd.fst, ()))
                                Blocks.nil)
                            fun Js_2 =>
                            Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                        args := (Arg.imm 0, ()) } fun p_15 =>
                            Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var ld_1, ()) } fun p_16 =>
                            Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var p_15.fst, ()) } fun p_17 =>
                            Expr.let_ { sig := [i32, i32], code := OpCode.cmp .sge i32 .bool rfl,
                                        args := (Arg.var p_16.fst, Arg.var p_17.fst, ()) }
                              fun p_18 =>
                            Expr.jnz (Arg.var p_18.fst)
                              (Expr.group
                                (fun (_ : Tup Cont [[.bool, .bool]]) =>
                                  Blocks.cons
                                    (fun p_19 =>
                                      Expr.jump Js_2.fst (Arg.var p_19.fst, Arg.var p_19.snd.fst,
                                        ()))
                                    Blocks.nil)
                                fun Js_3 =>
                                Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                            args := (Arg.var ld, Arg.imm 1, ()) } fun p_19 =>
                                Expr.let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                                            args := (Arg.var p_19.fst, Arg.imm 0, ()) } fun p_20 =>
                                Expr.jnz (Arg.var p_20.fst)
                                  (Expr.jump Js_3.fst (Arg.imm true, Arg.var st.snd.fst, ()))
                                  (Expr.jump Js_3.fst (Arg.var st.fst, Arg.imm true, ())))
                              (Expr.jump Js_2.fst (Arg.var st.fst, Arg.var st.snd.fst, ()))))
                     (Expr.jump Js_1.fst (Arg.imm false, Arg.var st.fst, Arg.var st.snd.fst, ())))
                (Expr.jump J_done (Arg.imm false, Arg.var st.fst, Arg.var st.snd.fst,
                  Arg.var st.snd.snd.fst, ())))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm false, Arg.imm false, Arg.imm 0, ()))) m := by
  refine wp_loop_inv (ts := [.bool, .bool, i32])
    (fun _ m4 => m = m4) (fun (_, _, k, ()) _ => sz.toNat - k.toNat) ?_ ?_
  · intro _ hKLoop
    sym =>
      fsteps_nogrp
      ftactic => exact rfl
  · rintro _ ⟨ap, an, k, ⟨⟩⟩ m4 rfl hKLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hsz32 : sz.toNat < 2 ^ 32 := sz.isLt
          refine wp_join_group (ts := [.bool, .bool, .bool]) (fun _ m5 => m = m5) ?_ ?_
          · rintro _ ⟨_, ap', an', ⟨⟩⟩ m5 rfl
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => grind
              · ftactic => exact rfl
          · intro _ hKNext
            sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic =>
                  refine wp_join_group (ts := [.bool, .bool]) (fun _ m5 => m = m5) ?_ ?_
                  · rintro _ ⟨_, _, ⟨⟩⟩ m5 rfl
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic => exact rfl
                  · intro _ hKGe
                    sym =>
                      fsteps
                      all_goals ftactic => exact rfl
              · ftactic => exact rfl
      · ftactic => exact rfl

public theorem kissat_lucky_polar_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, luckyPolarSpec a m Q X →
      Func.wp Γ kissat_lucky_polar_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ar, wvec, wstk, R, hok, hm, hQ⟩
  have hmv_lt := hok.max_vars_lt
  have har_lt := hok.arena_cap_lt
  have hwc_lt := hok.wcap_lt
  unfold dimacsBound at hmv_lt har_lt hwc_lt
  have hcv_le := hok.cur_vars_le
  have hal_le := hok.arena_len_le
  have hwl_le := hok.wlen_le
  have hvals_len := hok.vals_len
  have hfl_len := hok.fl_len
  have har_len := hok.ar_len
  have hwvec_len := hok.wvec_len
  have hwstk_len := hok.wstk_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by omega)
  unfold Func.wp kissat_lucky_polar_body
  dsimp only [LuckyPolarMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [.bool, .bool, i64]) (fun _ m1 => m = m1) ?_ ?_
      · rintro _ ⟨hn0, hp0, _, ⟨⟩⟩ m1 rfl
        rw [Blocks.get_here]; dsimp only
        refine wp_loop_inv (ts := [.bool, .bool, i64])
          (fun _ m2 => m = m2) (fun (_, _, v, ()) _ => h.cur_vars.toNat - v.toNat) ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic => exact rfl
        · rintro _ ⟨hn, hpo, v, ⟨⟩⟩ m2 rfl hLoop
          rw [Blocks.get_here]; dsimp only
          refine wp_join_group (ts := []) (fun _ m3 => m = m3) ?_ ?_
          · rintro _ ⟨⟩ m3 rfl
            rw [Blocks.get_here]
            sym =>
              fsteps
              all_goals ftactic => decide
          · intro _ hExit
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                  have hv_30 : v.toNat < 2 ^ 30 := by omega
                  have hv_fl : v.toNat < fl.length := by omega
                  have hv2_eq : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by grind
                  have hv2_vl : (v <<< (1 : Nat)).toNat < vals.length := by rw [hv2_eq]; omega
                  have hwi1_0 :
                      ((BitVec.setWidth 64 (BitVec.setWidth 32 ((v <<< (1 : Nat)) ||| 1#64))) <<<
                        (1 : Nat)).toNat = 4 * v.toNat + 2 := polar_widx_1 hv_30
                  have hwi0_0 :
                      ((BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< (1 : Nat)))) <<<
                        (1 : Nat)).toNat = 4 * v.toNat := polar_widx_0 hv_30
                  refine wp_join_group (ts := []) (fun _ m3 => m = m3) ?_ ?_
                  · rintro _ ⟨⟩ m3 rfl
                    rw [Blocks.get_here]
                    refine wp_join_group (ts := [.bool, .bool]) (fun _ m4 => m = m4) ?_ ?_
                    · rintro _ ⟨hn', hp', ⟨⟩⟩ m4 rfl
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic => grind
                        · ftactic => exact rfl
                    · intro _ hNextV
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_group (ts := [.bool, i64])
                              (fun _ m4 => m = m4) ?_ ?_
                            · rintro _ ⟨hn', _, ⟨⟩⟩ m4 rfl
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [.bool, i64])
                                    (fun _ m5 => m = m5) ?_ ?_
                                  · rintro _ ⟨hp', _, ⟨⟩⟩ m5 rfl
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact rfl
                                  · intro _ hW2Done
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hidx0_bv :
                                              (BitVec.setWidth 64
                                                (BitVec.setWidth 32 (v <<< (1 : Nat))) <<<
                                                  (1 : Nat) * 4#64).toNat / 4 = 4 * v.toNat := by
                                            grind
                                          have hidx1_bv :
                                              ((BitVec.setWidth 64
                                                (BitVec.setWidth 32 (v <<< (1 : Nat))) <<<
                                                  (1 : Nat) + 1#64) * 4#64).toNat / 4 =
                                                4 * v.toNat + 1 := by
                                            grind
                                          simp only [hidx0_bv, hidx1_bv]
                                          exact polar_watch_loop_wp Γ vals wstk true hnlits
                                            (by omega) (by grind) (by omega) (by framecalc) hW2Done
                                      all_goals ftactic => exact rfl
                            · intro _ hW1Done
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hidx0_bv :
                                        (BitVec.setWidth 64
                                          (BitVec.setWidth 32
                                            ((v <<< (1 : Nat)) ||| 1#64)) <<<
                                            (1 : Nat) * 4#64).toNat / 4 = 4 * v.toNat + 2 := by
                                      grind [bv64_shl1_or1_toNat]
                                    have hidx1_bv :
                                        ((BitVec.setWidth 64
                                          (BitVec.setWidth 32
                                            ((v <<< (1 : Nat)) ||| 1#64)) <<<
                                            (1 : Nat) + 1#64) * 4#64).toNat / 4 =
                                          4 * v.toNat + 3 := by
                                      grind [bv64_shl1_or1_toNat]
                                    simp only [hidx0_bv, hidx1_bv]
                                    exact polar_watch_loop_wp Γ vals wstk false hnlits (by omega)
                                      (by grind) (by omega) (by framecalc) hW1Done
                                all_goals ftactic => exact rfl
                        all_goals ftactic => exact rfl
                  · intro _ hGuard
                    sym =>
                      fsteps_nogrp
                      all_goals ftactic => exact rfl
              · ftactic => exact rfl
      · intro _ hArenaDone
        refine wp_loop_inv (ts := [.bool, .bool, i64])
          (fun _ m1 => m = m1) (fun (_, _, p, ()) _ => h.arena_len.toNat - p.toNat) ?_ ?_
        · intro _ hALoop
          sym =>
            fsteps_nogrp
            ftactic => exact rfl
        · rintro _ ⟨hn, hpo, p, ⟨⟩⟩ m1 rfl hALoop
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < h.arena_len.toNat := by assumption
                refine wp_join_group (ts := []) (fun _ m2 => m = m2) ?_ ?_
                · rintro _ ⟨⟩ m2 rfl
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _ (hNext _ m _ X ?_)
                      refine ⟨h, ar, array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆ R,
                        hok.toArenaOk, by dsimp only [Arg.val]; framecalc, ?_⟩
                      dsimp only [Arg.val]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [.bool, .bool]) (fun _ m3 => m = m3) ?_ ?_
                          · rintro _ ⟨hn', hp', ⟨⟩⟩ m3 rfl
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic => grind
                              · ftactic => exact rfl
                          · intro _ hAfterCl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hp3_le : p.toNat + 3 ≤ h.arena_len.toNat := by grind
                                  have hp_ar : p.toNat < ar.length := by omega
                                  have hp2_ar : p.toNat + 2 < ar.length := by omega
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (ts := [.bool, .bool])
                                        (fun _ m4 => m = m4) ?_ ?_
                                      · rintro _ ⟨hn', hp', ⟨⟩⟩ m4 rfl
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact rfl
                                      · intro _ hClDone
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hidx_p2_bv : ((p + 2#64) * 4#64).toNat / 4 =
                                                  p.toNat + 2 := by grind
                                              have hp3sz : p.toNat + 3 +
                                                  (ar[p.toNat + 2]'hp2_ar).toNat ≤ ar.length := by
                                                grind
                                              refine wp_join_group
                                                (ts := [.bool, .bool, .bool, i32])
                                                (fun _ m4 => m = m4) ?_ ?_
                                              · rintro _ ⟨_, _, _, _, ⟨⟩⟩ m4 rfl
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps
                                                  all_goals ftactic => exact rfl
                                              · intro _ hLitDone
                                                simp only [hidx_p2_bv]
                                                exact polar_lit_loop_wp Γ vals ar hnlits (by omega)
                                                  hp3sz (by framecalc) hLitDone
                                          all_goals ftactic => exact rfl
                              · ftactic => exact rfl
                · intro _ hAGuard
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => exact rfl
            · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
