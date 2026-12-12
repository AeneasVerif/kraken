/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Walk.ConnectHelpers
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Loop 2 & Loop 3 Factored WP Helpers for `kissat_walk_connect_occurrences`
(`Proofs.Walk.ConnectLoop3Helpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-! ## 1. Loop 2 (`while (l < two_v)`) -/

/-- C0 AST of Loop 2 (`while (l < two_v)`) of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop2Expr
    (two_v occ_cap trc tmk ws : Val i64)
    (rest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_2 : Tup Val [i64, i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_2.snd.fst, Arg.var two_v, ()) }
            fun p_3 =>
          Expr.jnz (Arg.var p_3.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.snd.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var trc, Arg.var p.fst, ()) }
              fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
              fun p =>
            Expr.group
              (fun _Js_1 =>
                Blocks.cons
                  (fun (p_4 : Tup Val [i64]) =>
                    Expr.group
                      (fun _Js_2 =>
                        Blocks.cons
                          (fun (p_c : Tup Val [i64]) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_2.snd.fst, Arg.imm 4, ()) }
                              fun p_5 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var tmk, Arg.var p_5.fst, ()) }
                              fun p_6 =>
                            Expr.let_
                              { sig := [i64], code := OpCode.trunc 64 32,
                                args := (Arg.var p_4.fst, ()) }
                              fun p_7 =>
                            Expr.store (Arg.var p_7.fst) (Arg.var p_6.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_2.snd.fst, Arg.imm 4, ()) }
                              fun p_8 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ws, Arg.var p_8.fst, ()) }
                              fun p_9 =>
                            Expr.let_
                              { sig := [i64], code := OpCode.trunc 64 32,
                                args := (Arg.var p_4.fst, ()) }
                              fun p_10 =>
                            Expr.store (Arg.var p_10.fst) (Arg.var p_9.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_4.fst, Arg.var p_c.fst, ()) }
                              fun p_n =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_2.snd.fst, Arg.imm 1, ()) }
                              fun p_11 =>
                            Expr.jump Js.fst (Arg.var p_n.fst, Arg.var p_11.fst, ()))))
                          Blocks.nil)
                      fun Js_c =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.var occ_cap, Arg.var p_4.fst, ()) }
                      fun p_5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.var p_5.fst, ()) }
                      fun p_6 =>
                    Expr.jnz (Arg.var p_6.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var occ_cap, Arg.var p_4.fst, ()) }
                        fun p_a =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_2.snd.fst, Arg.imm 4, ()) }
                        fun p_7 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var trc, Arg.var p_7.fst, ()) }
                        fun p_8 =>
                      Expr.let_
                        { sig := [i64], code := OpCode.trunc 64 32,
                          args := (Arg.var p_a.fst, ()) }
                        fun p_9 =>
                      Expr.store (Arg.var p_9.fst) (Arg.var p_8.fst)
                        (Expr.jump Js_c.fst (Arg.var p_a.fst, ())))
                      (Expr.jump Js_c.fst (Arg.var p.fst, ())))
                  Blocks.nil)
              fun Js_o =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                args := (Arg.var p_2.fst, Arg.var occ_cap, ()) }
              fun p_g =>
            Expr.jnz (Arg.var p_g.fst)
              (Expr.jump Js_o.fst (Arg.var occ_cap, ()))
              (Expr.jump Js_o.fst (Arg.var p_2.fst, ())))
            rest)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

/-- Soundness of Loop 2 (`while (l < two_v)`) of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trc1 scr1 : List (BitVec 32)} {m1 : Mem 64} {rest : Expr Val Cont [i64]}
    (hmx : h.max_vars.toNat < 2 ^ 29)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hws_len : vs.wsort.length = 2 * h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrc1 : trc1.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hocc_cap : (BitVec.ofNat 64 h.scratch_cap.toNat -
        (2200#64 + (ncl <<< 1) + ncl + ncl + ncl)).toNat =
      h.scratch_cap.toNat - (2200 + 5 * ncl.toNat))
    (hm1 : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr1 m1)
    (hrest : ∀ ws2 tmk2 trc2 m2,
      ws2.length = vs.wsort.length → tmk2.length = vs.tarjan_mark.length →
      trc2.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R ws2 tmk2 trc2 scr1 m2 →
      wp Γ Q X rest m2) :
    wp Γ Q X (connectLoop2Expr (h.cur_vars <<< 1)
      (BitVec.ofNat 64 h.scratch_cap.toNat - (2200#64 + (ncl <<< 1) + ncl + ncl + ncl))
      h.tarjan_reach h.tarjan_mark h.wsort rest) m1 := by
  refine wp_loop_inv
    (Inv := fun (off, l, ()) m2 =>
      ∃ ws2 tmk2 trc2, ws2.length = vs.wsort.length ∧ tmk2.length = vs.tarjan_mark.length ∧
        trc2.length = vs.tarjan_reach.length ∧
        off.toNat ≤ h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) ∧
        l.toNat ≤ 2 * h.cur_vars.toNat ∧ ConnectMem h hp vs R ws2 tmk2 trc2 scr1 m2)
    (μ := fun (_, l, ()) _ => 2 * h.cur_vars.toNat - l.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.wsort, vs.tarjan_mark, trc1, rfl, rfl, htrc1, Nat.zero_le _, Nat.zero_le _,
            hm1⟩)
    (fun _ ⟨off, l, ⟨⟩⟩ m2 ⟨ws2, tmk2, trc2, hws2, htmk2, htrc2, hoff_le, hl_le, hm2⟩ ih2 => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by rw [h2cv] at *; assumption
            have htrc_idx : (l * 4#64).toNat / 4 < trc2.length := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hl1 : (l + 1 : BitVec 64).toNat = l.toNat + 1 := by
              have : l.toNat < 2 ^ 30 := by omega
              bv_omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun (off', ()) mJ =>
                    mJ = m2 ∧ off'.toNat ≤ h.scratch_cap.toNat - (2200 + 5 * ncl.toNat)) ?_ ?_
                · rintro _ ⟨off', ⟨⟩⟩ mJ ⟨hmJ, hoff'⟩
                  rw [hmJ]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i64])
                        (fun (cnt', ()) m3 =>
                          ∃ trc3, trc3.length = vs.tarjan_reach.length ∧
                            off'.toNat + cnt'.toNat ≤ h.scratch_cap.toNat - (2200 + 5 * ncl.toNat) ∧
                            ConnectMem h hp vs R ws2 tmk2 trc3 scr1 m3) ?_ ?_
                      · rintro _ ⟨cnt', ⟨⟩⟩ m3 ⟨trc3, htrc3, hsum_le, hm3⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic =>
                              rename_i _ tmk3 _ htmk3 _ _ ws3 _ hws3 hm3s
                              exact ⟨ws3, tmk3, trc3, by omega, by omega, htrc3,
                                by bv_omega, by omega, by framecalc using hm3s⟩
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i _ trc3 _ htrc3 hm3
                              exact ⟨trc3, by omega, connect_lim_avail hsc h5ncl hoff',
                                by framecalc using hm3⟩
                          · ftactic =>
                              have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
                                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                  Nat.mod_eq_of_lt (by omega)]
                                omega
                              have htrc_lt := trc2[l.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].isLt
                              have hteq : trc2[(l * 4#64).toNat / 4] =
                                  trc2[l.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] := by
                                congr 1
                              refine ⟨trc2, htrc2, ?_, hm2⟩
                              rw [hteq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                              have hmod1 : (2200 + (ncl <<< 1).toNat + ncl.toNat + ncl.toNat +
                                  ncl.toNat) % 2 ^ 64 = 2200 + 5 * ncl.toNat := by
                                rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
                              rw [hmod1] at hc
                              omega
                · intro _ _
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, by first | exact hoff_le | (rw [hocc_cap]; omega)⟩
        · ftactic => exact hrest ws2 tmk2 trc2 m2 hws2 htmk2 htrc2 hm2)

/-! ## 2. Loop 3 (`while (c < ncl)`) Helpers -/

/-- Helper emitting one occurrence-list write for a single literal `lit` in Loop 3. -/
public noncomputable abbrev connectLoop3LitExpr
    (two_v vals wsort tmk trc scr occ_base scap : Val i64)
    (cb_val : Val i64) (lit : Val i32) (Js_out : Cont []) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
    fun p_33 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
      args := (Arg.var p_33.fst, Arg.var two_v, ()) }
    fun p_34 =>
  Expr.jnz (Arg.var p_34.fst)
    (Expr.let_
      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
      fun p_35 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var vals, Arg.var p_35.fst, ()) }
      fun p_36 =>
    Expr.load i8 (Arg.var p_36.fst) fun ld_v =>
    Expr.let_
      { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
      fun p_37 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_v, ()) }
      fun p_38 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_37.fst, ()) }
      fun p_39 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_38.fst, Arg.var p_39.fst, ()) }
      fun p_40 =>
    Expr.jnz (Arg.var p_40.fst)
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
        fun p_41 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_41.fst, Arg.imm 4, ()) }
        fun p_42 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var wsort, Arg.var p_42.fst, ()) }
        fun p_43 =>
      Expr.load i32 (Arg.var p_43.fst) fun ld_w =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_w, ()) }
        fun p_44 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
        fun p_45 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_45.fst, Arg.imm 4, ()) }
        fun p_46 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmk, Arg.var p_46.fst, ()) }
        fun p_47 =>
      Expr.load i32 (Arg.var p_47.fst) fun ld_m =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_m, ()) }
        fun p_48 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
        fun p_49 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_49.fst, Arg.imm 4, ()) }
        fun p_50 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var trc, Arg.var p_50.fst, ()) }
        fun p_51 =>
      Expr.load i32 (Arg.var p_51.fst) fun ld_r =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_r, ()) }
        fun p_52 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p_48.fst, Arg.var p_52.fst, ()) }
        fun p_53 =>
      Expr.group
        (fun _Js_3 =>
          Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js_out ()) Blocks.nil)
        fun Js_e =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
          args := (Arg.var p_44.fst, Arg.var p_53.fst, ()) }
        fun p_54 =>
      Expr.jnz (Arg.var p_54.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var occ_base, Arg.var p_44.fst, ()) }
          fun p_55 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
            args := (Arg.var p_55.fst, Arg.var scap, ()) }
          fun p_56 =>
        Expr.jnz (Arg.var p_56.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var occ_base, Arg.var p_44.fst, ()) }
            fun p_57 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_57.fst, Arg.imm 4, ()) }
            fun p_58 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var scr, Arg.var p_58.fst, ()) }
            fun p_59 =>
          Expr.let_
            { sig := [i64], code := OpCode.trunc 64 32,
              args := (Arg.var cb_val, ()) }
            fun p_60 =>
          Expr.store (Arg.var p_60.fst) (Arg.var p_59.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
            fun p_61 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_61.fst, Arg.imm 4, ()) }
            fun p_62 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var wsort, Arg.var p_62.fst, ()) }
            fun p_63 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p_44.fst, Arg.imm 1, ()) }
            fun p_64 =>
          Expr.let_
            { sig := [i64], code := OpCode.trunc 64 32,
              args := (Arg.var p_64.fst, ()) }
            fun p_65 =>
          Expr.store (Arg.var p_65.fst) (Arg.var p_63.fst)
            (Expr.jump Js_e.fst ())))
          (Expr.jump Js_e.fst ()))
        (Expr.jump Js_e.fst ()))
      (Expr.jump Js_out ()))
    (Expr.jump Js_out ())

private theorem connect_occ_lit_ge {ncl : BitVec 64} {ld_w : BitVec 32} {scap : Nat}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hc : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl + ld_w.setWidth 64).toNat < scap) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl) + ld_w.setWidth 64) *
      4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hw := ld_w.isLt
  have h64 : (ld_w.setWidth 64).toNat = ld_w.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : ((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl) + ld_w.setWidth 64).toNat =
      2200 + 5 * ncl.toNat + ld_w.toNat := by bv_omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hsum,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
  omega

/-- Soundness of one occurrence-list write in Loop 3. -/
public theorem connect_loop3_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl cb_val : BitVec 64} {lit : Val i32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64} {Js_out : Cont []}
    (_hmx : h.max_vars.toNat < 2 ^ 29)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hws_cap : vs.wsort.length = 2 * h.max_vars.toNat)
    (hws_len : ws.length = vs.wsort.length)
    (htmk_cap : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = vs.tarjan_mark.length)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrc_len : trc.length = vs.tarjan_reach.length)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hpre : WalkScrPrefixPres vs.scratch_buf scr)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJs : ∀ ws' scr' m', ws'.length = vs.wsort.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' →
      ConnectMem h hp vs R ws' tmk trc scr' m' → Js_out () m') :
    wp Γ Q X (connectLoop3LitExpr (h.cur_vars <<< 1) h.values h.wsort h.tarjan_mark
      h.tarjan_reach h.scratch_buf (2200#64 + (ncl <<< 1) + ncl + ncl + ncl)
      h.scratch_cap cb_val lit Js_out) m := by
  have hsh_ncl : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
          have := lit.isLt; rw [h2cv] at *; omega
        have hw_idx : (lit.setWidth 64 * 4#64).toNat / 4 < ws.length := by
          have := lit.isLt; bv_omega
        have hm_idx : (lit.setWidth 64 * 4#64).toNat / 4 < tmk.length := by
          have := lit.isLt; bv_omega
        have hr_idx : (lit.setWidth 64 * 4#64).toNat / 4 < trc.length := by
          have := lit.isLt; bv_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join0
                (fun m1 => ∃ ws1 scr1, ws1.length = vs.wsort.length ∧
                  scr1.length = vs.scratch_buf.length ∧
                  WalkScrPrefixPres vs.scratch_buf scr1 ∧ ConnectMem h hp vs R ws1 tmk trc scr1 m1)
                ?_ ?_
              · rintro _ m1 ⟨ws1, scr1, hws1, hscr1, hpre1, hm1⟩
                sym => fsteps_nogrp; ftactic => exact hJs ws1 scr1 m1 hws1 hscr1 hpre1 hm1
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i _ pk0 hpk0 _ _ _ pk1 hpk1 _ hm1
                      refine ⟨pk1, pk0, by omega, by omega, ?_, by framecalc using hm1⟩
                      rw [hpk0]
                      have hld_w := ws[lit.toNat].isLt
                      have h64 : (ws[lit.toNat].setWidth 64).toNat = ws[lit.toNat].toNat := by
                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                      have hocc_lt_u : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl +
                          ws[lit.toNat].setWidth 64).toNat < h.scratch_cap.toNat := by
                        bv_omega
                      exact walkScrPrefixPres_trans hpre
                        (walkScrPrefixPres_set_ge (connect_occ_lit_ge hsc h5ncl hocc_lt_u))
                  · ftactic => exact ⟨ws, scr, hws_len, hscr_len, hpre, hm⟩
                  · ftactic => exact ⟨ws, scr, hws_len, hscr_len, hpre, hm⟩
          · ftactic => exact hJs ws scr m hws_len hscr_len hpre hm
    · ftactic => exact hJs ws scr m hws_len hscr_len hpre hm

/-- Binary-clause branch in Loop 3 of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop3BinExpr
    (two_v vals wsort tmk trc scr occ_base scap cb_val : Val i64)
    (p_l0 ld_11 : Val i32) (Js_c : Cont []) : Expr Val Cont [i64] :=
  Expr.group
    (fun _Js_1 =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.group
            (fun _Js_2 => Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js_c ()) Blocks.nil)
            fun Js_k =>
          connectLoop3LitExpr two_v vals wsort tmk trc scr occ_base scap cb_val ld_11 Js_k.fst)
        Blocks.nil)
    fun Js_nxt =>
  connectLoop3LitExpr two_v vals wsort tmk trc scr occ_base scap cb_val p_l0 Js_nxt.fst

/-- Soundness of binary-clause branch in Loop 3. -/
public theorem connect_loop3_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl cb_val : BitVec 64} {p_l0 ld_11 : Val i32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64} {Js_c : Cont []}
    (hmx : h.max_vars.toNat < 2 ^ 29)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hws_cap : vs.wsort.length = 2 * h.max_vars.toNat)
    (hws_len : ws.length = vs.wsort.length)
    (htmk_cap : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = vs.tarjan_mark.length)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrc_len : trc.length = vs.tarjan_reach.length)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hpre : WalkScrPrefixPres vs.scratch_buf scr)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJs_c : ∀ ws' scr' m', ws'.length = vs.wsort.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' →
      ConnectMem h hp vs R ws' tmk trc scr' m' → Js_c () m') :
    wp Γ Q X (connectLoop3BinExpr (h.cur_vars <<< 1) h.values h.wsort h.tarjan_mark
      h.tarjan_reach h.scratch_buf (2200#64 + (ncl <<< 1) + ncl + ncl + ncl)
      h.scratch_cap cb_val p_l0 ld_11 Js_c) m := by
  refine wp_join0
    (fun m1 => ∃ ws1 scr1, ws1.length = vs.wsort.length ∧ scr1.length = vs.scratch_buf.length ∧
      WalkScrPrefixPres vs.scratch_buf scr1 ∧ ConnectMem h hp vs R ws1 tmk trc scr1 m1) ?_ ?_
  · rintro _ m1 ⟨ws1, scr1, hws1, hscr1, hpre1, hm1⟩
    refine wp_join0
      (fun m2 => ∃ ws2 scr2, ws2.length = vs.wsort.length ∧ scr2.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scr2 ∧ ConnectMem h hp vs R ws2 tmk trc scr2 m2) ?_ ?_
    · rintro _ m2 ⟨ws2, scr2, hws2, hscr2, hpre2, hm2⟩
      sym => fsteps_nogrp; ftactic => exact hJs_c ws2 scr2 m2 hws2 hscr2 hpre2 hm2
    · intro _ hJs_k
      exact connect_loop3_lit_wp hmx hsc hcv_le h5ncl hvals_len hws_cap hws1 htmk_cap htmk_len
        htrc_cap htrc_len hscr_cap hscr1 h2cv hpre1 hm1 fun ws2 scr2 m2 hws2 hscr2 hpre2 hm2 =>
          hJs_k m2 ⟨ws2, scr2, hws2, hscr2, hpre2, hm2⟩
  · intro _ hJs_nxt
    exact connect_loop3_lit_wp hmx hsc hcv_le h5ncl hvals_len hws_cap hws_len htmk_cap htmk_len
      htrc_cap htrc_len hscr_cap hscr_len h2cv hpre hm fun ws1 scr1 m1 hws1 hscr1 hpre1 hm1 =>
        hJs_nxt m1 ⟨ws1, scr1, hws1, hscr1, hpre1, hm1⟩

/-- Inner `while (j < csz)` loop in Loop 3 of `kissat_walk_connect_occurrences`. -/
public noncomputable abbrev connectLoop3JExpr
    (two_v vals arena wsort tmk trc scr occ_base scap cb_val : Val i64)
    (w0 csz : Val i32) (Js_out : Cont []) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_j =>
      Blocks.cons
        (fun (p : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var csz, ()) }
            fun p_42 =>
          Expr.jnz (Arg.var p_42.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var w0, ()) }
              fun p_43 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_43.fst, Arg.imm 3, ()) }
              fun p_44 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p_45 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_44.fst, Arg.var p_45.fst, ()) }
              fun p_46 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_46.fst, Arg.imm 4, ()) }
              fun p_47 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.var p_47.fst, ()) }
              fun p_48 =>
            Expr.load i32 (Arg.var p_48.fst) fun ld_13 =>
            Expr.group
              (fun _Js =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p.fst, Arg.imm 1, ()) }
                      fun p_n => Expr.jump Js_j.fst (Arg.var p_n.fst, ()))
                  Blocks.nil)
              fun Js_nxt =>
            connectLoop3LitExpr two_v vals wsort tmk trc scr occ_base scap cb_val ld_13
              Js_nxt.fst)
            (Expr.jump Js_out ()))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

/-- Soundness of inner `while (j < csz)` loop in Loop 3. -/
public theorem connect_loop3_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl cb_val : BitVec 64} {w0 csz : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64} {Js_out : Cont []}
    (hmx : h.max_vars.toNat < 2 ^ 29)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (_hal_lt : h.arena_len.toNat < 2 ^ 29)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hws_cap : vs.wsort.length = 2 * h.max_vars.toNat)
    (hws_len : ws.length = vs.wsort.length)
    (htmk_cap : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = vs.tarjan_mark.length)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrc_len : trc.length = vs.tarjan_reach.length)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (hwend : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ h.arena_len.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hpre : WalkScrPrefixPres vs.scratch_buf scr)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJs : ∀ ws' scr' m', ws'.length = vs.wsort.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' →
      ConnectMem h hp vs R ws' tmk trc scr' m' → Js_out () m') :
    wp Γ Q X (connectLoop3JExpr (h.cur_vars <<< 1) h.values h.arena h.wsort h.tarjan_mark
      h.tarjan_reach h.scratch_buf (2200#64 + (ncl <<< 1) + ncl + ncl + ncl)
      h.scratch_cap cb_val w0 csz Js_out) m := by
  refine wp_loop_inv
    (Inv := fun (j, ()) mJ =>
      ∃ wsJ scrJ, wsJ.length = vs.wsort.length ∧ scrJ.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrJ ∧ j.toNat ≤ csz.toNat ∧
        ConnectMem h hp vs R wsJ tmk trc scrJ mJ)
    (μ := fun (j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨ws, scr, hws_len, hscr_len, hpre, Nat.zero_le _, hm⟩)
    (fun _ ⟨j, ⟨⟩⟩ mJ ⟨wsJ, scrJ, hwsJ, hscrJ, hpreJ, hj_le, hmJ⟩ ihJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : j.toNat < csz.toNat := by assumption
            have hjw := j.isLt; have hw0 := w0.isLt; have hcw := csz.isLt
            have hw0_64 : (w0.setWidth 64).toNat = w0.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hcsz_64 : (csz.setWidth 64).toNat = csz.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hsum_le : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hcsz_64] at hwend
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hwend
              exact hwend
            have hjj : (j.setWidth 64).toNat = j.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hadd3 :
                (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat = w0.toNat + 3 + j.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hjj]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have har_j : ((w0.setWidth 64 + 3#64 + j.setWidth 64) * 4#64).toNat / 4 <
                vs.arena.length := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hadd3, Nat.mod_eq_of_lt (by omega)]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join0
                  (fun m1 => ∃ ws1 scr1, ws1.length = vs.wsort.length ∧
                    scr1.length = vs.scratch_buf.length ∧
                    WalkScrPrefixPres vs.scratch_buf scr1 ∧
                    ConnectMem h hp vs R ws1 tmk trc scr1 m1)
                  ?_ ?_
                · rintro _ m1 ⟨ws1, scr1, hws1, hscr1, hpre1, hm1⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        simp only [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                    · ftactic =>
                        refine ⟨ws1, scr1, hws1, hscr1, hpre1, ?_, hm1⟩
                        simp only [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                · intro _ hJs_nxt
                  exact connect_loop3_lit_wp hmx hsc hcv_le h5ncl hvals_len hws_cap hwsJ htmk_cap
                    htmk_len htrc_cap htrc_len hscr_cap hscrJ h2cv hpreJ hmJ
                    fun ws1 scr1 m1 hws1 hscr1 hpre1 hm1 =>
                      hJs_nxt m1 ⟨ws1, scr1, hws1, hscr1, hpre1, hm1⟩
        · ftactic => exact hJs wsJ scrJ mJ hwsJ hscrJ hpreJ hmJ)

/-- `h.scratch_cap`-indexed wrapper for `connect_loop2_wp`. -/
public theorem connect_loop2_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trc1 scr1 : List (BitVec 32)} {m1 : Mem 64} {rest : Expr Val Cont [i64]}
    (hmx : h.max_vars.toNat < 2 ^ 29)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hws_len : vs.wsort.length = 2 * h.max_vars.toNat)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrc1 : trc1.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hocc_cap : (h.scratch_cap - (2200#64 + (ncl <<< 1) + ncl + ncl + ncl)).toNat =
      h.scratch_cap.toNat - (2200 + 5 * ncl.toNat))
    (hm1 : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr1 m1)
    (hrest : ∀ ws2 tmk2 trc2 m2,
      ws2.length = vs.wsort.length → tmk2.length = vs.tarjan_mark.length →
      trc2.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R ws2 tmk2 trc2 scr1 m2 →
      wp Γ Q X rest m2) :
    wp Γ Q X (connectLoop2Expr (h.cur_vars <<< 1)
      (h.scratch_cap - (2200#64 + (ncl <<< 1) + ncl + ncl + ncl))
      h.tarjan_reach h.tarjan_mark h.wsort rest) m1 := by
  have hsc_bv : BitVec.ofNat 64 h.scratch_cap.toNat = h.scratch_cap :=
    BitVec.eq_of_toNat_eq (by simp)
  have h2 := connect_loop2_wp (hp := hp) (R := R) (Q := Q) (X := X) (Γ := Γ)
    hmx hsc hcv_le h5ncl hws_len htmk_len htrc_cap htrc1 h2cv (by rw [hsc_bv]; exact hocc_cap)
    hm1 hrest
  rw [hsc_bv] at h2
  exact h2

end LeanQbe.T.Examples.Kissat.Proofs.Walk
