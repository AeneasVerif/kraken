/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_flip_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.FlipHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickTailHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_flip_literal`
(`Proofs.Walk.kissat_walk_flip_literal`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private theorem bv32_xor1_lt {x : BitVec 32} {cv : Nat} (hx : x.toNat < 2 * cv) :
    (x ^^^ 1#32).toNat < 2 * cv := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
  have h : x.toNat ^^^ 1 = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 := by
    change litNeg x.toNat = _; rw [litNeg_eq]
  rw [h]; split <;> omega

private abbrev flipPhase2Expr (J2 : Cont [i64, i64])
    (scr scap sat_b upos_b unsat_b occ_b ncl off_b len_b cur_u : Val i64) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p_51 =>
  Expr.let_ ⟨OpCode.cmp .ule i64 Ty.bool rfl, (Arg.var off_b, Arg.var p_51.fst, ()) ⟩ fun p_52 =>
  Expr.jnz (Arg.var p_52.fst)
    (Expr.group
      (fun _Js_1 =>
        Blocks.cons
          (fun (p_53 : Tup Val [i64]) =>
            Expr.group
              (fun Js_2 =>
                Blocks.cons
                  (fun (p_54 : Tup Val [i64, i64]) =>
                    Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                      (Arg.var p_54.snd.fst, Arg.var p_53.fst, ()) ⟩ fun p_55 =>
                    Expr.jnz (Arg.var p_55.fst)
                      (Expr.let_ ⟨OpCode.add i64, (Arg.var occ_b, Arg.var off_b, ()) ⟩ fun p_56 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var p_56.fst, Arg.var p_54.snd.fst, ()) ⟩
                        fun p_57 =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p_57.fst, Arg.imm 4, ()) ⟩ fun p_58 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_58.fst, ()) ⟩ fun p_59 =>
                      Expr.load i32 (Arg.var p_59.fst) fun ld =>
                      Expr.group
                        (fun _Js =>
                          Blocks.cons
                            (fun (p : Tup Val [i64]) =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var p_54.snd.fst, Arg.imm 1, ()) ⟩
                                fun p_60 =>
                              Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p_60.fst, ()))
                            Blocks.nil)
                        fun Js =>
                        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_60 =>
                        Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                          (Arg.var p_60.fst, Arg.var ncl, ()) ⟩ fun p_61 =>
                        Expr.jnz (Arg.var p_61.fst)
                          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_62 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var sat_b, Arg.var p_62.fst, ()) ⟩
                            fun p_63 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_63.fst, Arg.imm 4, ()) ⟩ fun p_64 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_64.fst, ()) ⟩
                            fun p_65 =>
                          Expr.load i32 (Arg.var p_65.fst) fun ld_6 =>
                          Expr.group
                            (fun _Js_3 =>
                              Blocks.cons
                                (fun (p : Tup Val [i64, i32]) =>
                                  Expr.jump Js.fst (Arg.var p.fst, ()))
                                Blocks.nil)
                            fun Js =>
                            Expr.let_ ⟨OpCode.cmp .ugt i32 Ty.bool rfl,
                              (Arg.var ld_6, Arg.imm 0, ()) ⟩ fun p_66 =>
                            Expr.jnz (Arg.var p_66.fst)
                              (Expr.let_ ⟨OpCode.sub i32, (Arg.var ld_6, Arg.imm 1, ()) ⟩
                                fun p_67 =>
                              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_68 =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var sat_b, Arg.var p_68.fst, ()) ⟩
                                fun p_69 =>
                              Expr.let_ ⟨OpCode.mul i64, (Arg.var p_69.fst, Arg.imm 4, ()) ⟩
                                fun p_70 =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_70.fst, ()) ⟩
                                fun p_71 =>
                              Expr.store (Arg.var p_67.fst) (Arg.var p_71.fst)
                                (Expr.group
                                  (fun _Js_3 =>
                                    Blocks.cons
                                      (fun (p : Tup Val [i64]) =>
                                        Expr.jump Js.fst (Arg.var p.fst, Arg.var p_67.fst, ()))
                                      Blocks.nil)
                                  fun Js =>
                                  Expr.let_ ⟨OpCode.cmp .eq i32 Ty.bool rfl,
                                    (Arg.var p_67.fst, Arg.imm 0, ()) ⟩ fun p_72 =>
                                  Expr.jnz (Arg.var p_72.fst)
                                    (Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                                      (Arg.var p_54.fst, Arg.var ncl, ()) ⟩ fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p =>
                                      Expr.let_ ⟨OpCode.add i64,
                                        (Arg.var upos_b, Arg.var p.fst, ()) ⟩ fun p =>
                                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ()) ⟩
                                        fun p =>
                                      Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p.fst, ()) ⟩
                                        fun p =>
                                      Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_54.fst, ()) ⟩
                                        fun p_73 =>
                                      Expr.store (Arg.var p_73.fst) (Arg.var p.fst)
                                        (Expr.let_ ⟨OpCode.add i64,
                                          (Arg.var unsat_b, Arg.var p_54.fst, ()) ⟩ fun p =>
                                        Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ()) ⟩
                                          fun p =>
                                        Expr.let_ ⟨OpCode.add i64,
                                          (Arg.var scr, Arg.var p.fst, ()) ⟩ fun p =>
                                        Expr.store (Arg.var ld) (Arg.var p.fst)
                                          (Expr.let_ ⟨OpCode.add i64,
                                            (Arg.var p_54.fst, Arg.imm 1, ()) ⟩ fun p =>
                                          Expr.jump Js.fst (Arg.var p.fst, ()))))
                                      (Expr.jump Js.fst (Arg.var p_54.fst, ())))
                                    (Expr.jump Js.fst (Arg.var p_54.fst, ()))))
                              (Expr.jump Js.fst (Arg.var p_54.fst, Arg.var ld_6, ())))
                          (Expr.jump Js.fst (Arg.var p_54.fst, ())))
                      (Expr.jump J2 (Arg.var p_54.fst, Arg.var p_53.fst, ())))
                  Blocks.nil)
              fun Js => Expr.jump Js.fst (Arg.var cur_u, Arg.imm 0, ()))
          Blocks.nil)
      fun Js =>
      Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p =>
      Expr.let_ ⟨OpCode.sub i64, (Arg.var p.fst, Arg.var off_b, ()) ⟩ fun p =>
      Expr.let_ ⟨OpCode.cmp .ugt i64 Ty.bool rfl, (Arg.var len_b, Arg.var p.fst, ()) ⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p =>
        Expr.let_ ⟨OpCode.sub i64, (Arg.var p.fst, Arg.var off_b, ()) ⟩ fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ()))
        (Expr.jump Js.fst (Arg.var len_b, ())))
    (Expr.jump J2 (Arg.var cur_u, Arg.var len_b, ()))

private theorem flip_phase2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (J2 : Cont [i64, i64])
    {h : FullHdr} {hp sat_b upos_b unsat_b occ_b ncl off_b len_b cur_u1 : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {wv1 : List (BitVec 8)}
    {scr1 : List (BitVec 32)} {m2 : Mem 64}
    (hsc : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr1 : scr1.length = vs.scratch_buf.length)
    (hpres1 : WalkScrPrefixPres vs.scratch_buf scr1)
    (hsat : 2200 ≤ sat_b.toNat ∧ sat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hupos : 2200 ≤ upos_b.toNat ∧ upos_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hunsat : 2200 ≤ unsat_b.toNat ∧ unsat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hocc : 2200 ≤ occ_b.toNat ∧ occ_b.toNat ≤ h.scratch_cap.toNat)
    (hoff_lt : off_b.toNat < 2 ^ 32)
    (_hlen_lt : len_b.toNat < 2 ^ 32)
    (hcu1 : cur_u1.toNat ≤ ncl.toNat)
    (hm2 : FlipMem h hp vs R wv1 scr1 m2)
    (hJ : ∀ (cu k : Val i64) (m : Mem 64),
      cu.toNat ≤ ncl.toNat →
      (∃ scrL, scrL.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrL ∧ FlipMem h hp vs R wv1 scrL m) →
      J2 (cu, k, ()) m) :
    wp Γ Q X (flipPhase2Expr J2 h.scratch_buf h.scratch_cap sat_b upos_b unsat_b occ_b ncl
      off_b len_b cur_u1) m2 := by
  have hsc' := hsc; unfold dimacsBound at hsc'
  let tr := @walkScrPrefixPres_trans
  let sg := @walkScrPrefixPres_set_ge
  have hs1 : (h.scratch_cap - occ_b).toNat = h.scratch_cap.toNat - occ_b.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hocc.2)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hle_b : off_b.toNat ≤ h.scratch_cap.toNat - occ_b.toNat := by omega
        refine wp_join_group (ts := [i64])
          (fun p mB => mB = m2 ∧ p.fst.toNat ≤ h.scratch_cap.toNat - occ_b.toNat - off_b.toNat)
          ?_ ?_
        · intro _ ⟨len_b', ⟨⟩⟩ mB ⟨hmB, hlb⟩
          rw [hmB]; dsimp only [Blocks.get, Prod.fst] at *
          refine wp_loop_inv (ts := [i64, i64])
            (fun (cu, k, ()) mL =>
              cu.toNat ≤ ncl.toNat ∧ k.toNat ≤ len_b'.toNat ∧
              ∃ scrL, scrL.length = vs.scratch_buf.length ∧
                WalkScrPrefixPres vs.scratch_buf scrL ∧ FlipMem h hp vs R wv1 scrL mL)
            (fun (_, k, ()) _ => len_b'.toNat - k.toNat) ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨hcu1, Nat.zero_le _, scr1, hscr1, hpres1, hm2⟩
          · intro _ ⟨cuL, kL, ⟨⟩⟩ mL ⟨hcuL, hkL, scrL, hscrL, hpresL, hmL⟩ _ih2
            simp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : kL.toNat < len_b'.toNat := by assumption
                  have hbo_eq : (occ_b + off_b).toNat = occ_b.toNat + off_b.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  obtain ⟨_, hocc_a, hocc_d⟩ :=
                    flip_idx_add_64_ge_2200 (occ_b + off_b) kL (cap := scrL.length)
                      (by omega) (by omega) (by rw [hscrL, hscr_len]; exact hsc)
                  have hmL_u := hmL
                  unfold FlipMem at hmL_u
                  have h4_lt : 4 * (occ_b + off_b + kL).toNat < 2 ^ 64 := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try dsimp only [Prod.fst]
                      refine wp_join_group (ts := [i64])
                        (fun q mN =>
                          q.fst.toNat ≤ ncl.toNat ∧
                          ∃ scrN, scrN.length = vs.scratch_buf.length ∧
                            WalkScrPrefixPres vs.scratch_buf scrN ∧
                            FlipMem h hp vs R wv1 scrN mN) ?_ ?_
                      · intro _ ⟨cuN, ⟨⟩⟩ mN ⟨hcuN, scrN, hscrN, hpresN, hmN⟩
                        dsimp only [Blocks.get, Prod.fst] at *
                        have hk1 : (kL + 1).toNat = kL.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hk1]; omega
                          · ftactic => exact ⟨hcuN, by rw [hk1]; omega, scrN, hscrN, hpresN, hmN⟩
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hbok : (occ_b + off_b + kL).toNat =
                                  occ_b.toNat + off_b.toNat + kL.toNat := by
                                rw [BitVec.toNat_add, hbo_eq, Nat.mod_eq_of_lt (by omega)]
                              let c2 := scrL[(occ_b + off_b + kL).toNat]'hocc_a
                              have hc2_lt : c2.toNat < ncl.toNat := by
                                dsimp only [c2]; simp only [hbok]; assumption
                              obtain ⟨hs_ge, hs_a, hs_d⟩ :=
                                flip_idx_add_32_ge_2200 sat_b c2 (cap := scrL.length)
                                  (by omega) (by omega)
                                  (by rw [hscrL, hscr_len]; exact hsc)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i64, i32])
                                    (fun q mM =>
                                      q.fst.toNat ≤ ncl.toNat ∧
                                      ∃ scrM, scrM.length = vs.scratch_buf.length ∧
                                        WalkScrPrefixPres vs.scratch_buf scrM ∧
                                        FlipMem h hp vs R wv1 scrM mM) ?_ ?_
                                  · intro _ ⟨cuM, _scM, ⟨⟩⟩ mM ⟨hcuM, scrM, hscrM, hpresM, hmM⟩
                                    dsimp only [Blocks.get, Prod.fst] at *
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact ⟨hcuM, scrM, hscrM, hpresM, hmM⟩
                                  · intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i pk_sc pk_sc_eq _ hm_s
                                          have hpres_s :
                                              WalkScrPrefixPres vs.scratch_buf pk_sc := by
                                            rw [pk_sc_eq]
                                            exact walkScrPrefixPres_trans hpresL
                                              (walkScrPrefixPres_set_ge (by omega))
                                          have hlen_s : pk_sc.length = vs.scratch_buf.length := by
                                            rw [pk_sc_eq, List.length_set, hscrL]
                                          refine wp_join_group (ts := [i64])
                                            (fun q mW =>
                                              q.fst.toNat ≤ ncl.toNat ∧
                                              ∃ scrW, scrW.length = vs.scratch_buf.length ∧
                                                WalkScrPrefixPres vs.scratch_buf scrW ∧
                                                FlipMem h hp vs R wv1 scrW mW) ?_ ?_
                                          · intro _ ⟨cuW, ⟨⟩⟩ mW ⟨hcuW, scrW, hscrW, hpresW, hmW⟩
                                            dsimp only [Blocks.get, Prod.fst] at *
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact ⟨hcuW, scrW, hscrW, hpresW, hmW⟩
                                          · intro _ _
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hcu_lt : cuL.toNat < ncl.toNat := by
                                                    assumption
                                                  obtain ⟨hup_ge, hup_a, hup_d⟩ :=
                                                    flip_idx_add_32_ge_2200 upos_b c2
                                                      (cap := pk_sc.length) (by omega)
                                                      (by omega)
                                                      (by rw [hlen_s, hscr_len]; exact hsc)
                                                  obtain ⟨hun_ge, hun_a, hun_d⟩ :=
                                                    flip_idx_add_64_ge_2200 unsat_b cuL
                                                      (cap := pk_sc.length) (by omega)
                                                      (by omega)
                                                      (by rw [hlen_s, hscr_len]; exact hsc)
                                                  have hup_a' : (upos_b +
                                                      c2.setWidth 64).toNat < pk_sc.length :=
                                                    by omega
                                                  have hup_d' : ((upos_b + c2.setWidth 64) *
                                                      4#64).toNat / 4 < pk_sc.length := by omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      have hcu1_eq : (cuL + 1).toNat =
                                                          cuL.toNat + 1 := by
                                                        rw [BitVec.toNat_add,
                                                          show (1 : BitVec 64).toNat = 1 from rfl,
                                                          Nat.mod_eq_of_lt (by omega)]
                                                      rename_i pk_u_eq _ _ _ _ _ _ _ pk_n
                                                        pk_n_eq _ hm_n
                                                      refine ⟨(by rw [hcu1_eq]; omega), pk_n,
                                                        ?_, ?_, ?_⟩
                                                      · simp only [*, List.length_set]
                                                      · rw [pk_n_eq, pk_u_eq]
                                                        refine walkScrPrefixPres_trans hpres_s
                                                          (walkScrPrefixPres_trans
                                                            (walkScrPrefixPres_set_ge (by omega))
                                                            (walkScrPrefixPres_set_ge (by omega)))
                                                      · framecalc using hm_n
                                              · ftactic =>
                                                  exact ⟨hcuL, pk_sc, hlen_s, hpres_s,
                                                    by framecalc using hm_s⟩
                                              · ftactic =>
                                                  exact ⟨hcuL, pk_sc, hlen_s, hpres_s,
                                                    by framecalc using hm_s⟩
                                      · ftactic => exact ⟨hcuL, scrL, hscrL, hpresL, hmL⟩
                          · ftactic => exact ⟨hcuL, scrL, hscrL, hpresL, hmL⟩
              · ftactic => exact hcuL
              · ftactic => exact ⟨scrL, hscrL, hpresL, hmL⟩
        · intro _ _
          have hs2 : (h.scratch_cap - occ_b - off_b).toNat =
              h.scratch_cap.toNat - occ_b.toNat - off_b.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hs1]; exact hle_b)), hs1]
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, Nat.le_of_eq hs2⟩
            · ftactic => exact ⟨rfl, by omega⟩
    · ftactic => exact hcu1
    · ftactic => exact ⟨scr1, hscr1, hpres1, hm2⟩

private abbrev flipPhase1Expr (J1 : Cont [i64, i64, i64])
    (scr scap sat_b upos_b unsat_b occ_b ncl off_m len_m cur_u : Val i64) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p_42 =>
  Expr.let_ ⟨OpCode.cmp .ule i64 Ty.bool rfl, (Arg.var off_m, Arg.var p_42.fst, ()) ⟩ fun p_43 =>
  Expr.jnz (Arg.var p_43.fst)
    (Expr.group
      (fun _Js_1 =>
        Blocks.cons
          (fun (p_44 : Tup Val [i64]) =>
            Expr.group
              (fun Js_2 =>
                Blocks.cons
                  (fun (p_45 : Tup Val [i64, i64, i64]) =>
                    Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                      (Arg.var p_45.snd.snd.fst, Arg.var p_44.fst, ()) ⟩ fun p_46 =>
                    Expr.jnz (Arg.var p_46.fst)
                      (Expr.let_ ⟨OpCode.add i64, (Arg.var occ_b, Arg.var off_m, ()) ⟩ fun p_47 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var p_47.fst, Arg.var p_45.snd.snd.fst, ()) ⟩
                        fun p_48 =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p_48.fst, Arg.imm 4, ()) ⟩ fun p_49 =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_49.fst, ()) ⟩ fun p_50 =>
                      Expr.load i32 (Arg.var p_50.fst) fun ld =>
                      Expr.group
                        (fun _Js =>
                          Blocks.cons
                            (fun (p : Tup Val [i64, i64]) =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var p_45.snd.snd.fst, Arg.imm 1, ()) ⟩
                                fun p_51 =>
                              Expr.jump Js_2.fst
                                (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_51.fst, ()))
                            Blocks.nil)
                        fun Js =>
                        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_51 =>
                        Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                          (Arg.var p_51.fst, Arg.var ncl, ()) ⟩ fun p_52 =>
                        Expr.jnz (Arg.var p_52.fst)
                          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_53 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var sat_b, Arg.var p_53.fst, ()) ⟩
                            fun p_54 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_54.fst, Arg.imm 4, ()) ⟩ fun p_55 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_55.fst, ()) ⟩
                            fun p_56 =>
                          Expr.load i32 (Arg.var p_56.fst) fun ld_6 =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_57 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var sat_b, Arg.var p_57.fst, ()) ⟩
                            fun p_58 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_58.fst, Arg.imm 4, ()) ⟩ fun p_59 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_59.fst, ()) ⟩
                            fun p_60 =>
                          Expr.let_ ⟨OpCode.add i32, (Arg.var ld_6, Arg.imm 1, ()) ⟩ fun p_61 =>
                          Expr.store (Arg.var p_61.fst) (Arg.var p_60.fst)
                            (Expr.group
                              (fun _Js_3 =>
                                Blocks.cons
                                  (fun (p : Tup Val [i64, i64]) =>
                                    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                                  Blocks.nil)
                              fun Js =>
                              Expr.let_ ⟨OpCode.cmp .eq i32 Ty.bool rfl,
                                (Arg.var ld_6, Arg.imm 0, ()) ⟩ fun p_62 =>
                              Expr.jnz (Arg.var p_62.fst)
                                (Expr.let_ ⟨OpCode.cmp .ugt i64 Ty.bool rfl,
                                  (Arg.var p_45.fst, Arg.imm 0, ()) ⟩ fun p_63 =>
                                Expr.jnz (Arg.var p_63.fst)
                                  (Expr.let_ ⟨OpCode.cmp .ule i64 Ty.bool rfl,
                                    (Arg.var p_45.fst, Arg.var ncl, ()) ⟩ fun p_64 =>
                                  Expr.jnz (Arg.var p_64.fst)
                                    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ()) ⟩ fun p_65 =>
                                    Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var upos_b, Arg.var p_65.fst, ()) ⟩ fun p_66 =>
                                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_66.fst, Arg.imm 4, ()) ⟩
                                      fun p_67 =>
                                    Expr.let_ ⟨OpCode.add i64, (Arg.var scr, Arg.var p_67.fst, ()) ⟩
                                      fun p_68 =>
                                    Expr.load i32 (Arg.var p_68.fst) fun ld_7 =>
                                    Expr.group
                                      (fun _Js_3 =>
                                        Blocks.cons
                                          (fun (p : Tup Val [i64, i64]) =>
                                            Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                                          Blocks.nil)
                                      fun Js =>
                                      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_7, ()) ⟩ fun p_69 =>
                                      Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                                        (Arg.var p_69.fst, Arg.var p_45.fst, ()) ⟩ fun p_70 =>
                                      Expr.jnz (Arg.var p_70.fst)
                                        (Expr.let_ ⟨OpCode.add i64,
                                          (Arg.var unsat_b, Arg.var p_45.fst, ()) ⟩ fun p_71 =>
                                        Expr.let_ ⟨OpCode.sub i64,
                                          (Arg.var p_71.fst, Arg.imm 1, ()) ⟩ fun p_72 =>
                                        Expr.let_ ⟨OpCode.mul i64,
                                          (Arg.var p_72.fst, Arg.imm 4, ()) ⟩ fun p_73 =>
                                        Expr.let_ ⟨OpCode.add i64,
                                          (Arg.var scr, Arg.var p_73.fst, ()) ⟩ fun p_74 =>
                                        Expr.load i32 (Arg.var p_74.fst) fun ld_8 =>
                                        Expr.group
                                          (fun _Js_3 =>
                                            Blocks.cons
                                              (fun (p_75 : Tup Val [i64]) =>
                                                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_7, ()) ⟩
                                                  fun p_76 =>
                                                Expr.let_ ⟨OpCode.add i64,
                                                  (Arg.var unsat_b, Arg.var p_76.fst, ()) ⟩
                                                  fun p_77 =>
                                                Expr.let_ ⟨OpCode.mul i64,
                                                  (Arg.var p_77.fst, Arg.imm 4, ()) ⟩
                                                  fun p_78 =>
                                                Expr.let_ ⟨OpCode.add i64,
                                                  (Arg.var scr, Arg.var p_78.fst, ()) ⟩
                                                  fun p_79 =>
                                                Expr.store (Arg.var ld_8) (Arg.var p_79.fst)
                                                  (Expr.group
                                                    (fun _Js_4 =>
                                                      Blocks.cons
                                                        (fun (_p : Tup Val []) =>
                                                          Expr.let_ ⟨OpCode.zext 32 64,
                                                            (Arg.var ld, ()) ⟩ fun p =>
                                                          Expr.let_ ⟨OpCode.add i64,
                                                            (Arg.var upos_b, Arg.var p.fst,
                                                                ()) ⟩ fun p =>
                                                          Expr.let_ ⟨OpCode.mul i64,
                                                            (Arg.var p.fst, Arg.imm 4,
                                                                ()) ⟩ fun p =>
                                                          Expr.let_ ⟨OpCode.add i64,
                                                            (Arg.var scr, Arg.var p.fst,
                                                                ()) ⟩ fun p =>
                                                          Expr.store
                                                            (Arg.imm (4294967295 : Val i32))
                                                            (Arg.var p.fst)
                                                            (Expr.let_ ⟨OpCode.sub i64,
                                                              (Arg.var p_45.fst,
                                                                  Arg.imm 1, ()) ⟩ fun p =>
                                                            Expr.jump Js.fst
                                                              (Arg.var p.fst,
                                                                Arg.var p_75.fst, ())))
                                                        Blocks.nil)
                                                    fun Js =>
                                                    Expr.let_ ⟨OpCode.zext 32 64,
                                                      (Arg.var ld_8, ()) ⟩ fun p_80 =>
                                                    Expr.let_ ⟨OpCode.cmp .ult i64 Ty.bool rfl,
                                                      (Arg.var p_80.fst, Arg.var ncl,
                                                          ()) ⟩ fun p =>
                                                    Expr.jnz (Arg.var p.fst)
                                                      (Expr.let_ ⟨OpCode.zext 32 64,
                                                        (Arg.var ld_8, ()) ⟩ fun p =>
                                                      Expr.let_ ⟨OpCode.add i64,
                                                        (Arg.var upos_b, Arg.var p.fst,
                                                            ()) ⟩ fun p =>
                                                      Expr.let_ ⟨OpCode.mul i64,
                                                        (Arg.var p.fst, Arg.imm 4,
                                                            ()) ⟩ fun p =>
                                                      Expr.let_ ⟨OpCode.add i64,
                                                        (Arg.var scr, Arg.var p.fst,
                                                            ()) ⟩ fun p =>
                                                      Expr.store (Arg.var ld_7) (Arg.var p.fst)
                                                        (Expr.jump Js.fst ()))
                                                      (Expr.jump Js.fst ())))
                                              Blocks.nil)
                                          fun Js =>
                                          Expr.let_ ⟨OpCode.cmp .ne i32 Ty.bool rfl,
                                            (Arg.var ld_8, Arg.var ld, ()) ⟩ fun p =>
                                          Expr.jnz (Arg.var p.fst)
                                            (Expr.let_ ⟨OpCode.add i64,
                                              (Arg.var p_45.snd.fst, Arg.imm 1, ()) ⟩
                                              fun p =>
                                            Expr.jump Js.fst (Arg.var p.fst, ()))
                                            (Expr.jump Js.fst (Arg.var p_45.snd.fst, ())))
                                        (Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_45.snd.fst,
                                          ())))
                                    (Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_45.snd.fst, ())))
                                  (Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_45.snd.fst, ())))
                                (Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_45.snd.fst, ()))))
                              (Expr.jump Js.fst (Arg.var p_45.fst, Arg.var p_45.snd.fst, ())))
                      (Expr.jump J1
                        (Arg.var p_45.fst, Arg.var p_45.snd.fst, Arg.var p_44.fst, ())))
                  Blocks.nil)
              fun Js => Expr.jump Js.fst (Arg.var cur_u, Arg.imm 0, Arg.imm 0, ()))
          Blocks.nil)
      fun Js =>
      Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p =>
      Expr.let_ ⟨OpCode.sub i64, (Arg.var p.fst, Arg.var off_m, ()) ⟩ fun p =>
      Expr.let_ ⟨OpCode.cmp .ugt i64 Ty.bool rfl, (Arg.var len_m, Arg.var p.fst, ()) ⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.sub i64, (Arg.var scap, Arg.var occ_b, ()) ⟩ fun p =>
        Expr.let_ ⟨OpCode.sub i64, (Arg.var p.fst, Arg.var off_m, ()) ⟩ fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ()))
        (Expr.jump Js.fst (Arg.var len_m, ())))
    (Expr.jump J1 (Arg.var cur_u, Arg.imm 0, Arg.var len_m, ()))

private theorem flip_phase1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (J1 : Cont [i64, i64, i64])
    {h : FullHdr} {hp sat_b upos_b unsat_b occ_b ncl off_m len_m cur_u0 : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {wv1 : List (BitVec 8)} {m1 : Mem 64}
    (hsc : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hsat : 2200 ≤ sat_b.toNat ∧ sat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hupos : 2200 ≤ upos_b.toNat ∧ upos_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hunsat : 2200 ≤ unsat_b.toNat ∧ unsat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat)
    (hocc : 2200 ≤ occ_b.toNat ∧ occ_b.toNat ≤ h.scratch_cap.toNat)
    (hoff_lt : off_m.toNat < 2 ^ 32)
    (_hlen_lt : len_m.toNat < 2 ^ 32)
    (hcu0 : cur_u0.toNat ≤ ncl.toNat)
    (hm1 : FlipMem h hp vs R wv1 vs.scratch_buf m1)
    (hJ : ∀ (cu sw k : Val i64) (m : Mem 64),
      cu.toNat ≤ ncl.toNat →
      (∃ scrL, scrL.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrL ∧ FlipMem h hp vs R wv1 scrL m) →
      J1 (cu, sw, k, ()) m) :
    wp Γ Q X (flipPhase1Expr J1 h.scratch_buf h.scratch_cap sat_b upos_b unsat_b occ_b ncl
      off_m len_m cur_u0) m1 := by
  have hsc' := hsc; unfold dimacsBound at hsc'
  let tr := @walkScrPrefixPres_trans
  let sg := @walkScrPrefixPres_set_ge
  have hs1 : (h.scratch_cap - occ_b).toNat = h.scratch_cap.toNat - occ_b.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hocc.2)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hle_m : off_m.toNat ≤ h.scratch_cap.toNat - occ_b.toNat := by omega
        refine wp_join_group (ts := [i64])
          (fun p mM => mM = m1 ∧ p.fst.toNat ≤ h.scratch_cap.toNat - occ_b.toNat - off_m.toNat)
          ?_ ?_
        · intro _ ⟨len_m', ⟨⟩⟩ mM ⟨hmM, hlm⟩
          rw [hmM]; dsimp only [Blocks.get, Prod.fst] at *
          refine wp_loop_inv (ts := [i64, i64, i64])
            (fun (cu, sw, k, ()) mL =>
              cu.toNat ≤ ncl.toNat ∧ k.toNat ≤ len_m'.toNat ∧
              ∃ scrL, scrL.length = vs.scratch_buf.length ∧
                WalkScrPrefixPres vs.scratch_buf scrL ∧ FlipMem h hp vs R wv1 scrL mL)
            (fun (_, _, k, ()) _ => len_m'.toNat - k.toNat) ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨hcu0, Nat.zero_le _, vs.scratch_buf, rfl, walkScrPrefixPres_refl _, hm1⟩
          · intro _ ⟨cuL, swL, kL, ⟨⟩⟩ mL ⟨hcuL, hkL, scrL, hscrL, hpresL, hmL⟩ _ih1
            simp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : kL.toNat < len_m'.toNat := by assumption
                  have hmo_eq : (occ_b + off_m).toNat = occ_b.toNat + off_m.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  obtain ⟨_, hocc_a, hocc_d⟩ :=
                    flip_idx_add_64_ge_2200 (occ_b + off_m) kL (cap := scrL.length)
                      (by omega) (by omega) (by rw [hscrL, hscr_len]; exact hsc)
                  have hmL_u := hmL
                  unfold FlipMem at hmL_u
                  have h4_lt : 4 * (occ_b + off_m + kL).toNat < 2 ^ 64 := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      try dsimp only [Prod.fst]
                      refine wp_join_group (ts := [i64, i64])
                        (fun q mN =>
                          q.fst.toNat ≤ ncl.toNat ∧
                          ∃ scrN, scrN.length = vs.scratch_buf.length ∧
                            WalkScrPrefixPres vs.scratch_buf scrN ∧
                            FlipMem h hp vs R wv1 scrN mN) ?_ ?_
                      · intro _ ⟨cuN, swN, ⟨⟩⟩ mN ⟨hcuN, scrN, hscrN, hpresN, hmN⟩
                        dsimp only [Blocks.get, Prod.fst] at *
                        have hk1 : (kL + 1).toNat = kL.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hk1]; omega
                          · ftactic => exact ⟨hcuN, by rw [hk1]; omega, scrN, hscrN, hpresN, hmN⟩
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hbok : (occ_b + off_m + kL).toNat =
                                  occ_b.toNat + off_m.toNat + kL.toNat := by
                                rw [BitVec.toNat_add, hmo_eq, Nat.mod_eq_of_lt (by omega)]
                              let c1 := scrL[(occ_b + off_m + kL).toNat]'hocc_a
                              have hc1_lt : c1.toNat < ncl.toNat := by
                                dsimp only [c1]; simp only [hbok]; assumption
                              obtain ⟨hs_ge, hs_a, hs_d⟩ :=
                                flip_idx_add_32_ge_2200 sat_b c1 (cap := scrL.length)
                                  (by omega) (by omega) (by rw [hscrL, hscr_len]; exact hsc)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i hm_dup pk_s pk_s_eq _ hm_s; clear hm_dup
                                  have hpres_s : WalkScrPrefixPres vs.scratch_buf pk_s := by
                                    rw [pk_s_eq]
                                    exact walkScrPrefixPres_trans hpresL
                                      (walkScrPrefixPres_set_ge (by omega))
                                  have hlen_s : pk_s.length = vs.scratch_buf.length := by
                                    rw [pk_s_eq, List.length_set, hscrL]
                                  refine wp_join_group (ts := [i64, i64])
                                    (fun q mS =>
                                      q.fst.toNat ≤ ncl.toNat ∧
                                      ∃ scrS, scrS.length = vs.scratch_buf.length ∧
                                        WalkScrPrefixPres vs.scratch_buf scrS ∧
                                        FlipMem h hp vs R wv1 scrS mS) ?_ ?_
                                  · intro _ ⟨cuS, swS, ⟨⟩⟩ mS ⟨hcuS, scrS, hscrS, hpresS, hmS⟩
                                    dsimp only [Blocks.get, Prod.fst] at *
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact ⟨hcuS, scrS, hscrS, hpresS, hmS⟩
                                  · intro _ _
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hcu_pos : 0 < cuL.toNat := by
                                            change BitVec.toNat 0#64 < cuL.toNat; assumption
                                          have hcu_le' : cuL.toNat ≤ ncl.toNat := by assumption
                                          obtain ⟨hup_ge, hup_a, hup_d⟩ :=
                                            flip_idx_add_32_ge_2200 upos_b c1
                                              (cap := pk_s.length) (by omega) (by omega)
                                              (by rw [hlen_s, hscr_len]; exact hsc)
                                          have hup_a' : (upos_b + BitVec.setWidth 64
                                              scrL[occ_b.toNat + off_m.toNat + kL.toNat]).toNat <
                                              pk_s.length := by
                                            dsimp only [c1] at hup_a; simpa only [hbok] using hup_a
                                          have hup_d' : ((upos_b + BitVec.setWidth 64
                                              scrL[occ_b.toNat + off_m.toNat + kL.toNat]) *
                                              4#64).toNat / 4 < pk_s.length := by
                                            dsimp only [c1] at hup_d; simpa only [hbok] using hup_d
                                          dsimp only [Prod.fst]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_group (ts := [i64, i64])
                                                (fun q mP =>
                                                  q.fst.toNat ≤ ncl.toNat ∧
                                                  ∃ scrP, scrP.length = vs.scratch_buf.length ∧
                                                    WalkScrPrefixPres vs.scratch_buf scrP ∧
                                                    FlipMem h hp vs R wv1 scrP mP) ?_ ?_
                                              · intro _ ⟨cuP, swP, ⟨⟩⟩ mP
                                                  ⟨hcuP, scrP, hscrP, hpresP, hmP⟩
                                                dsimp only [Blocks.get, Prod.fst] at *
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact ⟨hcuP, scrP, hscrP, hpresP, hmP⟩
                                              · intro _ _
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hs1u : (unsat_b + cuL - 1#64).toNat =
                                                          unsat_b.toNat + cuL.toNat - 1 := by
                                                        have ha1 : (unsat_b + cuL).toNat =
                                                            unsat_b.toNat + cuL.toNat := by
                                                          rw [BitVec.toNat_add,
                                                            Nat.mod_eq_of_lt (by omega)]
                                                        rw [BitVec.toNat_sub, ha1,
                                                          show (1#64 : BitVec 64).toNat = 1
                                                            from rfl]
                                                        omega
                                                      have hun_sub :
                                                          2200 ≤ (unsat_b + cuL - 1#64).toNat ∧
                                                          (unsat_b + cuL - 1#64).toNat <
                                                            pk_s.length ∧
                                                          ((unsat_b + cuL - 1#64) *
                                                            4#64).toNat / 4 < pk_s.length := by
                                                        have hm1u : ((unsat_b + cuL - 1#64) *
                                                            4#64).toNat =
                                                            4 * (unsat_b.toNat +
                                                              cuL.toNat - 1) := by
                                                          rw [BitVec.toNat_mul, hs1u,
                                                            show (4#64 : BitVec 64).toNat = 4
                                                              from rfl,
                                                            Nat.mod_eq_of_lt (by omega),
                                                            Nat.mul_comm]
                                                        omega
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine wp_join_group (ts := [i64])
                                                            (fun _ mW =>
                                                              FlipMem h hp vs R wv1 pk_s mW)
                                                            ?_ ?_
                                                          · intro _ ⟨sw', ⟨⟩⟩ mW hmW
                                                            simp only [Blocks.get]
                                                            unfold FlipMem at hmW
                                                            have hup_eq :
                                                                (upos_b + c1.setWidth 64).toNat =
                                                                upos_b.toNat + scrL[occ_b.toNat +
                                                                  off_m.toNat + kL.toNat].toNat :=
                                                              by
                                                                dsimp only [c1]
                                                                simp only [hbok]
                                                                rw [BitVec.toNat_add,
                                                                  BitVec.toNat_setWidth,
                                                                  Nat.mod_eq_of_lt (by omega),
                                                                  Nat.mod_eq_of_lt (by omega)]
                                                            let pos := pk_s[(upos_b +
                                                              c1.setWidth 64).toNat]'hup_a
                                                            obtain ⟨hun_g, hun_a, hun_d⟩ :=
                                                              flip_idx_add_32_ge_2200 unsat_b
                                                                pos (cap := pk_s.length)
                                                                (by omega)
                                                                (by dsimp only [pos]
                                                                    simp only [hup_eq]; omega)
                                                                (by rw [hlen_s, hscr_len]
                                                                    exact hsc)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                rename_i pk_l pk_l_eq _ hm_l
                                                                have hpres_l :
                                                                    WalkScrPrefixPres
                                                                      vs.scratch_buf pk_l := by
                                                                  rw [pk_l_eq]
                                                                  exact walkScrPrefixPres_trans
                                                                    hpres_s
                                                                    (walkScrPrefixPres_set_ge
                                                                      (by omega))
                                                                have hlen_l : pk_l.length =
                                                                    vs.scratch_buf.length := by
                                                                  rw [pk_l_eq, List.length_set,
                                                                    hlen_s]
                                                                refine wp_join_group (ts := [])
                                                                  (fun _ mY =>
                                                                    ∃ scrY, scrY.length =
                                                                      vs.scratch_buf.length ∧
                                                                      WalkScrPrefixPres
                                                                        vs.scratch_buf scrY ∧
                                                                      FlipMem h hp vs R wv1
                                                                        scrY mY) ?_ ?_
                                                                · intro _ ⟨⟩ mY
                                                                    ⟨scrY, hscrY, hpresY, hmY⟩
                                                                  simp only [Blocks.get]
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      rename_i pk_f pk_f_eq _
                                                                        hm_f
                                                                      have hcu_sub :
                                                                          (cuL - 1).toNat ≤
                                                                          ncl.toNat := by
                                                                        rw [BitVec.toNat_sub,
                                                                          show (1 : BitVec 64).toNat
                                                                            = 1 from rfl]
                                                                        omega
                                                                      refine ⟨hcu_sub, pk_f,
                                                                        by rw [pk_f_eq,
                                                                             List.length_set,
                                                                             hscrY],
                                                                        ?_, ?_⟩
                                                                      · rw [pk_f_eq]
                                                                        exact tr hpresY
                                                                          (sg (by omega))
                                                                      · framecalc using hm_f
                                                                · intro _ _
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        let lc :=
                                                                          pk_s[(unsat_b + cuL -
                                                                            1#64).toNat]'hun_sub.2.1
                                                                        obtain ⟨h2_g, h2_a, h2_d⟩ :=
                                                                          flip_idx_add_32_ge_2200
                                                                            upos_b lc
                                                                            (cap := pk_l.length)
                                                                            (by omega)
                                                                            (by dsimp only [lc]
                                                                                simp only [hs1u]
                                                                                omega)
                                                                            (by rw [hlen_l,
                                                                                  hscr_len]
                                                                                exact hsc)
                                                                        sym =>
                                                                          fsteps_nogrp
                                                                          ftactic =>
                                                                            rename_i pk_p
                                                                              pk_p_eq _ hm_p
                                                                            refine ⟨pk_p,
                                                                              by rw [pk_p_eq,
                                                                                   List.length_set,
                                                                                   hlen_l],
                                                                              ?_, ?_⟩
                                                                            · rw [pk_p_eq]
                                                                              exact tr hpres_l
                                                                                (sg (by omega))
                                                                            · framecalc using hm_p
                                                                    · ftactic =>
                                                                        exact ⟨pk_l, hlen_l,
                                                                          hpres_l,
                                                                          by framecalc using hm_l⟩
                                                          · intro _ _
                                                            sym =>
                                                              fsteps_nogrp <;> ftactic =>
                                                                framecalc using hm_s
                                                  · ftactic =>
                                                      exact ⟨hcuL, pk_s, hlen_s, hpres_s,
                                                        by framecalc using hm_s⟩
                                      · ftactic =>
                                          exact ⟨hcuL, pk_s, hlen_s, hpres_s,
                                            by framecalc using hm_s⟩
                                      · ftactic =>
                                          exact ⟨hcuL, pk_s, hlen_s, hpres_s,
                                            by framecalc using hm_s⟩
                          · ftactic => exact ⟨hcuL, scrL, hscrL, hpresL, hmL⟩
              · ftactic => exact hcuL
              · ftactic => exact ⟨scrL, hscrL, hpresL, hmL⟩
        · intro _ _
          have hs2 : (h.scratch_cap - occ_b - off_m).toNat =
              h.scratch_cap.toNat - occ_b.toNat - off_m.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hs1]; exact hle_m)), hs1]
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, Nat.le_of_eq hs2⟩
            · ftactic => exact ⟨rfl, by omega⟩
    · ftactic => exact hcu0
    · ftactic => exact ⟨vs.scratch_buf, rfl, walkScrPrefixPres_refl _, hm1⟩

public theorem kissat_walk_flip_literal_wp (Γ : Env) :
    ∀ a m Q X, walkFlipLiteralSpec a m Q X → Func.wp Γ kissat_walk_flip_literal_body a m Q X := by
  rintro ⟨hp, flip_lit, ncl, ulen, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hm, hQ⟩
  have hmx := hbd.dense.max_vars_lt; unfold dimacsBound at hmx
  have hsc := hbd.scratch_cap_lt; unfold dimacsBound at hsc
  have hcv_le := hbd.dense.cur_vars_le
  have hwvals_len : vs.walk_vals.length = 2 * h.max_vars.toNat := hlen .walk_vals (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  simp only [walkFlipArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  have hret_early : ∀ r : BitVec 64, r.toNat ≤ ncl.toNat → Q (r, ()) m := fun r hr => by
    have hlow : (r &&& 0xFFFFFFFF#64).toNat ≤ ncl.toNat := by
      have : (r &&& 0xFFFFFFFF#64).toNat ≤ r.toNat := by
        rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_le _ _
      omega
    exact hQ vs.walk_vals vs.scratch_buf r m rfl rfl (walkScrPrefixPres_refl _) hlow
      (by simpa only [walkFlipArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
        using hm)
  have hm_box : Unit → (Eq (h.At hp) ⋆ array (t := i8) h.walk_vals vs.walk_vals ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m := fun () => by
    exact by framecalc using hm
  dsimp only [Func.wp, kissat_walk_flip_literal_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
      · intro _ _ m' hm'
        rw [hm']; simp only [Blocks.get]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64]) (fun p m' => m' = m ∧ p.fst.toNat ≤ ncl.toNat)
              ?_ ?_
            · intro _ ⟨r, ⟨⟩⟩ m'' ⟨hm'', hr⟩
              rw [hm'']; simp only [Blocks.get]; dsimp only [Prod.fst] at hr
              sym =>
                fsteps_nogrp
                ftactic => exact hret_early r hr
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Nat.le_refl _⟩
                · ftactic => exact ⟨rfl, by omega⟩
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => rfl
          · ftactic => rfl
          · ftactic => rfl
          · ftactic => rfl
          · ftactic => rfl
          · ftactic =>
              have hcv_pos : 0 < h.cur_vars.toNat := by
                have : h.cur_vars ≠ 0 := by assumption
                exact Nat.pos_of_ne_zero fun h0 =>
                  this (BitVec.eq_of_toNat_eq (by simpa using h0))
              have hncl_pos : 0 < ncl.toNat := by
                have : ncl ≠ 0 := by assumption
                exact Nat.pos_of_ne_zero fun h0 =>
                  this (BitVec.eq_of_toNat_eq (by simpa using h0))
              have hflip64 : (flip_lit.setWidth 64).toNat < 2 * h.cur_vars.toNat := by assumption
              have hflip_lt : flip_lit.toNat < 2 * h.cur_vars.toNat := by
                rwa [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (by have := flip_lit.isLt; omega)] at hflip64
              have hnot_lt : (flip_lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat :=
                bv32_xor1_lt hflip_lt
              have hncl_le : ncl.toNat ≤ h.scratch_cap.toNat := by omega
              have h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat := by assumption
              have hwv_f : flip_lit.toNat < vs.walk_vals.length := by omega
              have hwv_n : (flip_lit ^^^ 1#32).toNat < vs.walk_vals.length := by omega
              have hwv_f64 : (flip_lit.setWidth 64).toNat < vs.walk_vals.length := by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (by have := flip_lit.isLt; omega)]; exact hwv_f
              have hwv_n64 : ((flip_lit ^^^ 1#32).setWidth 64).toNat < vs.walk_vals.length := by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (by have := (flip_lit ^^^ 1#32).isLt; omega)]; exact hwv_n
              have hm0 := hm_box ()
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m2' pk2 _ hpk2 hm_w
                  have hwv_fin : pk2.length = vs.walk_vals.length := by omega
                  have hm_w' : FlipMem h hp vs R pk2 vs.scratch_buf m2' := by
                    unfold FlipMem; exact by framecalc using hm_w
                  let sat_b : BitVec 64 := 2200#64 + (ncl <<< (1 : Nat))
                  let upos_b : BitVec 64 := sat_b + ncl
                  let unsat_b : BitVec 64 := upos_b + ncl
                  let occ_b : BitVec 64 := unsat_b + ncl
                  have h2ncl_sh : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
                    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  have hsat_eq : sat_b.toNat = 2200 + 2 * ncl.toNat := by
                    dsimp only [sat_b]
                    rw [BitVec.toNat_add, h2ncl_sh,
                      show (2200#64 : BitVec 64).toNat = 2200 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hupos_eq : upos_b.toNat = 2200 + 3 * ncl.toNat := by
                    dsimp only [upos_b]; rw [BitVec.toNat_add, hsat_eq, Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hunsat_eq : unsat_b.toNat = 2200 + 4 * ncl.toNat := by
                    dsimp only [unsat_b]
                    rw [BitVec.toNat_add, hupos_eq, Nat.mod_eq_of_lt (by omega)]; omega
                  have hocc_eq : occ_b.toNat = 2200 + 5 * ncl.toNat := by
                    dsimp only [occ_b]
                    rw [BitVec.toNat_add, hunsat_eq, Nat.mod_eq_of_lt (by omega)]; omega
                  refine wp_join_group (ts := [i64])
                    (fun p m1 => p.fst.toNat ≤ ncl.toNat ∧
                      ∃ wv1, wv1.length = vs.walk_vals.length ∧
                        FlipMem h hp vs R wv1 vs.scratch_buf m1) ?_ ?_
                  · intro _ ⟨cur_u0, ⟨⟩⟩ m1 ⟨hcu0, wv1, hwv1, hm1⟩
                    dsimp only [Blocks.get, Prod.fst] at *
                    have htmk_f : flip_lit.toNat < vs.tarjan_mark.length := by omega
                    have htrc_f : flip_lit.toNat < vs.tarjan_reach.length := by omega
                    have htmk_f4 : ((flip_lit.setWidth 64) * 4#64).toNat / 4 <
                        vs.tarjan_mark.length := by
                      have h64 : (flip_lit.setWidth 64).toNat = flip_lit.toNat := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (by have := flip_lit.isLt; omega)]
                      rw [BitVec.toNat_mul, h64, show (4#64 : BitVec 64).toNat = 4 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                    have htrc_f4 : ((flip_lit.setWidth 64) * 4#64).toNat / 4 <
                        vs.tarjan_reach.length := by omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i64, i64, i64])
                          (fun st m2 => st.fst.toNat ≤ ncl.toNat ∧
                            ∃ scr1, scr1.length = vs.scratch_buf.length ∧
                              WalkScrPrefixPres vs.scratch_buf scr1 ∧
                              FlipMem h hp vs R wv1 scr1 m2) ?_ ?_
                        · intro _ ⟨cur_u1, _swap_steps, _lm, ⟨⟩⟩ m2 ⟨hcu1, scr1, hscr1, hpres1, hm2⟩
                          dsimp only [Blocks.get, Prod.fst] at *
                          have htmk_n : (flip_lit ^^^ 1#32).toNat < vs.tarjan_mark.length := by
                            omega
                          have htrc_n : (flip_lit ^^^ 1#32).toNat < vs.tarjan_reach.length := by
                            omega
                          have htmk_n4 : (((flip_lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 <
                              vs.tarjan_mark.length := by
                            have h64 : ((flip_lit ^^^ 1#32).setWidth 64).toNat =
                                (flip_lit ^^^ 1#32).toNat := by
                              rw [BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (by have := (flip_lit ^^^ 1#32).isLt; omega)]
                            rw [BitVec.toNat_mul, h64, show (4#64 : BitVec 64).toNat = 4 from rfl,
                              Nat.mod_eq_of_lt (by omega)]; omega
                          have htrc_n4 : (((flip_lit ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 <
                              vs.tarjan_reach.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i64, i64])
                                (fun st2 m3 => st2.fst.toNat ≤ ncl.toNat ∧
                                  ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                    WalkScrPrefixPres vs.scratch_buf scr2 ∧
                                    FlipMem h hp vs R wv1 scr2 m3) ?_ ?_
                              · intro _ ⟨cur_u2, _lb, ⟨⟩⟩ m3 ⟨hcu2, scr2, hscr2, hpres2, hm3⟩
                                dsimp only [Blocks.get, Prod.fst] at *
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact flip_exit_wp hcu2 hwv1 hscr2 hpres2 hm3 hQ
                              · intro Js2 hJs2
                                dsimp only [Prod.fst]
                                exact flip_phase2_wp (sat_b := sat_b) (upos_b := upos_b)
                                  (unsat_b := unsat_b) (occ_b := occ_b) Js2 hbd.scratch_cap_lt
                                  hscr_len hscr1 hpres1
                                  ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                                  ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                                  (by rw [BitVec.toNat_setWidth,
                                        Nat.mod_eq_of_lt (Nat.lt_trans
                                          vs.tarjan_mark[(flip_lit ^^^ 1#32).toNat].isLt
                                          (by decide))]
                                      exact vs.tarjan_mark[(flip_lit ^^^ 1#32).toNat].isLt)
                                  (by rw [BitVec.toNat_setWidth,
                                        Nat.mod_eq_of_lt (Nat.lt_trans
                                          vs.tarjan_reach[(flip_lit ^^^ 1#32).toNat].isLt
                                          (by decide))]
                                      exact vs.tarjan_reach[(flip_lit ^^^ 1#32).toNat].isLt)
                                  hcu1 hm2 (fun cu k m hcu hscr => by
                                    simpa only [Blocks.get] using hJs2 (cu, k, ()) m ⟨hcu, hscr⟩)
                        · intro Js1 hJs1
                          dsimp only [Prod.fst]
                          exact flip_phase1_wp (sat_b := sat_b) (upos_b := upos_b)
                            (unsat_b := unsat_b) (occ_b := occ_b) Js1 hbd.scratch_cap_lt hscr_len
                            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
                            (by rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans
                                    vs.tarjan_mark[flip_lit.toNat].isLt (by decide))]
                                exact vs.tarjan_mark[flip_lit.toNat].isLt)
                            (by rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (Nat.lt_trans
                                    vs.tarjan_reach[flip_lit.toNat].isLt (by decide))]
                                exact vs.tarjan_reach[flip_lit.toNat].isLt)
                            hcu0 hm1 (fun cu sw k m hcu hscr => by
                              simpa only [Blocks.get] using hJs1 (cu, sw, k, ()) m ⟨hcu, hscr⟩)
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨Nat.le_refl _, pk2, hwv_fin, hm_w'⟩
                      · ftactic => exact ⟨by omega, pk2, hwv_fin, hm_w'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
