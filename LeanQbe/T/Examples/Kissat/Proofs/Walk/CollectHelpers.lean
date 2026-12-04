/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_collect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Clause Collection Helpers (`Proofs.Walk.CollectHelpers`)

Shared memory predicates, BitVec/Nat arithmetic lemmas, and Loop 2 proof for
`kissat_walk_collect_clauses`. `framecalc.check = true`, `0` `public section`,
`0` `Proof.*` imports.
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
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-- Unfolded separation predicate for `walkCollectArrs` with mutable `scratch_buf`. -/
public abbrev CollectMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

/-- Capacity invariant maintained across `kissat_walk_collect_clauses` loops. -/
public abbrev CollectFit (h : FullHdr) (ncl tot : BitVec 64) (full : Bool) : Prop :=
  full = false →
    ncl.toNat ≤ h.scratch_cap.toNat ∧
    tot.toNat ≤ h.scratch_cap.toNat ∧
    2200 + 5 * ncl.toNat + tot.toNat ≤ h.scratch_cap.toNat

public theorem collect_bv64_shl1_nat (x : BitVec 64) :
    (x <<< (1 : Nat)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one]
  rw [Nat.mul_comm]

public theorem collect_bv64_shl1_bv (x : BitVec 64) :
    (x <<< (1 : BitVec 64)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (x <<< (1 : BitVec 64).toNat).toNat = _
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.pow_one, Nat.mul_comm]

public theorem collect_bin_bounds {ncl tot scap : Nat}
    (hsc : scap < 2 ^ 28) (hn : ncl ≤ scap) (ht : tot ≤ scap)
    (hc1 : ¬ scap < (ncl + 1) % 2 ^ 64)
    (hc2 : ¬ scap < (tot + 2) % 2 ^ 64)
    (hc3 : ¬ scap < (2200 + 5 * ((ncl + 1) % 2 ^ 64) + tot + 2) % 2 ^ 64) :
    ncl + 1 ≤ scap ∧ tot + 2 ≤ scap ∧ 2200 + 2 * ncl + 1 < scap ∧
      2200 + 5 * (ncl + 1) + (tot + 2) ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc1 hc2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc3
  omega

public theorem collect_arena_bounds {ncl tot csz scap : Nat}
    (hsc : scap < 2 ^ 28) (hn : ncl ≤ scap) (ht : tot ≤ scap) (hcsz : csz ≤ scap)
    (hc1 : ¬ scap < (ncl + 1) % 2 ^ 64)
    (hc2 : ¬ scap < (tot + csz) % 2 ^ 64)
    (hc3 : ¬ scap < (2200 + 5 * ((ncl + 1) % 2 ^ 64) + tot + csz) % 2 ^ 64) :
    ncl + 1 ≤ scap ∧ tot + csz ≤ scap ∧ 2200 + 2 * ncl + 1 < scap ∧
      2200 + 5 * (ncl + 1) + (tot + csz) ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc1 hc2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc3
  omega

public theorem collect_k1_lt {k endv : Nat}
    (hk : k < endv) (hend : endv < 2 ^ 33)
    (hc : (k + 1) % 2 ^ 64 < endv) :
    k + 1 < endv := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc

public theorem collect_bv64_2200_shl1 {x : BitVec 64} (hx : 2200 + 2 * x.toNat < 2 ^ 64) :
    (2200#64 + (x <<< (1 : Nat))).toNat = 2200 + 2 * x.toNat := by
  have h1 : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem collect_bv64_2200_shl1_1 {x : BitVec 64} (hx : 2200 + 2 * x.toNat + 1 < 2 ^ 64) :
    (2200#64 + (x <<< (1 : Nat)) + 1#64).toNat = 2200 + 2 * x.toNat + 1 := by
  have h1 : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem collect_arenaSkipShrk_le (ar : List (BitVec 32)) (alen p k : Nat)
    (hp : p ≤ alen) :
    Spec.Arena.arenaSkipShrk ar alen p k ≤ alen := by
  induction k generalizing p with
  | zero => simp [Spec.Arena.arenaSkipShrk]; omega
  | succ k ih =>
    unfold Spec.Arena.arenaSkipShrk
    split
    · split
      · exact ih _ (by omega)
      · omega
    · exact Nat.le_refl _

public theorem collect_arenaNextOff_le (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref ≤ alen := by
  unfold Spec.Arena.arenaNextOff
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact collect_arenaSkipShrk_le _ _ _ _ (by omega)
      · omega

/-- C0 AST of Loop 2's inner clause-literal scan (`while (j < csz)`). -/
public abbrev collectArenaJExpr (cref two_v vals arena : Val i64) (csz : Val i32)
    (Js_out : Cont [.bool, .bool, i32]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_2 =>
      Blocks.cons
        (fun (p : Tup Val [.bool, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p.snd.fst, Arg.var csz, ()) }
            fun p_27 =>
          Expr.jnz (Arg.var p_27.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var cref, Arg.imm 3, ()) }
              fun p_28 =>
             Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p.snd.fst, ()) }
              fun p_29 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_28.fst, Arg.var p_29.fst, ()) }
              fun p_30 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_30.fst, Arg.imm 4, ()) }
              fun p_31 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.var p_31.fst, ()) }
              fun p_32 =>
             Expr.load i32 (Arg.var p_32.fst) fun ld =>
             Expr.group
              (fun _Js =>
                Blocks.cons
                  (fun (p_33 : Tup Val [.bool, .bool]) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p.snd.fst, Arg.imm 1, ()) }
                      fun p_n =>
                    Expr.jump Js_2.fst (Arg.var p_33.snd.fst, Arg.var p_n.fst, ()))
                  Blocks.nil)
              fun Js_3 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p_33 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p_33.fst, Arg.var two_v, ()) }
                fun p_34 =>
              Expr.jnz (Arg.var p_34.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                  fun p_35 =>
                 Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var vals, Arg.var p_35.fst, ()) }
                  fun p_36 =>
                 Expr.load i8 (Arg.var p_36.fst) fun ld =>
                 Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_37 =>
                 Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                  fun p_38 =>
                 Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_37.fst, ()) }
                  fun p_39 =>
                 Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                    args := (Arg.var p_38.fst, Arg.var p_39.fst, ()) }
                  fun p_40 =>
                 Expr.jnz (Arg.var p_40.fst)
                  (Expr.jump Js_out (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, ()))
                  (Expr.group
                    (fun _Js =>
                      Blocks.cons
                        (fun (p_b : Tup Val [.bool]) =>
                          Expr.jump Js_3.fst (Arg.imm false, Arg.var p_b.fst, ()))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                      fun p_41 =>
                    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                      fun p_42 =>
                    Expr.let_
                      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_41.fst, ()) }
                      fun p_43 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                        args := (Arg.var p_42.fst, Arg.var p_43.fst, ()) }
                      fun p_44 =>
                    Expr.jnz (Arg.var p_44.fst)
                      (Expr.jump Js.fst (Arg.imm true, ()))
                      (Expr.jump Js.fst (Arg.var p.fst, ()))))
                (Expr.jump Js_3.fst (Arg.imm false, Arg.var p.fst, ())))
            (Expr.jump Js_out (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm false, Arg.imm 0, ())

private theorem collect_arena_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {scr : List (BitVec 32)} {mA : Mem 64}
    {cref two_v : BitVec 64} {csz : BitVec 32}
    {Js_out : Cont [.bool, .bool, i32]}
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hc_end : (cref.toNat + 3 + csz.toNat) % 2 ^ 64 ≤ h.arena_len.toNat)
    (hcr_le : cref.toNat ≤ h.arena_len.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 62)
    (hmA : CollectMem h hp vs R scr mA)
    (hJs : ∀ rsat hu j, Js_out (rsat, hu, j, ()) mA) :
    wp Γ Q X (collectArenaJExpr cref two_v h.values h.arena csz Js_out) mA := by
  refine wp_loop_inv
    (Inv := fun (_hu, j, ()) mJ => j.toNat ≤ csz.toNat ∧ mJ = mA)
    (μ := fun (_, j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨Nat.zero_le _, rfl⟩)
    (fun _ ⟨hu, j, ⟨⟩⟩ mJ ⟨hj_le, hmJ⟩ ihJ => by
      rw [hmJ, Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          have hj_lt : j.toNat < csz.toNat := by assumption
          have har_j : (cref + 3#64 + j.setWidth 64).toNat < vs.arena.length := by
            have hjw := j.isLt
            have hc_e : cref.toNat + 3 + csz.toNat < 2 ^ 64 := by omega
            bv_omega
          refine wp_join_group
            (fun (_rs, _hu2, ()) m2 => m2 = mA)
            (fun _ ⟨_rs, hu2, ⟨⟩⟩ m2 hm2 => by
              rw [hm2, Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjw := j.isLt
                    bv_omega
                · ftactic =>
                    have hjw := j.isLt
                    exact ⟨by bv_omega, rfl⟩)
            (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group
                      (fun (_hu3, ()) m3 => m3 = mA)
                      (fun _ ⟨hu3, ⟨⟩⟩ m3 hm3 => by
                        rw [hm3, Blocks.get_here]
                        sym => fsteps_nogrp; ftactic => exact rfl)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact rfl
                          · ftactic => exact rfl)
                · ftactic => exact rfl))

/-- C0 AST of Loop 2 (`while (cref + 3 <= alen && !full)`) + return in `collect_clauses`. -/
public abbrev collectArenaLoopExpr (hp two_v scap alen vals arena scr ncl0 tot0 : Val i64)
    (full0 : Val .bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun _Js =>
      Blocks.cons
        (fun (p : Tup Val [i64, i64, .bool, i64]) =>
          Expr.jnz (Arg.var p.snd.snd.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.and i64,
                args := (Arg.var p.fst, Arg.imm 4294967295, ()) }
              fun p_18 =>
             Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) }
              fun p_19 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.shl i64,
                args := (Arg.var p_18.fst, Arg.var p_19.fst, ()) }
              fun p_20 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.and i64,
                args := (Arg.var p.snd.fst, Arg.imm 4294967295, ()) }
              fun p_21 =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.or i64,
                args := (Arg.var p_20.fst, Arg.var p_21.fst, ()) }
              fun p_22 =>
             Expr.ret (Arg.var p_22.fst, ())))
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun Js_1 =>
        Blocks.cons
          (fun (p_18 : Tup Val [i64, i64, .bool, i64]) =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_18.snd.snd.snd.fst, Arg.imm 3, ()) }
              fun p_19 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
                args := (Arg.var p_19.fst, Arg.var alen, ()) }
              fun p_20 =>
            Expr.jnz (Arg.var p_20.fst)
              (Expr.jnz (Arg.var p_18.snd.snd.fst)
                (Expr.jump Js.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                  Arg.var p_18.snd.snd.fst, Arg.var p_18.snd.snd.snd.fst, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_18.snd.snd.snd.fst, Arg.imm 4, ()) }
                  fun p_21 =>
                 Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arena, Arg.var p_21.fst, ()) }
                  fun p_22 =>
                 Expr.load i32 (Arg.var p_22.fst) fun ld =>
                 Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_18.snd.snd.snd.fst, Arg.imm 2, ()) }
                  fun p_23 =>
                 Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_23.fst, Arg.imm 4, ()) }
                  fun p_24 =>
                 Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arena, Arg.var p_24.fst, ()) }
                  fun p_25 =>
                 Expr.load i32 (Arg.var p_25.fst) fun ld_9 =>
                 Expr.group
                  (fun _Js_2 =>
                    Blocks.cons
                      (fun (p_26 : Tup Val [i64, i64, .bool]) =>
                        Expr.let_
                          { sig := [i64], code := OpCode.trunc 64 32,
                            args := (Arg.var p_18.snd.snd.snd.fst, ()) }
                          fun p_27 =>
                        Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                          (Arg.var hp, Arg.var p_27.fst, ()) fun p_r =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_r.fst, ()) }
                          fun p_nc =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
                            args := (Arg.var p_nc.fst, Arg.var p_18.snd.snd.snd.fst, ()) }
                          fun p_28 =>
                        Expr.jnz (Arg.var p_28.fst)
                          (Expr.jump Js.fst (Arg.var p_26.fst, Arg.var p_26.snd.fst,
                            Arg.var p_26.snd.snd.fst, Arg.var p_18.snd.snd.snd.fst, ()))
                          (Expr.jump Js_1.fst (Arg.var p_26.fst, Arg.var p_26.snd.fst,
                            Arg.var p_26.snd.snd.fst, Arg.var p_nc.fst, ())))
                      Blocks.nil)
                  fun Js_2 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.imm 524288, Arg.imm 4194304, ()) }
                    fun p_m =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld, Arg.var p_m.fst, ()) }
                    fun p_a =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                      args := (Arg.var p_a.fst, Arg.imm 0, ()) }
                    fun p_ng =>
                  Expr.jnz (Arg.var p_ng.fst)
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .uge i32 Ty.bool rfl,
                        args := (Arg.var ld_9, Arg.imm 3, ()) }
                      fun p_ge3 =>
                     Expr.jnz (Arg.var p_ge3.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
                        fun p_c64 =>
                       Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
                          args := (Arg.var p_c64.fst, Arg.var alen, ()) }
                        fun p_cle =>
                       Expr.jnz (Arg.var p_cle.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_18.snd.snd.snd.fst, Arg.imm 3, ()) }
                          fun p_cr3 =>
                         Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
                          fun p_26 =>
                         Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_cr3.fst, Arg.var p_26.fst, ()) }
                          fun p_end =>
                         Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
                            args := (Arg.var p_end.fst, Arg.var alen, ()) }
                          fun p_fit =>
                         Expr.jnz (Arg.var p_fit.fst)
                          (Expr.group
                            (fun _Js_rs =>
                              Blocks.cons
                                (fun (p_r : Tup Val [.bool, .bool, i32]) =>
                                  Expr.group
                                    (fun _Js_3 =>
                                      Blocks.cons
                                        (fun (p_f : Tup Val [i64, i64, .bool]) =>
                                          Expr.jump Js_2.fst (Arg.var p_f.fst, Arg.var p_f.snd.fst,
                                            Arg.var p_f.snd.snd.fst, ()))
                                        Blocks.nil)
                                    fun Js_4 =>
                                    Expr.jnz (Arg.var p_r.fst)
                                      (Expr.jump Js_4.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                                        Arg.var p_18.snd.snd.fst, ()))
                                      (Expr.jnz (Arg.var p_r.snd.fst)
                                        (Expr.group
                                          (fun _Js_5 =>
                                            Blocks.cons
                                              (fun (p_f : Tup Val [i64, i64, .bool]) =>
                                                Expr.jump Js_4.fst (Arg.var p_f.fst,
                                                  Arg.var p_f.snd.fst, Arg.var p_f.snd.snd.fst, ()))
                                              Blocks.nil)
                                          fun Js_6 =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var ld_9, ()) }
                                            fun p_z =>
                                          Expr.let_
                                            { sig := [i64, i64],
                                              code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                              args := (Arg.var p_z.fst, Arg.var scap, ()) }
                                            fun p_o1 =>
                                          Expr.jnz (Arg.var p_o1.fst)
                                            (Expr.jump Js_6.fst (Arg.var p_18.fst,
                                              Arg.var p_18.snd.fst, Arg.imm true, ()))
                                            (Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var p_18.fst, Arg.imm 1, ()) }
                                              fun p_n1 =>
                                             Expr.let_
                                              { sig := [i64, i64],
                                                code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                args := (Arg.var p_n1.fst, Arg.var scap, ()) }
                                              fun p_o2 =>
                                             Expr.jnz (Arg.var p_o2.fst)
                                              (Expr.jump Js_6.fst (Arg.var p_18.fst,
                                                Arg.var p_18.snd.fst, Arg.imm true, ()))
                                              (Expr.let_
                                                { sig := [i32], code := OpCode.zext 32 64,
                                                  args := (Arg.var ld_9, ()) }
                                                fun p_z2 =>
                                               Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var p_18.snd.fst,
                                                    Arg.var p_z2.fst, ()) }
                                                fun p_t1 =>
                                               Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                  args := (Arg.var p_t1.fst, Arg.var scap, ()) }
                                                fun p_o3 =>
                                               Expr.jnz (Arg.var p_o3.fst)
                                                (Expr.jump Js_6.fst (Arg.var p_18.fst,
                                                  Arg.var p_18.snd.fst, Arg.imm true, ()))
                                                (Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var p_18.fst, Arg.imm 1, ()) }
                                                  fun p_n2 =>
                                                 Expr.let_
                                                  { sig := [i64, i64], code := OpCode.mul i64,
                                                    args := (Arg.imm 5, Arg.var p_n2.fst, ()) }
                                                  fun p_m5 =>
                                                 Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.imm 2200, Arg.var p_m5.fst, ()) }
                                                  fun p_a1 =>
                                                 Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var p_a1.fst,
                                                      Arg.var p_18.snd.fst, ()) }
                                                  fun p_a2 =>
                                                 Expr.let_
                                                  { sig := [i32], code := OpCode.zext 32 64,
                                                    args := (Arg.var ld_9, ()) }
                                                  fun p_27 =>
                                                 Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var p_a2.fst,
                                                      Arg.var p_27.fst, ()) }
                                                  fun p_a3 =>
                                                 Expr.let_
                                                  { sig := [i64, i64],
                                                    code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                    args := (Arg.var p_a3.fst, Arg.var scap, ()) }
                                                  fun p_o4 =>
                                                 Expr.jnz (Arg.var p_o4.fst)
                                                  (Expr.jump Js_6.fst (Arg.var p_18.fst,
                                                    Arg.var p_18.snd.fst, Arg.imm true, ()))
                                                  (Expr.let_
                                                    { sig := [i32], code := OpCode.sext 32 64,
                                                      args := (Arg.imm 1, ()) }
                                                    fun p_s1 =>
                                                   Expr.let_
                                                    { sig := [i64, i64], code := OpCode.shl i64,
                                                      args := (Arg.var p_18.fst,
                                                        Arg.var p_s1.fst, ()) }
                                                    fun p_s2 =>
                                                   Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.imm 2200,
                                                        Arg.var p_s2.fst, ()) }
                                                    fun p_s3 =>
                                                   Expr.let_
                                                    { sig := [i64, i64], code := OpCode.mul i64,
                                                      args := (Arg.var p_s3.fst, Arg.imm 4, ()) }
                                                    fun p_s4 =>
                                                   Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var scr, Arg.var p_s4.fst, ()) }
                                                    fun p_s5 =>
                                                   Expr.let_
                                                    { sig := [i64], code := OpCode.trunc 64 32,
                                                      args := (Arg.var p_18.snd.snd.snd.fst, ()) }
                                                    fun p_28 =>
                                                   Expr.store (Arg.var p_28.fst) (Arg.var p_s5.fst)
                                                    (Expr.let_
                                                      { sig := [i32], code := OpCode.sext 32 64,
                                                        args := (Arg.imm 1, ()) }
                                                      fun p_w1 =>
                                                     Expr.let_
                                                      { sig := [i64, i64], code := OpCode.shl i64,
                                                        args := (Arg.var p_18.fst,
                                                          Arg.var p_w1.fst, ()) }
                                                      fun p_w2 =>
                                                     Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.imm 2200,
                                                          Arg.var p_w2.fst, ()) }
                                                      fun p_w3 =>
                                                     Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.var p_w3.fst, Arg.imm 1, ()) }
                                                      fun p_w4 =>
                                                     Expr.let_
                                                      { sig := [i64, i64], code := OpCode.mul i64,
                                                        args := (Arg.var p_w4.fst, Arg.imm 4, ()) }
                                                      fun p_w5 =>
                                                     Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.var scr,
                                                          Arg.var p_w5.fst, ()) }
                                                      fun p_w6 =>
                                                     Expr.store (Arg.imm (t := i32) 0)
                                                       (Arg.var p_w6.fst)
                                                      (Expr.let_
                                                        { sig := [i64, i64], code := OpCode.add i64,
                                                          args := (Arg.var p_18.fst,
                                                            Arg.imm 1, ()) }
                                                        fun p_nn =>
                                                       Expr.let_
                                                        { sig := [i32], code := OpCode.zext 32 64,
                                                          args := (Arg.var ld_9, ()) }
                                                        fun p_29 =>
                                                       Expr.let_
                                                        { sig := [i64, i64], code := OpCode.add i64,
                                                          args := (Arg.var p_18.snd.fst,
                                                            Arg.var p_29.fst, ()) }
                                                        fun p_30 =>
                                                       Expr.jump Js_6.fst (Arg.var p_nn.fst,
                                                         Arg.var p_30.fst,
                                                         Arg.var p_18.snd.snd.fst, ()))))))))
                                        (Expr.jump Js_4.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                                          Arg.var p_18.snd.snd.fst, ()))))
                                Blocks.nil)
                            fun Js_rs =>
                            collectArenaJExpr p_18.snd.snd.snd.fst two_v vals arena ld_9 Js_rs.fst)
                          (Expr.jump Js_2.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                            Arg.var p_18.snd.snd.fst, ())))
                        (Expr.jump Js_2.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                          Arg.var p_18.snd.snd.fst, ())))
                      (Expr.jump Js_2.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                        Arg.var p_18.snd.snd.fst, ())))
                    (Expr.jump Js_2.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                      Arg.var p_18.snd.snd.fst, ()))))
              (Expr.jump Js.fst (Arg.var p_18.fst, Arg.var p_18.snd.fst,
                Arg.var p_18.snd.snd.fst, Arg.var p_18.snd.snd.snd.fst, ())))
          Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var ncl0, Arg.var tot0, Arg.var full0, Arg.imm 0, ())

/-- Soundness of Loop 2 + return for `kissat_walk_collect_clauses`. -/
public theorem collect_arena_loop_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp two_v ncl0 tot0 : BitVec 64} {full0 : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {scrE : List (BitVec 32)} {mE : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hQ : ∀ (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      scr'.length = vs.scratch_buf.length →
      (Eq (h.At hp) ⋆ ArrSet h walkCollectArrs (vs.set .scratch_buf scr') ⋆ R) m' →
      Q (r, ()) m')
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2v : two_v.toNat = 2 * h.cur_vars.toNat)
    (hscrE : scrE.length = vs.scratch_buf.length)
    (hokE : CollectFit h ncl0 tot0 full0)
    (hmE : CollectMem h hp vs R scrE mE) :
    wp Γ Q X
      (collectArenaLoopExpr hp two_v h.scratch_cap h.arena_len h.values h.arena h.scratch_buf
        ncl0 tot0 full0) mE := by
  refine wp_join_group
    (fun (nclR, totR, fullR, crefR, ()) mR =>
      ∃ scrR, scrR.length = vs.scratch_buf.length ∧ CollectMem h hp vs R scrR mR)
    (fun _ ⟨nclR, totR, fullR, crefR, ⟨⟩⟩ mR ⟨scrR, hscrR, hmR⟩ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine hQ scrR 0#64 mR hscrR ?_
            simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
            framecalc using hmR
        · ftactic =>
            refine hQ scrR _ mR hscrR ?_
            simp only [walkCollectArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
            framecalc using hmR)
    (fun _ _ => by
      refine wp_loop_inv
        (Inv := fun (nclA, totA, fullA, cref, ()) mA =>
          ∃ scrA, scrA.length = vs.scratch_buf.length ∧ cref.toNat ≤ h.arena_len.toNat ∧
            CollectFit h nclA totA fullA ∧ CollectMem h hp vs R scrA mA)
        (μ := fun (_, _, fullA, cref, ()) _ =>
          (if fullA then 0 else 1) + (h.arena_len.toNat - cref.toNat))
        (fun _ _ => by
          sym => fsteps_nogrp; ftactic => exact ⟨scrE, hscrE, Nat.zero_le _, hokE, hmE⟩)
        (fun _ ⟨nclA, totA, fullA, cref, ⟨⟩⟩ mA ⟨scrA, hscrA, hcr_le, hokA, hmA⟩ ihA => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨scrA, hscrA, hmA⟩
            · ftactic =>
                have hfullA_f : fullA = false := by assumption
                obtain ⟨hnclA, htotA, hfitA⟩ := hokA hfullA_f
                have hc0 : (cref + 3#64).toNat ≤ h.arena_len.toNat := by assumption
                have hc_le : cref.toNat + 3 ≤ h.arena_len.toNat := by
                  rwa [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)] at hc0
                have hcr2_lt :
                    (cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.arena.length := by
                  omega
                refine wp_join_group
                      (fun (ncl1, tot1, full1, ()) m1 =>
                        ∃ scr1, scr1.length = vs.scratch_buf.length ∧
                          CollectFit h ncl1 tot1 full1 ∧ CollectMem h hp vs R scr1 m1)
                      (fun _ ⟨ncl1, tot1, full1, ⟨⟩⟩ m1 ⟨scr1, hscr1, hok1, hm1⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have harok : ArenaOk h vs.arena := ⟨hal_le, har_len, by omega⟩
                            refine LeanQbe.T.wp_call_of_spec _ _ ?_
                            refine hArenaNext (hp, cref.setWidth 32, ()) m1 _ X
                              ⟨h, vs.arena,
                                (array (t := i8) h.values vs.values ⋆
                                  array (t := i32) h.watch_vec vs.watch_vec ⋆
                                  array (t := i32) h.watch_stk vs.watch_stk ⋆
                                  array (t := i32) h.scratch_buf scr1 ⋆ R),
                                harok, by framecalc using hm1, ?_⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨scr1, hscr1, hm1⟩
                              · ftactic =>
                                  let nc := BitVec.ofNat 32
                                    (arenaNextOff vs.arena h.arena_len.toNat
                                      (cref.setWidth 32).toNat)
                                  have hnc_le : nc.toNat ≤ h.arena_len.toNat := by
                                    dsimp only [nc]
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                                    · exact collect_arenaNextOff_le _ _ _
                                    · have := collect_arenaNextOff_le vs.arena h.arena_len.toNat
                                        (cref.setWidth 32).toNat
                                      omega
                                  have hnc_gt : cref.toNat < nc.toNat := by
                                    have hc_n : ¬ arenaNextOff vs.arena h.arena_len.toNat
                                        (cref.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 ≤
                                        cref.toNat := by assumption
                                    have hcr_32 : cref.toNat % 2 ^ 32 = cref.toNat :=
                                      Nat.mod_eq_of_lt (by omega)
                                    have hnc_val : nc.toNat =
                                        arenaNextOff vs.arena h.arena_len.toNat cref.toNat := by
                                      dsimp only [nc]
                                      simp only [BitVec.toNat_setWidth, hcr_32, BitVec.toNat_ofNat]
                                      exact Nat.mod_eq_of_lt
                                        (Nat.lt_of_le_of_lt (collect_arenaNextOff_le _ _ _)
                                          (by omega))
                                    rw [hcr_32, Nat.mod_eq_of_lt (by
                                        have := collect_arenaNextOff_le vs.arena h.arena_len.toNat
                                          cref.toNat
                                        omega),
                                      Nat.mod_eq_of_lt (by
                                        have := collect_arenaNextOff_le vs.arena h.arena_len.toNat
                                          cref.toNat
                                        omega)] at hc_n
                                    omega
                                  have hnc64_le : (nc.setWidth 64).toNat ≤ h.arena_len.toNat := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    exact hnc_le
                                  have hlt_meas :
                                      (if full1 = true then 0 else 1) +
                                        (h.arena_len.toNat - (nc.setWidth 64).toNat) <
                                      (if fullA = true then 0 else 1) +
                                        (h.arena_len.toNat - cref.toNat) := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
                                      hfullA_f]
                                    cases full1 <;> simp <;> omega
                                  exact hlt_meas
                              · ftactic =>
                                  let nc := BitVec.ofNat 32
                                    (arenaNextOff vs.arena h.arena_len.toNat
                                      (cref.setWidth 32).toNat)
                                  have hnc_le : nc.toNat ≤ h.arena_len.toNat := by
                                    dsimp only [nc]
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                                    · exact collect_arenaNextOff_le _ _ _
                                    · have := collect_arenaNextOff_le vs.arena h.arena_len.toNat
                                        (cref.setWidth 32).toNat
                                      omega
                                  have hnc64_le : (nc.setWidth 64).toNat ≤ h.arena_len.toNat := by
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    exact hnc_le
                                  exact ⟨scr1, hscr1, hnc64_le, hok1, hm1⟩)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              let csz := vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                (4 % 2 ^ 64) % 2 ^ 64 / 4]'hcr2_lt
                              have hcsz_ge3 : 3 ≤ csz.toNat := by assumption
                              have hcsz_le : csz.toNat ≤ h.arena_len.toNat := by
                                have hc1 : csz.toNat % 2 ^ 64 ≤ h.arena_len.toNat := by assumption
                                have := csz.isLt
                                rwa [Nat.mod_eq_of_lt (by omega)] at hc1
                              have hc_e : (cref.toNat + 3 + csz.toNat) % 2 ^ 64 ≤
                                  h.arena_len.toNat := by assumption
                              refine wp_join_group
                                (fun (rsat, has_un, _jo, ()) mJ => mJ = mA)
                                (fun _ ⟨rsat, has_un, _jo, ⟨⟩⟩ mJ hmJ => by
                                  rw [hmJ, Blocks.get_here]
                                  refine wp_join_group
                                    (fun (ncl2, tot2, full2, ()) m2 =>
                                      ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                        CollectFit h ncl2 tot2 full2 ∧
                                        CollectMem h hp vs R scr2 m2)
                                    (fun _ ⟨ncl2, tot2, full2, ⟨⟩⟩ m2 ⟨scr2, hscr2, hok2, hm2⟩ => by
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => exact ⟨scr2, hscr2, hok2, hm2⟩)
                                    (fun _ _ => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩
                                        · ftactic =>
                                            refine wp_join_group
                                              (fun (ncl2, tot2, full2, ()) m2 =>
                                                ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                                  CollectFit h ncl2 tot2 full2 ∧
                                                  CollectMem h hp vs R scr2 m2)
                                              (fun _ ⟨ncl2, tot2, full2, ⟨⟩⟩ m2
                                                  ⟨scr2, hscr2, hok2, hm2⟩ => by
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact ⟨scr2, hscr2, hok2, hm2⟩)
                                              (fun _ _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmA⟩
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmA⟩
                                                  · ftactic =>
                                                      exact ⟨scrA, hscrA,
                                                        fun hf => absurd hf (by decide), hmA⟩
                                                  · ftactic =>
                                                      rename_i m_st pk2 hpk2 hpk2l hm2
                                                      have h_idx2 :
                                                          ((cref + 2#64) * 4#64).toNat / 4 =
                                                            (cref.toNat + 2) % 2 ^ 64 *
                                                              (4 % 2 ^ 64) % 2 ^ 64 / 4 := by
                                                        bv_omega
                                                      let csz2 :=
                                                        vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                                          (4 % 2 ^ 64) % 2 ^ 64 / 4]
                                                      have hc0 : ¬ h.scratch_cap.toNat <
                                                          csz2.toNat % 2 ^ 64 := by assumption
                                                      have hc1 : ¬ h.scratch_cap.toNat <
                                                          (nclA.toNat + 1) % 2 ^ 64 := by
                                                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                                                      have hc2 : ¬ h.scratch_cap.toNat <
                                                          (totA.toNat + csz2.toNat) % 2 ^ 64 := by
                                                        assumption
                                                      have hc3 : ¬ h.scratch_cap.toNat <
                                                          (2200 + 5 * ((nclA.toNat + 1) % 2 ^ 64) +
                                                            totA.toNat + csz2.toNat) % 2 ^ 64 := by
                                                        assumption
                                                      have hcw := csz2.isLt
                                                      have hcm : csz2.toNat % 2 ^ 64 = csz2.toNat :=
                                                        Nat.mod_eq_of_lt (by omega)
                                                      rw [hcm] at hc0
                                                      have hbd := collect_arena_bounds hsc hnclA
                                                        htotA (by omega) hc1 hc2 hc3
                                                      have hcsz_eq :
                                                          vs.arena[((cref + 2#64) * 4#64).toNat
                                                              / 4] =
                                                            csz2 := by
                                                        dsimp only [csz2]; congr 1
                                                      refine ⟨pk2, by omega, ?_,
                                                        by framecalc using hm2⟩
                                                      intro _
                                                      rw [hcsz_eq]
                                                      change (nclA + 1#64).toNat ≤ _ ∧
                                                        (totA + csz2.setWidth 64).toNat ≤ _ ∧
                                                        2200 + 5 * (nclA + 1#64).toNat +
                                                          (totA + csz2.setWidth 64).toNat ≤ _
                                                      have hna' : (nclA + 1#64).toNat =
                                                          nclA.toNat + 1 := by bv_omega
                                                      have hta' :
                                                          (totA + csz2.setWidth 64).toNat =
                                                            totA.toNat + csz2.toNat := by bv_omega
                                                      rw [hna', hta']
                                                      exact ⟨hbd.1, hbd.2.1, hbd.2.2.2⟩)
                                        · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩))
                                (fun Js_r hJs_r =>
                                  collect_arena_j_wp hvals_len har_len hal_le hcv_le h2v hc_e
                                    hcr_le (by omega) hmA fun r hu j => hJs_r (r, hu, j, ()) mA rfl)
                          · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩
                          · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩
                          · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩
                          · ftactic => exact ⟨scrA, hscrA, hokA, hmA⟩)
            · ftactic => exact ⟨scrA, hscrA, hmA⟩))

/-- Inner watch-list `k < we` loop body of Loop 1 for `kissat_walk_collect_clauses`. -/
public abbrev collectWatchKExpr
    (ncl0 tot0 : Val i64) (full0 : Val .bool)
    (offv we scap two_v vals_p wstk_p scr_p lit0 : Val i64)
    (Js_exit : Cont [i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_2 =>
      Blocks.cons
        (fun (p : Tup Val [i64, i64, .bool, i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p.snd.snd.snd.fst, Arg.var we, ()) }
            fun p_c =>
          Expr.jnz (Arg.var p_c.fst)
            (Expr.jnz (Arg.var p.snd.snd.fst)
              (Expr.jump Js_exit (Arg.var p.fst, Arg.var p.snd.fst,
                Arg.var p.snd.snd.fst, ()))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.snd.snd.snd.fst, Arg.imm 4, ()) }
                fun p_29 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var wstk_p, Arg.var p_29.fst, ()) }
                fun p_30 =>
              Expr.load i32 (Arg.var p_30.fst) fun ld =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) }
                fun p_31 =>
              Expr.group
                (fun _Js_k =>
                  Blocks.cons
                    (fun (p_r : Tup Val [i64, i64, .bool, i64]) =>
                      Expr.jump Js_2.fst (Arg.var p_r.fst, Arg.var p_r.snd.fst,
                        Arg.var p_r.snd.snd.fst, Arg.var p_r.snd.snd.snd.fst, ()))
                    Blocks.nil)
                fun Js_k =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld, Arg.imm 2147483648, ()) }
                fun p_32 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                  args := (Arg.var p_32.fst, Arg.imm 0, ()) }
                fun p_33 =>
              Expr.jnz (Arg.var p_33.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld, Arg.imm 2147483647, ()) }
                  fun p_34 =>
                Expr.group
                  (fun _Js_b =>
                    Blocks.cons
                      (fun (p_b : Tup Val [i64, i64, .bool]) =>
                        Expr.jump Js_k.fst (Arg.var p_b.fst, Arg.var p_b.snd.fst,
                          Arg.var p_b.snd.snd.fst, Arg.var p_31.fst, ()))
                      Blocks.nil)
                  fun Js_b =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_34.fst, ()) }
                  fun p_35 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                    args := (Arg.var p_35.fst, Arg.var two_v, ()) }
                  fun p_36 =>
                Expr.jnz (Arg.var p_36.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_34.fst, ()) }
                    fun p_37 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                      args := (Arg.var lit0, Arg.var p_37.fst, ()) }
                    fun p_38 =>
                  Expr.jnz (Arg.var p_38.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_34.fst, ()) }
                      fun p_39 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var vals_p, Arg.var p_39.fst, ()) }
                      fun p_40 =>
                    Expr.load i8 (Arg.var p_40.fst) fun ld_v =>
                    Expr.let_
                      { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 0, ()) }
                      fun p_41 =>
                    Expr.let_
                      { sig := [i8], code := OpCode.sext 8 32,
                        args := (Arg.var ld_v, ()) }
                      fun p_42 =>
                    Expr.let_
                      { sig := [i8], code := OpCode.sext 8 32,
                        args := (Arg.var p_41.fst, ()) }
                      fun p_43 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .sle i32 Ty.bool rfl,
                        args := (Arg.var p_42.fst, Arg.var p_43.fst, ()) }
                      fun p_44 =>
                    Expr.jnz (Arg.var p_44.fst)
                      (Expr.group
                        (fun _Js_3 =>
                          Blocks.cons
                            (fun (_p45 : Tup Val []) =>
                              Expr.group
                                (fun _Js_4 =>
                                  Blocks.cons
                                    (fun (p_w : Tup Val [i64, i64, .bool]) =>
                                      Expr.jump Js_b.fst (Arg.var p_w.fst,
                                        Arg.var p_w.snd.fst, Arg.var p_w.snd.snd.fst, ()))
                                    Blocks.nil)
                                fun Js_w =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p.fst, Arg.imm 1, ()) }
                                fun p_46 =>
                              Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                  args := (Arg.var p_46.fst, Arg.var scap, ()) }
                                fun p_47 =>
                              Expr.jnz (Arg.var p_47.fst)
                                (Expr.jump Js_w.fst (Arg.var p.fst, Arg.var p.snd.fst,
                                  Arg.imm true, ()))
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.snd.fst, Arg.imm 2, ()) }
                                  fun p_48 =>
                                Expr.let_
                                  { sig := [i64, i64],
                                    code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                    args := (Arg.var p_48.fst, Arg.var scap, ()) }
                                  fun p_49 =>
                                Expr.jnz (Arg.var p_49.fst)
                                  (Expr.jump Js_w.fst (Arg.var p.fst, Arg.var p.snd.fst,
                                    Arg.imm true, ()))
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                    fun p_50 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.imm 5, Arg.var p_50.fst, ()) }
                                    fun p_51 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.imm 2200, Arg.var p_51.fst, ()) }
                                    fun p_52 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p_52.fst, Arg.var p.snd.fst, ()) }
                                    fun p_53 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p_53.fst, Arg.imm 2, ()) }
                                    fun p_54 =>
                                  Expr.let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                      args := (Arg.var p_54.fst, Arg.var scap, ()) }
                                    fun p_55 =>
                                  Expr.jnz (Arg.var p_55.fst)
                                    (Expr.jump Js_w.fst (Arg.var p.fst, Arg.var p.snd.fst,
                                      Arg.imm true, ()))
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.sext 32 64,
                                        args := (Arg.imm 1, ()) }
                                      fun p_56 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.shl i64,
                                        args := (Arg.var p.fst, Arg.var p_56.fst, ()) }
                                      fun p_57 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.imm 2200, Arg.var p_57.fst, ()) }
                                      fun p_58 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_58.fst, Arg.imm 4, ()) }
                                      fun p_59 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var scr_p, Arg.var p_59.fst, ()) }
                                      fun p_60 =>
                                    Expr.let_
                                      { sig := [i64], code := OpCode.trunc 64 32,
                                        args := (Arg.var lit0, ()) }
                                      fun p_61 =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.or i32,
                                        args := (Arg.var p_61.fst, Arg.imm 2147483648, ()) }
                                      fun p_62 =>
                                    Expr.store (Arg.var p_62.fst) (Arg.var p_60.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.sext 32 64,
                                        args := (Arg.imm 1, ()) }
                                      fun p_63 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.shl i64,
                                        args := (Arg.var p.fst, Arg.var p_63.fst, ()) }
                                      fun p_64 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.imm 2200, Arg.var p_64.fst, ()) }
                                      fun p_65 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_65.fst, Arg.imm 1, ()) }
                                      fun p_66 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_66.fst, Arg.imm 4, ()) }
                                      fun p_67 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var scr_p, Arg.var p_67.fst, ()) }
                                      fun p_68 =>
                                    Expr.store (Arg.var p_34.fst) (Arg.var p_68.fst)
                                    (Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p.fst, Arg.imm 1, ()) }
                                      fun p_69 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p.snd.fst, Arg.imm 2, ()) }
                                      fun p_70 =>
                                    Expr.jump Js_w.fst (Arg.var p_69.fst, Arg.var p_70.fst,
                                      Arg.var p.snd.snd.fst, ())))))))
                            Blocks.nil)
                        fun Js_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var vals_p, Arg.var lit0, ()) }
                        fun p_45 =>
                      Expr.load i8 (Arg.var p_45.fst) fun ld_v0 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.trunc 32 8,
                          args := (Arg.imm 0, ()) }
                        fun p_46 =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var ld_v0, ()) }
                        fun p_47 =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var p_46.fst, ()) }
                        fun p_48 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                          args := (Arg.var p_47.fst, Arg.var p_48.fst, ()) }
                        fun p_49 =>
                      Expr.jnz (Arg.var p_49.fst)
                        (Expr.jump Js_3.fst ())
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_34.fst, ()) }
                          fun p_50 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var vals_p, Arg.var p_50.fst, ()) }
                          fun p_51 =>
                        Expr.load i8 (Arg.var p_51.fst) fun ld_v1 =>
                        Expr.let_
                          { sig := [i32], code := OpCode.trunc 32 8,
                            args := (Arg.imm 0, ()) }
                          fun p_52 =>
                        Expr.let_
                          { sig := [i8], code := OpCode.sext 8 32,
                            args := (Arg.var ld_v1, ()) }
                          fun p_53 =>
                        Expr.let_
                          { sig := [i8], code := OpCode.sext 8 32,
                            args := (Arg.var p_52.fst, ()) }
                          fun p_54 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                            args := (Arg.var p_53.fst, Arg.var p_54.fst, ()) }
                          fun p_55 =>
                        Expr.jnz (Arg.var p_55.fst)
                          (Expr.jump Js_3.fst ())
                          (Expr.jump Js_b.fst (Arg.var p.fst, Arg.var p.snd.fst,
                            Arg.var p.snd.snd.fst, ()))))
                      (Expr.jump Js_b.fst (Arg.var p.fst, Arg.var p.snd.fst,
                        Arg.var p.snd.snd.fst, ())))
                    (Expr.jump Js_b.fst (Arg.var p.fst, Arg.var p.snd.fst,
                      Arg.var p.snd.snd.fst, ())))
                  (Expr.jump Js_b.fst (Arg.var p.fst, Arg.var p.snd.fst,
                    Arg.var p.snd.snd.fst, ())))
                (Expr.group
                  (fun _Js_nb =>
                    Blocks.cons
                      (fun (p_34 : Tup Val [i64]) =>
                        Expr.jump Js_k.fst (Arg.var p.fst, Arg.var p.snd.fst,
                          Arg.var p.snd.snd.fst, Arg.var p_34.fst, ()))
                      Blocks.nil)
                  fun Js_nb =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                    args := (Arg.var p_31.fst, Arg.var we, ()) }
                  fun p_n =>
                Expr.jnz (Arg.var p_n.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_31.fst, Arg.imm 1, ()) }
                    fun p_n1 =>
                  Expr.jump Js_nb.fst (Arg.var p_n1.fst, ()))
                  (Expr.jump Js_nb.fst (Arg.var p_31.fst, ())))))
            (Expr.jump Js_exit (Arg.var p.fst, Arg.var p.snd.fst,
              Arg.var p.snd.snd.fst, ())))
        Blocks.nil)
    fun Js =>
      Expr.jump Js.fst (Arg.var ncl0, Arg.var tot0, Arg.var full0, Arg.var offv, ())

/-- Soundness of inner watch-list `k < we` loop for `kissat_walk_collect_clauses`. -/
public theorem collect_watch_k_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp lit0 offv we ncl0 tot0 : BitVec 64} {full0 : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {scrL : List (BitVec 32)} {mL : Mem 64}
    {Js_exit : Cont [i64, i64, Ty.bool]}
    (hwe_le : we.toNat ≤ h.wlen.toNat)
    (hoff_le : offv.toNat ≤ we.toNat)
    (hlit_lt : lit0.toNat < 2 * h.cur_vars.toNat)
    (hwc : h.wcap.toNat < 2 ^ 64)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hscrL : scrL.length = vs.scratch_buf.length)
    (hokL : CollectFit h ncl0 tot0 full0)
    (hmL : CollectMem h hp vs R scrL mL)
    (hJs_exit : ∀ ncl' tot' full' m',
      (∃ scr', scr'.length = vs.scratch_buf.length ∧
        CollectFit h ncl' tot' full' ∧ CollectMem h hp vs R scr' m') →
      Js_exit (ncl', tot', full', ()) m') :
    wp Γ Q X (collectWatchKExpr ncl0 tot0 full0 offv we h.scratch_cap (h.cur_vars <<< 1)
      h.values h.watch_stk h.scratch_buf lit0 Js_exit) mL := by
  have h2_lit0 : lit0.toNat < vs.values.length := by omega
  refine wp_loop_inv
      (Inv := fun (nclK, totK, fullK, k, ()) mK =>
        ∃ scrK, scrK.length = vs.scratch_buf.length ∧
          k.toNat ≤ h.wcap.toNat ∧
          CollectFit h nclK totK fullK ∧ CollectMem h hp vs R scrK mK)
      (μ := fun (_, _, fullK, k, ()) _ =>
        (if fullK then 0 else 1) + (h.wcap.toNat - k.toNat))
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨scrL, hscrL, by omega, hokL, hmL⟩)
      (fun _ ⟨nclK, totK, fullK, k, ⟨⟩⟩ mK ⟨scrK, hscrK, hk_le, hokK, hmK⟩ ihK => by
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩
          · ftactic =>
              have hk_lt : k.toNat < h.wcap.toNat := by
                have hc_k : k.toNat < we.toNat := by assumption
                omega
              have hfullK_f : fullK = false := by
                cases fullK
                · rfl
                · exact absurd (by assumption : (true : Bool) = false) (by decide)
              obtain ⟨hnclK, htotK, hfitK⟩ := hokK hfullK_f
              have hk1 : (k + 1 : BitVec 64).toNat = k.toNat + 1 := by bv_omega
              refine wp_join_group
                (fun (ncl1, tot1, full1, k1, ()) m1 =>
                  ∃ scr1, scr1.length = vs.scratch_buf.length ∧
                    k.toNat < k1.toNat ∧ k1.toNat ≤ h.wcap.toNat ∧
                    CollectFit h ncl1 tot1 full1 ∧ CollectMem h hp vs R scr1 m1)
                (fun _ ⟨ncl1, tot1, full1, k1, ⟨⟩⟩ m1 ⟨scr1, hscr1, hk1_gt, hk1_le, hok1, hm1⟩ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => cases full1 <;> rw [hfullK_f] <;> simp <;> omega
                    · ftactic => exact ⟨scr1, hscr1, hk1_le, hok1, hm1⟩)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group
                          (fun (nclB, totB, fullB, ()) mB =>
                            ∃ scrB, scrB.length = vs.scratch_buf.length ∧
                              CollectFit h nclB totB fullB ∧ CollectMem h hp vs R scrB mB)
                          (fun _ ⟨nclB, totB, fullB, ⟨⟩⟩ mB ⟨scrB, hscrB, hokB, hmB⟩ => by
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨scrB, hscrB, by omega, by omega, hokB, hmB⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join0 (fun mJ => mJ = mK)
                                    (fun _ mJ hmJ => by
                                      rw [hmJ]
                                      refine wp_join_group
                                        (fun (nclB, totB, fullB, ()) mB =>
                                          ∃ scrB, scrB.length = vs.scratch_buf.length ∧
                                            CollectFit h nclB totB fullB ∧
                                            CollectMem h hp vs R scrB mB)
                                        (fun _ ⟨nclB, totB, fullB, ⟨⟩⟩ mB
                                            ⟨scrB, hscrB, hokB, hmB⟩ => by
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨scrB, hscrB, hokB, hmB⟩)
                                        (fun _ _ => by
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact ⟨scrK, hscrK,
                                                  fun hf => absurd hf (by decide), hmK⟩
                                            · ftactic =>
                                                rename_i m_st pk2 hpk2 hpk2l hm2
                                                have hc1 : ¬ h.scratch_cap.toNat <
                                                    (nclK.toNat + 1) % 2 ^ 64 := by
                                                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                                                have hc2 : ¬ h.scratch_cap.toNat <
                                                    (totK.toNat + 2) % 2 ^ 64 := by assumption
                                                have hc3 : ¬ h.scratch_cap.toNat <
                                                    (2200 + 5 * ((nclK.toNat + 1) % 2 ^ 64) +
                                                      totK.toNat + 2) % 2 ^ 64 := by
                                                  assumption
                                                have hbd := collect_bin_bounds hsc hnclK htotK
                                                  hc1 hc2 hc3
                                                refine ⟨pk2, by omega, fun _ => ?_,
                                                  by framecalc using hm2⟩
                                                have hna : (nclK + 1).toNat = nclK.toNat + 1 := by
                                                  bv_omega
                                                have hta : (totK + 2).toNat = totK.toNat + 2 := by
                                                  bv_omega
                                                rw [hna, hta]
                                                exact ⟨hbd.1, hbd.2.1, hbd.2.2.2⟩))
                                    (fun _ _ => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                        · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩)
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩
                              · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩)
                    · ftactic =>
                        refine wp_join_group
                          (fun (k2, ()) m2 =>
                            m2 = mK ∧ k.toNat < k2.toNat ∧ k2.toNat ≤ h.wcap.toNat)
                          (fun _ ⟨k2, ⟨⟩⟩ m2 ⟨hm2, hk2_gt, hk2_le⟩ => by
                            rw [hm2]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact ⟨scrK, hscrK, hk2_gt, hk2_le, hokK, hmK⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hc_lt : (k + 1#64).toNat < we.toNat := by assumption
                                  exact ⟨rfl, by bv_omega, by bv_omega⟩
                              · ftactic => exact ⟨rfl, by omega, by omega⟩))
          · ftactic => exact ⟨scrK, hscrK, hokK, hmK⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
