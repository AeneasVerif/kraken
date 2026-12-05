/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure-Literal Fast-Path WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarPureFast`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Scalar Update & Ternary Control Shorthands -/

public theorem ev_set_oom {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_oom 1#64).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_oom 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_bve_cnt {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_bve_cnt v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_bve_cnt v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_num_binary {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_num_binary v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_num_binary v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_res_sz {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_res_sz v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_res_sz v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem ev_set_res_sz_inc {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (huns : (cnfOfClauses F_cur).Unsat)
    (hm' : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_inconsistent 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => huns)
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl hm'

public theorem wp_ternary_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.imm t, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if b then t else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

public theorem wp_ternary_u32_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.var t, ()))
          (Expr.jump Js.fst (Arg.var f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if b then t else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

public theorem wp_ternary_u64_zext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t : BitVec 32) (f : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t.setWidth 64 else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm t, ()) }
            fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
    (fun x m' => x = (if b then t.setWidth 64 else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    cases b <;> sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, rfl⟩

/-! ## 2. Clause-Count, Flag/Scratch Updates & Mark-Push Helpers -/

@[expose] public def evArenaArrs : List ArrayFieldTag := [.arena]
@[expose] public def evValsArrs : List ArrayFieldTag := [.values]
@[expose] public def evFlArrs : List ArrayFieldTag := [.flags]

public theorem evArenaArrs_sub : evArenaArrs ⊆ elimVarArrs := by decide
public theorem evArenaArrs_nodup : evArenaArrs.Nodup := by decide
public theorem evValsArrs_sub : evValsArrs ⊆ elimVarArrs := by decide
public theorem evValsArrs_nodup : evValsArrs.Nodup := by decide
public theorem evFlArrs_sub : evFlArrs ⊆ elimVarArrs := by decide
public theorem evFlArrs_nodup : evFlArrs.Nodup := by decide

public theorem elimVar_call_dec_clause {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {hdr : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (hD : FullHdr) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hD vs m' →
      hD.cur_vars = h.cur_vars → hD.arena_len = h.arena_len →
      hD.scratch_cap = h.scratch_cap → hD.extend_len = h.extend_len →
      hD.extend_cap = h.extend_cap → hD.CfgEq h →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdr, ()) k) m := by
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m _ _ ?_)
  dsimp only [decClauseCountSpecWith, vals, Arg.val]
  have hmem0 : (Eq (h.At hp) ⋆ F hp h ⋆ (ArrSet h elimVarArrs vs ⋆ R)) m := by
    rw [show (Eq (h.At hp) ⋆ F hp h ⋆ (ArrSet h elimVarArrs vs ⋆ R)) =
      (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ F hp h ⋆ R) by ac_rfl]
    exact hs.mem
  refine ⟨h, ArrSet h elimVarArrs vs ⋆ R, hmem0, fun m' hm' => ?_⟩
  let hD := decClauseCountHdr h hdr
  have hcfg : h.CfgEq hD := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hm'' : (Eq (hD.At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m' := by
    rw [← hF hp h hD hcfg] at hm'
    rw [show (Eq (hD.At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) =
      (Eq (hD.At hp) ⋆ F hp h ⋆ (ArrSet h elimVarArrs vs ⋆ R)) by ac_rfl]
    exact hm'
  have hcv : hD.cur_vars = h.cur_vars := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hal : hD.arena_len = h.arena_len := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hwl : hD.wlen = h.wlen := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hte : hD.trail_end = h.trail_end := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hpr : hD.propagated = h.propagated := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hcl : hD.cur_level = h.cur_level := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hdm : hD.dense_mode = h.dense_mode := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hinc : hD.inconsistent = h.inconsistent := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hfu : hD.fuel = h.fuel := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hmcl : hD.min_clr_len = h.min_clr_len := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hdel : hD.delayed_len = h.delayed_len := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hel : hD.extend_len = h.extend_len := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have htl : hD.tmp_len = h.tmp_len := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hdc : hD.d.cur = h.d.cur := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hdv : hD.d.val = h.d.val := by
    dsimp only [hD, decClauseCountHdr]; split <;> first | rfl | (split <;> split <;> rfl)
  have hsc : hD.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : hD.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : hD.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  exact hK hD m' (elimVar_set_scalar hF hs hcfg hcv hal hwl hte hpr hcl hdm
    (fun hi => hs.wit.inconsistent_sound (hinc ▸ hi)) (by rw [hfu]; exact Nat.le_refl _)
    hmcl hdel (by rw [hel, hec]; exact hs.cap.extend_len_le)
    (by rw [htl, hmv]; exact hs.cap.tmp_len_le) hdc hdv hm'') hcv hal hsc hel hec hcfg.symm

public theorem ev_set_fl_elim_c {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hfl : fl'.length = vs.flags.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' := by
  let vs' : ArrVals := { vs with flags := fl' }
  have hl' : ArrLensOk h elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hfl.trans (hs.lens .flags (by decide))
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') evFlArrs evFlArrs_sub elimVarArrs_nodup evFlArrs_nodup,
      ev_rest_congr (sub := evFlArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hs.gu23, hmem'⟩

public theorem ev_set_scr_hidx {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hscr : scr'.length = vs.scratch_buf.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' := by
  let vs' : ArrVals := { vs with scratch_buf := scr' }
  have hl' : ArrLensOk h elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hscr.trans (hs.lens .scratch_buf (by decide))
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') evScrArrs evScrArrs_sub
        elimVarArrs_nodup evScrArrs_nodup,
      ev_rest_congr (sub := evScrArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono,
    hs.dense, hs.gu23, hmem'⟩

public abbrev evPureMarkPushBody (hp fl vals scr cv : BitVec 64) (v ov hidx : BitVec 32)
    (Js : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p1 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p1.fst, Arg.var cv, ()))
    fun p2 => Expr.jnz (Arg.var p2.fst)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var ov, Arg.var v, ()))
      fun p3 => Expr.jnz (Arg.var p3.fst)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.fst, Arg.imm 4, ())) fun p5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p5.fst, ())) fun p6 =>
      Expr.load i32 (Arg.var p6.fst) fun ld1 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld1, Arg.imm 1, ())) fun p7 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p7.fst, Arg.imm 0, ()))
        fun p8 => Expr.jnz (Arg.var p8.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p9 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ())) fun p10 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p10.fst, ())) fun p11 =>
        Expr.load i32 (Arg.var p11.fst) fun ld2 =>
        Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld2, Arg.imm 2, ())) fun p12 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var p12.fst, Arg.imm 0, ()))
          fun p13 => Expr.jnz (Arg.var p13.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p14 =>
          Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p15 =>
          Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p14.fst, Arg.var p15.fst, ())) fun p16 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p16.fst, ())) fun p17 =>
          Expr.load i8 (Arg.var p17.fst) fun ld_v =>
          Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p18 =>
          Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_v, ())) fun p19 =>
          Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p18.fst, ())) fun p20 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
            (Arg.var p19.fst, Arg.var p20.fst, ())) fun p21 => Expr.jnz (Arg.var p21.fst)
            (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p22 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p22.fst, Arg.imm 4, ())) fun p23 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p23.fst, ())) fun p24 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ov, ())) fun p25 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p25.fst, Arg.imm 4, ())) fun p26 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fl, Arg.var p26.fst, ())) fun p27 =>
            Expr.load i32 (Arg.var p27.fst) fun ld3 =>
            Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld3, Arg.imm 16, ())) fun p28 =>
            Expr.store (Arg.var p28.fst) (Arg.var p24.fst)
            (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx, ())) fun p29 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p29.fst, Arg.imm 4, ())) fun p30 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p30.fst, ())) fun p31 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var hidx, ())) fun p32 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p32.fst, Arg.imm 4, ())) fun p33 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p33.fst, ())) fun p34 =>
            Expr.load i32 (Arg.var p34.fst) fun ld_h =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_h, ())) fun p35 =>
            Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
              (Arg.var hp, Arg.var p35.fst, Arg.var ov, ()) fun c_push =>
            Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var c_push.fst, ())) fun p36 =>
            Expr.store (Arg.var p36.fst) (Arg.var p31.fst) (Expr.jump Js ())))
            (Expr.jump Js ())) (Expr.jump Js ())) (Expr.jump Js ())) (Expr.jump Js ()))
    (Expr.jump Js ())

public theorem ev_pure_mark_push_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v ov hidx : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscap_ge : 2048 ≤ h.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h)
    (hhlen_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.group (fun _Js => Blocks.cons k Blocks.nil) fun Js =>
        evPureMarkPushBody hp h.flags h.values h.scratch_buf h.cur_vars v ov hidx Js.fst) m := by
  refine wp_join_state (ts := []) (α := ArrVals) (fun _ => ())
    (fun vs' m' =>
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' ∧
      vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
      (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ?_ ?_
  · rintro _ vs' m' ⟨hs', har', hval', hwv', hws', hscr_oth, hhi'⟩
    rw [Blocks.get_here]
    exact hK vs' m' hs' har' hval' hwv' hws' hscr_oth hhi'
  · intro _ hJ
    have hnoop := hJ vs m ⟨hs, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hhlen_ok⟩
    have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
    have hval_len : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
      hs.lens .scratch_buf (by decide)
    have hmv := hs.bounds.max_vars_lt
    have hcv := hs.bounds.cur_vars_le
    have hsc := hs.cap.scratch_cap_lt
    have hm_fl : (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
      have hm := hs.mem
      rw [ArrSet.carve (h := h) (vs := vs) evFlArrs evFlArrs_sub
        elimVarArrs_nodup evFlArrs_nodup] at hm
      exact ev_sep_carve1.mp hm
    sym =>
     fsteps_nogrp
     · ftactic =>
        have hm_val : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
            (ArrSet h (elimVarArrs.filter (· ∉ evValsArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
          have hm := hs.mem
          rw [ArrSet.carve (h := h) (vs := vs) evValsArrs evValsArrs_sub
            elimVarArrs_nodup evValsArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        clear hm_fl
        sym =>
         fsteps_nogrp
         · ftactic =>
            have hm_fl2 : (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
                (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
              have hm := hs.mem
              rw [ArrSet.carve (h := h) (vs := vs) evFlArrs evFlArrs_sub
                elimVarArrs_nodup evFlArrs_nodup] at hm
              exact ev_sep_carve1.mp hm
            clear hm_val
            sym =>
             fsteps_nogrp
             ftactic =>
              rename_i mF pkF hpkF_eq hpkF_len hmF
              have hsF := ev_set_fl_elim_c hs hpkF_len hmF
              have hscr_lenF : vs.scratch_buf.length = h.scratch_cap.toNat :=
                hsF.lens .scratch_buf (by decide)
              have hhidx_lt : hidx.toNat < h.scratch_cap.toNat := by
                rw [hhidx_eq]; unfold bveHeapIdx; split <;> omega
              have hm_scr : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf
                  vs.scratch_buf ⋆ (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs))
                    { vs with flags := pkF } ⋆ (F hp h ⋆ R)))) mF := by
                have hm := hsF.mem
                rw [ArrSet.carve (h := h) (vs := { vs with flags := pkF })
                  evScrArrs evScrArrs_sub elimVarArrs_nodup evScrArrs_nodup] at hm
                exact ev_sep_carve1.mp hm
              clear hm_fl2
              sym =>
               fsteps_nogrp
               ftactic =>
                have hhlenF : ((vs.scratch_buf[hidx.toNat]'(by
                    rw [hscr_lenF]; exact hhidx_lt)).setWidth 64).toNat ≤
                    h.cur_vars.toNat := by
                  rw [FC.bv32_setWidth64_toNat]
                  rw [← hhidx_eq] at hhlen_ok
                  rwa [List.getElem?_eq_getElem (by rw [hscr_lenF]; exact hhidx_lt),
                    Option.getD_some] at hhlen_ok
                refine elimVar_call_heap_push hPush hsF hhlenF ?_
                intro hlen1 vs1 m1 hle1 hs1 har1 hval1 hscr1 hwv1 hws1 hfl1
                have hscr_len1 : vs1.scratch_buf.length = h.scratch_cap.toNat :=
                  hs1.lens .scratch_buf (by decide)
                have hm_scr1 : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf
                    vs1.scratch_buf ⋆ (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs))
                      vs1 ⋆ (F hp h ⋆ R)))) m1 := by
                  have hm := hs1.mem
                  rw [ArrSet.carve (h := h) (vs := vs1) evScrArrs evScrArrs_sub
                    elimVarArrs_nodup evScrArrs_nodup] at hm
                  exact ev_sep_carve1.mp hm
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  rename_i mS pkS hpkS_eq hpkS_len hmS
                  have hsS := ev_set_scr_hidx hs1 hpkS_len hmS
                  refine hJ { vs1 with scratch_buf := pkS } mS
                    ⟨hsS, har1, hval1, hwv1, hws1, fun i hi hne => ?_, ?_⟩
                  · dsimp only
                    rw [hpkS_eq, List.getElem?_set_ne (by rw [hhidx_eq]; exact fun h => hne h.symm),
                      hscr1]
                  · dsimp only
                    have hlt_lim : hlen1.toNat < 2 ^ 32 := by
                      unfold dimacsBound at hmv; omega
                    rw [hpkS_eq, ← hhidx_eq, List.getElem?_set_self (by
                      rw [hscr_len1]; exact hhidx_lt), Option.getD_some,
                      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt_lim]
                    exact hle1
         · ftactic => exact hnoop
     · ftactic => exact hnoop
     · ftactic => exact hnoop
     · ftactic => exact hnoop
     · ftactic => exact hnoop

public theorem ev_pure_occ_mark_loop_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v cr csz hidx : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont []}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcsz : csz = vs.arena[cr.toNat + 2]?.getD 0#32)
    (hscap_ge : 2048 ≤ h.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h)
    (hhlen_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hJ : ∀ (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (Expr.jump Js ()) m') :
    wp Γ Q X
      (Expr.group (fun Js_jj => Blocks.cons (fun (p_jj : Tup Val [i32]) =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
          (Arg.var p_jj.fst, Arg.var csz, ())) fun pc =>
        Expr.jnz (Arg.var pc.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var cr, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1.fst, Arg.imm 3, ())) fun p2 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_jj.fst, ())) fun p3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p2.fst, Arg.var p3.fst, ())) fun p4 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.fst, Arg.imm 4, ())) fun p5 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h.arena, Arg.var p5.fst, ())) fun p6 =>
          Expr.load i32 (Arg.var p6.fst) fun ld_lit =>
          Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld_lit, Arg.imm 1, ())) fun p_uv =>
          Expr.group (fun _Js_step => Blocks.cons (fun (_p : Tup Val []) =>
            Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_jj.fst, Arg.imm 1, ())) fun p_jj1 =>
            Expr.jump Js_jj.fst (Arg.var p_jj1.fst, ())) Blocks.nil) fun Js_step =>
          evPureMarkPushBody hp h.flags h.values h.scratch_buf h.cur_vars v p_uv.fst hidx
            Js_step.fst)
          (Expr.jump Js ())) Blocks.nil) fun Js_jj => Expr.jump Js_jj.fst (Arg.imm 0, ())) m := by
  let LoopInv : (BitVec 32 × ArrVals) → Mem 64 → Prop := fun (jj, vsL) mL =>
    ElimVarInv F F0 F_cur hp h0 vs0 R h vsL mL ∧
    jj.toNat ≤ csz.toNat ∧ vsL.arena = vs.arena ∧ vsL.watch_vec = vs.watch_vec ∧
    vsL.watch_stk = vs.watch_stk ∧
    (vsL.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
    (fun s => csz.toNat - s.1.toNat) LoopInv ?_ ?_
  · intro _ hInit
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hInit (0#32, vs) m ⟨hs, Nat.zero_le _, rfl, rfl, rfl, hhlen_ok⟩
  · rintro _ ⟨jj, vsL⟩ mL ⟨hsL, hjj_le, harL, hwvL, hwsL, hhiL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
     fsteps_nogrp
     · ftactic =>
        have hjj_lt : jj.toNat < csz.toNat := by assumption
        have hwf := hsL.wit.arena.refs_wf cr.toNat (harL ▸ hcr)
        have harlL : vsL.arena.length = h.arena_cap.toNat := hsL.lens .arena (by decide)
        have halL := hsL.bounds.arena_len_le
        have hacL := hsL.bounds.arena_cap_lt
        have hcsz_nat : csz.toNat = arenaClauseSize vsL.arena cr.toNat := by
          simp only [hcsz, ← harL, arenaClauseSize]
        have hwf_bd := hwf.2.2
        have har_idx_lt : cr.toNat + 3 + jj.toNat < h.arena_cap.toNat := by omega
        have hm_ar : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vsL.arena ⋆
            (ArrSet h (elimVarArrs.filter (· ∉ evArenaArrs)) vsL ⋆ (F hp h ⋆ R)))) mL := by
          have hm := hsL.mem
          rw [ArrSet.carve (h := h) (vs := vsL) evArenaArrs evArenaArrs_sub
            elimVarArrs_nodup evArenaArrs_nodup] at hm
          exact ev_sep_carve1.mp hm
        sym =>
         fsteps_nogrp
         ftactic =>
          clear hm_ar
          have hjj1 : (jj + 1#32).toNat = jj.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine ev_pure_mark_push_wp hPush hsL hscap_ge hhidx_eq hhiL ?_
          intro vs' m' hs' har' _ hwv' hws' _ hhi'
          sym =>
           fsteps_nogrp
           ftactic =>
            exact hLoop (jj + 1#32, vs') m' (by dsimp only; omega)
              ⟨hs', by omega, har'.trans harL, hwv'.trans hwvL, hws'.trans hwsL, hhi'⟩
     · ftactic =>
        exact hJ vsL mL hsL harL hwvL hwsL hhiL

/-! ## 3. Pure-Literal Fast-Path Subexpressions & Main Expression -/

@[expose] public def evPureBinBranchExpr (hp fl vals scr cv : BitVec 64)
    (v hidx pure_lit w0 : BitVec 32) (p_next : BitVec 64) (Js : Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w0, Arg.imm 2147483647, ())) fun p_55 =>
  Expr.group (fun _Js_1 => Blocks.cons (fun (_p : Tup Val []) =>
    Expr.jump Js (Arg.var p_next, ())) Blocks.nil) fun Js =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
    (Arg.var p_55.fst, Arg.var pure_lit, ())) fun p_56 =>
  Expr.jnz (Arg.var p_56.fst)
    (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch"
      (Arg.var hp, Arg.var p_55.fst, Arg.var pure_lit, ()) fun _p_57 =>
      Expr.group (fun _Js_1 => Blocks.cons (fun (_p : Tup Val []) =>
        Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p_55.fst, Arg.imm 1, ())) fun p_ov =>
        Expr.group (fun _Js_2 => Blocks.cons (fun (_p : Tup Val []) =>
          Expr.jump Js.fst ()) Blocks.nil) fun Js_skip =>
        evPureMarkPushBody hp fl vals scr cv v p_ov.fst hidx Js_skip.fst) Blocks.nil) fun Js_nb =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 504, ())) fun p_58 =>
      Expr.load i64 (Arg.var p_58.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
        (Arg.var ld, Arg.imm 0, ())) fun p_59 =>
      Expr.jnz (Arg.var p_59.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 504, ())) fun p_60 =>
          Expr.load i64 (Arg.var p_60.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var ld, Arg.imm 1, ())) fun p_61 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 504, ())) fun p =>
          Expr.store (Arg.var p_61.fst) (Arg.var p.fst) (Expr.jump Js_nb.fst ()))
        (Expr.jump Js_nb.fst ()))
    (Expr.jump Js.fst ())

@[expose] public def evPureOccBranchExpr (hp ar ws fl vals scr cv : BitVec 64)
    (v hidx : BitVec 32) (p_next pend : BitVec 64) (Js : Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun _Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
    Expr.jump Js (Arg.var p.fst, ())) Blocks.nil) fun Js =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
    (Arg.var p_next, Arg.var pend, ())) fun p_55 =>
  Expr.jnz (Arg.var p_55.fst)
    (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_next, Arg.imm 4, ())) fun p_56 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ws, Arg.var p_56.fst, ())) fun p_57 =>
      Expr.load i32 (Arg.var p_57.fst) fun ld_13 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_next, Arg.imm 1, ())) fun p_58 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_59 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_59.fst, Arg.imm 4, ())) fun p_60 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p_60.fst, ())) fun p_61 =>
      Expr.load i32 (Arg.var p_61.fst) fun ld_14 =>
      Expr.group (fun _Js_1 => Blocks.cons (fun (_p : Tup Val []) =>
        Expr.jump Js.fst (Arg.var p_58.fst, ())) Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun p_62 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld_14, Arg.var p_62.fst, ())) fun p_63 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl)
        (Arg.var p_63.fst, Arg.imm 0, ())) fun p_64 =>
      Expr.jnz (Arg.var p_64.fst)
        (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
          (Arg.var hp, Arg.var ld_14, ()) fun _p_dec =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_65 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_65.fst, Arg.imm 2, ())) fun p_csz =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_csz.fst, Arg.imm 4, ())) fun p_66 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p_66.fst, ())) fun p_67 =>
          Expr.load i32 (Arg.var p_67.fst) fun ld_csz =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun p_68 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_68.fst, Arg.imm 4, ())) fun p_69 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var p_69.fst, ())) fun p_70 =>
          Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld_14, Arg.imm 524288, ())) fun p_71 =>
          Expr.store (Arg.var p_71.fst) (Arg.var p_70.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_72 =>
              Expr.load i64 (Arg.var p_72.fst) fun ld_16 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_16, Arg.imm 3, ())) fun p_73 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_csz, ())) fun p_78 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_73.fst, Arg.var p_78.fst, ()))
                fun p_79 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_ag =>
              Expr.store (Arg.var p_79.fst) (Arg.var p_ag.fst)
                (Expr.group (fun Js_jj => Blocks.cons (fun (p_jj : Tup Val [i32]) =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
                    (Arg.var p_jj.fst, Arg.var ld_csz, ())) fun pc =>
                  Expr.jnz (Arg.var pc.fst)
                    (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_13, ())) fun q1 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var q1.fst, Arg.imm 3, ())) fun q2 =>
                      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_jj.fst, ())) fun q3 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var q2.fst, Arg.var q3.fst, ())) fun
                          q4 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var q4.fst, Arg.imm 4, ())) fun q5 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar, Arg.var q5.fst, ())) fun q6 =>
                      Expr.load i32 (Arg.var q6.fst) fun ld_lit =>
                      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld_lit, Arg.imm 1, ())) fun
                          p_uv =>
                      Expr.group (fun _Js_step => Blocks.cons (fun (_p : Tup Val []) =>
                        Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_jj.fst, Arg.imm 1, ())) fun
                            p_jj1 =>
                        Expr.jump Js_jj.fst (Arg.var p_jj1.fst, ())) Blocks.nil) fun Js_step =>
                      evPureMarkPushBody hp fl vals scr cv v p_uv.fst hidx Js_step.fst)
                    (Expr.jump Js.fst ())) Blocks.nil) fun Js_jj =>
                  Expr.jump Js_jj.fst (Arg.imm 0, ()))))
        (Expr.jump Js.fst ()))
    (Expr.jump Js.fst (Arg.var p_next, ()))

@[expose] public def evPureClearDeactExpr (hp wvec ws : BitVec 64) (v pure_lit : BitVec 32)
    (poff psz pend : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (fun Js => Blocks.cons (fun (p_50 : Tup Val [i64]) =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
      (Arg.var p_50.fst, Arg.var pend, ())) fun p_51 =>
    Expr.jnz (Arg.var p_51.fst)
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_50.fst, Arg.imm 4, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ws, Arg.var p.fst, ())) fun p =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_50.fst, Arg.imm 1, ())) fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())))
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pure_lit, ())) fun p_52 =>
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_53 =>
        Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_52.fst, Arg.var p_53.fst, ())) fun p_54 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_54.fst, Arg.imm 1, ())) fun p_55 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_55.fst, Arg.imm 4, ())) fun p_56 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p_56.fst, ())) fun p_57 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p_57.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 464, ())) fun p_58 =>
            Expr.load i64 (Arg.var p_58.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var psz, ())) fun p_59 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 464, ())) fun p_60 =>
            Expr.store (Arg.var p_59.fst) (Arg.var p_60.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 896, ())) fun p_61 =>
                Expr.load i64 (Arg.var p_61.fst) fun ld =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 912, ())) fun p_62 =>
                Expr.load i64 (Arg.var p_62.fst) fun ld_12 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ld_12, Arg.imm 4, ())) fun p_63 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_63.fst, ())) fun p_64 =>
                Expr.let_ (Op.mk (OpCode.and i32)
                  (Arg.var pure_lit, Arg.imm 2147483647, ())) fun p_65 =>
                Expr.let_ (Op.mk (OpCode.or i32)
                  (Arg.var p_65.fst, Arg.imm 2147483648, ())) fun p_66 =>
                Expr.store (Arg.var p_66.fst) (Arg.var p_64.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_12, Arg.imm 1, ())) fun p_67 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 912, ())) fun p_68 =>
                    Expr.store (Arg.var p_67.fst) (Arg.var p_68.fst)
                      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable"
                        (Arg.var hp, Arg.var v, Arg.imm 2, ()) fun _p_69 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var hp, Arg.imm 1088, ())) fun p_70 =>
                        Expr.load i64 (Arg.var p_70.fst) fun ld =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_71 =>
                        Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var hp, Arg.imm 1088, ())) fun p =>
                        Expr.store (Arg.var p_71.fst) (Arg.var p.fst)
                          (Expr.ret (Arg.imm 1, ())))))))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var poff, ())

@[expose] public def evPureLoopExpr (hp ar wvec ws fl vals scr cv : BitVec 64)
    (v hidx pure_lit : BitVec 32) (poff psz pend : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (fun Js => Blocks.cons (fun (p_48 : Tup Val [i64]) =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
      (Arg.var p_48.fst, Arg.var pend, ())) fun p_49 =>
    Expr.jnz (Arg.var p_49.fst)
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_48.fst, Arg.imm 4, ())) fun p_50 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ws, Arg.var p_50.fst, ())) fun p_51 =>
        Expr.load i32 (Arg.var p_51.fst) fun ld_12 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_48.fst, Arg.imm 1, ())) fun p_52 =>
        Expr.group (fun _Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
          Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld_12, Arg.imm 2147483648, ())) fun p_53 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl)
          (Arg.var p_53.fst, Arg.imm 0, ())) fun p_54 =>
        Expr.jnz (Arg.var p_54.fst)
          (evPureBinBranchExpr hp fl vals scr cv v hidx pure_lit ld_12 p_52.fst Js.fst)
          (evPureOccBranchExpr hp ar ws fl vals scr cv v hidx p_52.fst pend Js.fst))
      (evPureClearDeactExpr hp wvec ws v pure_lit poff psz pend))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var poff, ())

public abbrev evPureFastExpr (p : Tup Val [i64, i32]) (wvec vals scr : BitVec 64)
    (pl nl nn : BitVec 32) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 912, ())) fun p_28 =>
  Expr.load i64 (Arg.var p_28.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 904, ())) fun p_29 =>
  Expr.load i64 (Arg.var p_29.fst) fun ld_8 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl) (Arg.var ld, Arg.var ld_8, ())) fun
      p_30 =>
  Expr.jnz (Arg.var p_30.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))
    (Expr.group (fun _Js => Blocks.cons (fun (p_31 : Tup Val [i32]) =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 112, ())) fun p_32 =>
      Expr.load i64 (Arg.var p_32.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 120, ())) fun p_33 =>
      Expr.load i64 (Arg.var p_33.fst) fun ld_9 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 800, ())) fun p_fl =>
      Expr.load i64 (Arg.var p_fl.fst) fun ld_fl =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 776, ())) fun p_cv =>
      Expr.load i64 (Arg.var p_cv.fst) fun ld_cv =>
      Expr.group (fun _Js_h => Blocks.cons (fun (p_hidx : Tup Val [i32]) =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_34 =>
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_35 =>
        Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_34.fst, Arg.var p_35.fst, ())) fun p_36 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_36.fst, Arg.imm 4, ())) fun p_37 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p_37.fst, ())) fun p_38 =>
        Expr.load i32 (Arg.var p_38.fst) fun ld_10 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_10, ())) fun p_39 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_31.fst, ())) fun p_40 =>
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_41 =>
        Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_40.fst, Arg.var p_41.fst, ())) fun p_42 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_42.fst, Arg.imm 1, ())) fun p_43 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.fst, Arg.imm 4, ())) fun p_44 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var wvec, Arg.var p_44.fst, ())) fun p_45 =>
        Expr.load i32 (Arg.var p_45.fst) fun ld_11 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_11, ())) fun p_46 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_39.fst, Arg.var p_46.fst, ())) fun p_47 =>
        evPureLoopExpr p.fst ld wvec ld_9 ld_fl vals scr ld_cv p.snd.fst p_hidx.fst p_31.fst
          p_39.fst p_46.fst p_47.fst) Blocks.nil) fun Js_h =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 928, ())) fun p_sc =>
      Expr.load i64 (Arg.var p_sc.fst) fun ld_sc =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
        (Arg.var ld_sc, Arg.imm 16384, ())) fun p_scmp =>
      Expr.jnz (Arg.var p_scmp.fst) (Expr.jump Js_h.fst (Arg.imm 4133, ()))
        (Expr.jump Js_h.fst (Arg.imm 1059, ()))) Blocks.nil) fun Js =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var nn, Arg.imm 0, ())) fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var pl, ()))
      (Expr.jump Js.fst (Arg.var nl, ())))

public theorem wp_ternary_u32_eq0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (nn t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if nn == 0#32 then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var nn, Arg.imm 0, ()))
          fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var t, ()))
          (Expr.jump Js.fst (Arg.var f, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = (if nn == 0#32 then t else f) ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    sym =>
     fsteps_nogrp
     · ftactic =>
        have h0 : nn = 0#32 := by assumption
        exact ⟨by simp [h0], rfl⟩
     · ftactic =>
        have hne : nn ≠ 0#32 := by assumption
        exact ⟨by simp [hne], rfl⟩

public theorem wp_ternary_u32_load_sc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} (hm : (Eq (h.At hp) ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X
      (k (if BitVec.ule 16384#64 h.scratch_cap then 4133#32 else 1059#32, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js_h =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_sc =>
        Expr.load i64 (Arg.var p_sc.fst) fun ld_sc =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
          (Arg.var ld_sc, Arg.imm 16384, ())) fun p_scmp =>
        Expr.jnz (Arg.var p_scmp.fst) (Expr.jump Js_h.fst (Arg.imm 4133, ()))
          (Expr.jump Js_h.fst (Arg.imm 1059, ()))) m := by
  let res : BitVec 32 := if BitVec.ule 16384#64 h.scratch_cap then 4133#32 else 1059#32
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun x m' => x = res ∧ m' = m) ?_ ?_
  · rintro _ x m' ⟨rfl, rfl⟩
    rw [Blocks.get_here]; exact hk
  · intro _ hJ
    sym =>
     fsteps_nogrp
     · ftactic =>
        refine ⟨?_, rfl⟩
        have hle16 : 16384 ≤ h.scratch_cap.toNat := by assumption
        have hbt : BitVec.ule 16384#64 h.scratch_cap = true := by simpa [BitVec.ule] using hle16
        simp [res, hbt]
     · ftactic =>
        refine ⟨?_, rfl⟩
        have hnot16 : ¬ 16384 ≤ h.scratch_cap.toNat := by assumption
        have hbf : BitVec.ule 16384#64 h.scratch_cap = false := by
          rw [Bool.eq_false_iff]; intro hbt
          exact hnot16 (by simpa [BitVec.ule] using hbt)
        simp [res, hbf]

private theorem wp_ev_pure_load4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} (hm : (Eq (h.At hp) ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hk : wp Γ Q X (k h.arena h.watch_stk h.flags h.cur_vars) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 112, ())) fun p_32 =>
       Expr.load i64 (Arg.var p_32.fst) fun ld =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 120, ())) fun p_33 =>
       Expr.load i64 (Arg.var p_33.fst) fun ld_9 =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 800, ())) fun p_fl =>
       Expr.load i64 (Arg.var p_fl.fst) fun ld_fl =>
       Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p_cv =>
       Expr.load i64 (Arg.var p_cv.fst) fun ld_cv =>
       k ld ld_9 ld_fl ld_cv) m := by
  sym =>
   fsteps_nogrp
   ftactic => exact hk

private theorem ev_pure_bin_branch_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx pure_lit w0 : BitVec 32} {p pend poff psz : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {rem : Nat}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hscL : hL.scratch_cap = h0.scratch_cap)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (hpo_le : poff.toNat ≤ p.toNat)
    (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hp_lt : p.toNat < pend.toNat) (hpend_rem : pend.toNat - (p.toNat + 1) = rem)
    (hp1_nat : (p + 1#64).toNat = p.toNat + 1)
    (_hw0_eq : vsL.watch_stk[p.toNat]'(by
      have hws : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
      have := hsL.bounds.cur_vars_le; have := hsL.bounds.max_vars_lt
      have := hsL.bounds.wcap_lt; have := hsL.bounds.wlen_le
      have hcvL := hsL.frame.cur_vars
      have hlb := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
        (by rw [hcvL]; exact hpure_lt)
      omega) = w0)
    (_hw0_bin : w0 &&& 0x80000000#32 ≠ 0#32)
    (htail : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena vsL.watch_stk pure_lit.toNat (p.toNat + 1) rem)
    (hJbin : ∀ (hR : FullHdr) (vsR : ArrVals) (mR : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hR vsR mR →
      hR.extend_len.toNat < hR.extend_cap.toNat →
      hR.scratch_cap = h0.scratch_cap →
      watchOff vsR.watch_vec pure_lit.toNat = poff.toNat →
      watchSize vsR.watch_vec pure_lit.toNat = psz.toNat →
      (vsR.scratch_buf[bveHeapIdx hR]?.getD 0#32).toNat ≤ hR.cur_vars.toNat →
      DenseWatchSliceOk F_cur hR.cur_vars.toNat hR.arena_len.toNat
        vsR.arena vsR.watch_stk pure_lit.toNat (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat) →
      wp Γ Q X (Expr.jump Js (Arg.var (p + 1#64), ())) mR) :
    wp Γ Q X
      (evPureBinBranchExpr hp h0.flags h0.values h0.scratch_buf h0.cur_vars
        v hidx pure_lit w0 (p + 1#64) Js) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
  have hfl_pL : hL.flags = h0.flags := congrArg FullHdrCfg.flags hsL.frame.cfg
  have hval_pL : hL.values = h0.values := congrArg FullHdrCfg.values hsL.frame.cfg
  have hscr_pL : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsL.frame.cfg
  have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
  have hwcapL := hsL.bounds.wcap_lt
  have hwlenL := hsL.bounds.wlen_le
  have hcvL_le := hsL.bounds.cur_vars_le
  have hmvL := hsL.bounds.max_vars_lt
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
    (by rw [hcvL]; exact hpure_lt)
  dsimp only [evPureBinBranchExpr]
  sym =>
   fsteps_nogrp
   ftactic =>
    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (fun s m' => ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
        s.1.extend_len.toNat < s.1.extend_cap.toNat ∧
        s.1.scratch_cap = h0.scratch_cap ∧
        watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
        watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
        (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
        DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
          s.2.arena s.2.watch_stk pure_lit.toNat (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat))
      ?_ ?_
    · rintro _ ⟨hR, vsR⟩ mR ⟨hsR, helR, hscR, hoffR, hszR, hhiR, hslR⟩
      rw [Blocks.get_here]
      exact hJbin hR vsR mR hsR helR hscR hoffR hszR hhiR hslR
    · intro _ hJstep
      sym =>
       fsteps_nogrp
       · ftactic =>
          have hot_ne : (w0 &&& 0x7FFFFFFF#32) ≠ pure_lit := by assumption
          refine elimVar_call_remove_bin hRem hsL hot_ne (by rw [hcvL]; exact hpure_lt) ?_
          intro wu' vsR mR hsR harR _ _ hscrR hoffR hszR hstkR
          have htailR : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
              vsR.arena vsR.watch_stk pure_lit.toNat (p + 1#64).toNat
              (pend.toNat - (p + 1#64).toNat) := by
            rw [hp1_nat, hpend_rem, harR]
            have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
              rw [CNF.entails_def]; exact fun _ h => h
            exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ h => h)
              (fun j hj => hstkR (p.toNat + 1 + j) (by omega)
                (by rw [hoffL]; omega) (by rw [hoffL, hszL]; omega)) htail
          have hhidxR : hidx.toNat = bveHeapIdx (hL.set_wusable wu') := by
            rw [hhidx_eq]; dsimp only [bveHeapIdx]
            rw [show (hL.set_wusable wu').scratch_cap = h0.scratch_cap from hscL]
          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
            (fun s m' => ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
              s.1.extend_len.toNat < s.1.extend_cap.toNat ∧
              s.1.scratch_cap = h0.scratch_cap ∧
              watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
              watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
              (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
              DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
                s.2.arena s.2.watch_stk pure_lit.toNat (p + 1#64).toNat
                (pend.toNat - (p + 1#64).toNat)) ?_ ?_
          · rintro _ ⟨hM, vsM⟩ mM ⟨hsM, helM, hscM, hoffM, hszM, hhiM, hslM⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
             fsteps_nogrp
             ftactic =>
              have hfl_M : hM.flags = h0.flags := congrArg FullHdrCfg.flags hsM.frame.cfg
              have hval_M : hM.values = h0.values := congrArg FullHdrCfg.values hsM.frame.cfg
              have hscr_M : hM.scratch_buf = h0.scratch_buf :=
                congrArg FullHdrCfg.scratch_buf hsM.frame.cfg
              have hcv_M : hM.cur_vars = h0.cur_vars := hsM.frame.cur_vars
              have hhidxM : hidx.toNat = bveHeapIdx hM := by
                rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hscM]
              rw [← hfl_M, ← hval_M, ← hscr_M, ← hcv_M]
              refine ev_pure_mark_push_wp hPush hsM (by rw [hscM]; exact hscap_ge) hhidxM hhiM ?_
              intro vsN mN hsN harN _ hwvN hwsN _ hhiN
              have hslN : DenseWatchSliceOk F_cur hM.cur_vars.toNat hM.arena_len.toNat
                  vsN.arena vsN.watch_stk pure_lit.toNat (p + 1#64).toNat
                  (pend.toNat - (p + 1#64).toNat) := by
                rw [harN, hwsN]; exact hslM
              exact hJstep (hM, vsN) mN
                ⟨hsN, helM, hscM, by rw [hwvN]; exact hoffM,
                 by rw [hwvN]; exact hszM, hhiN, hslN⟩
          · intro _ hJnb
            have hmR4 := ev_sep_lr4.mpr hsR.mem
            sym =>
             fsteps_nogrp
             · ftactic =>
                rename_i mNb hmNb
                exact hJnb ((hL.set_wusable wu').set_num_binary
                    ((hL.set_wusable wu').num_binary - 1#64), vsR) mNb
                  ⟨ev_set_num_binary hF hsR
                    (v := (hL.set_wusable wu').num_binary - 1#64) hmNb,
                   helL, hscL, hoffR.trans hoffL, hszR.trans hszL,
                   by rw [hscrR]; exact hhiL, htailR⟩
             · ftactic =>
                exact hJnb (hL.set_wusable wu', vsR) mR
                  ⟨hsR, helL, hscL, hoffR.trans hoffL, hszR.trans hszL,
                   by rw [hscrR]; exact hhiL, htailR⟩
       · ftactic =>
          have htail1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
              vsL.arena vsL.watch_stk pure_lit.toNat (p + 1#64).toNat
              (pend.toNat - (p + 1#64).toNat) := by
            rw [hp1_nat, hpend_rem]; exact htail
          exact hJstep (hL, vsL) mL ⟨hsL, helL, hscL, hoffL, hszL, hhiL, htail1⟩

private theorem ev_pure_occ_branch_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx cr : BitVec 32} {p pend poff psz : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {rem : Nat} {pure_lit : BitVec 32}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hscL : hL.scratch_cap = h0.scratch_cap)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hpend_rem : pend.toNat - p.toNat = rem + 2)
    (hp1_nat : (p + 1#64).toNat = p.toNat + 1)
    (hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2)
    (hcr_eq : vsL.watch_stk[p.toNat + 1]'(by
      have hws : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
      have := hsL.bounds.cur_vars_le; have := hsL.bounds.max_vars_lt
      have := hsL.bounds.wcap_lt; have := hsL.bounds.wlen_le
      have hcvL := hsL.frame.cur_vars
      have hlb := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
        (by rw [hcvL]; exact hpure_lt)
      omega) = cr)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (htail : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena vsL.watch_stk pure_lit.toNat (p.toNat + 2) rem)
    (hmL_p : (Eq (hL.At hp) ⋆ (array (t := i32) h0.arena vsL.arena ⋆
      (array (t := i32) h0.watch_vec vsL.watch_vec ⋆ (array (t := i32) h0.watch_stk vsL.watch_stk ⋆
        (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R)))))) mL)
    (hJocc : ∀ (hG : FullHdr) (vsG : ArrVals) (mG : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG →
      hG.extend_len.toNat < hG.extend_cap.toNat →
      hG.scratch_cap = h0.scratch_cap →
      watchOff vsG.watch_vec pure_lit.toNat = poff.toNat →
      watchSize vsG.watch_vec pure_lit.toNat = psz.toNat →
      (vsG.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat →
      DenseWatchSliceOk F_cur hG.cur_vars.toNat hG.arena_len.toNat
        vsG.arena vsG.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
        (pend.toNat - ((p + 1#64) + 1#64).toNat) →
      wp Γ Q X (Expr.jump Js (Arg.var ((p + 1#64) + 1#64), ())) mG) :
    wp Γ Q X
      (evPureOccBranchExpr hp h0.arena h0.watch_stk h0.flags h0.values h0.scratch_buf h0.cur_vars
        v hidx (p + 1#64) pend Js) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
  have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
  have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
  have hfl_pL : hL.flags = h0.flags := congrArg FullHdrCfg.flags hsL.frame.cfg
  have hval_pL : hL.values = h0.values := congrArg FullHdrCfg.values hsL.frame.cfg
  have hscr_pL : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsL.frame.cfg
  have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
  have harlL : vsL.arena.length = hL.arena_cap.toNat := hsL.lens .arena (by decide)
  have hwcapL := hsL.bounds.wcap_lt
  have hwlenL := hsL.bounds.wlen_le
  have hcvL_le := hsL.bounds.cur_vars_le
  have hmvL := hsL.bounds.max_vars_lt
  have halL := hsL.bounds.arena_len_le
  have hacL := hsL.bounds.arena_cap_lt
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
    (by rw [hcvL]; exact hpure_lt)
  have hwf := hsL.wit.arena.refs_wf cr.toNat hcr_ref
  dsimp only [evPureOccBranchExpr]
  sym =>
   fsteps_nogrp
   ftactic =>
    refine wp_join_state (ts := [i64]) (α := FullHdr × ArrVals) (fun _ => ((p + 1#64) + 1#64, ()))
      (fun s m' => ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
        s.1.extend_len.toNat < s.1.extend_cap.toNat ∧
        s.1.scratch_cap = h0.scratch_cap ∧
        watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
        watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
        (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
        DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
          s.2.arena s.2.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
          (pend.toNat - ((p + 1#64) + 1#64).toNat)) ?_ ?_
    · rintro _ ⟨hG, vsG⟩ mG ⟨hsG, helG, hscG, hoffG, hszG, hhiG, hslG⟩
      rw [Blocks.get_here]; dsimp only
      exact hJocc hG vsG mG hsG helG hscG hoffG hszG hhiG hslG
    · intro _ hJouter
      have hcr_ws_lt : (vsL.watch_stk[p.toNat + 1]'(by omega)).toNat < hL.arena_cap.toNat := by
        rw [hcr_eq]; omega
      sym =>
       fsteps_nogrp
       · ftactic =>
          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
            (fun s m' => ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
              s.1.extend_len.toNat < s.1.extend_cap.toNat ∧
              s.1.scratch_cap = h0.scratch_cap ∧
              watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
              watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
              (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
              DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
                s.2.arena s.2.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
                (pend.toNat - ((p + 1#64) + 1#64).toNat)) ?_ ?_
          · rintro _ ⟨hG, vsG⟩ mG ⟨hsG, helG, hscG, hoffG, hszG, hhiG, hslG⟩
            rw [Blocks.get_here]; dsimp only
            exact hJouter (hG, vsG) mG ⟨hsG, helG, hscG, hoffG, hszG, hhiG, hslG⟩
          · intro _ hJg
            sym =>
             fsteps_nogrp
             · ftactic =>
                have hhdr_eq : vsL.arena[cr.toNat]'(by rw [harlL]; omega) =
                    vsL.arena[cr.toNat]?.getD 0#32 := by
                  rw [List.getElem?_eq_getElem (by rw [harlL]; omega), Option.getD_some]
                refine elimVar_call_dec_clause hF hDec hsL ?_
                intro hD mD hsD hcvD halD hscD helD hecD hcfgD
                have hmD_p := elimVar_carve_pure hsD
                have har_pD : hD.arena = h0.arena :=
                  (congrArg FullHdrCfg.arena hcfgD.symm).trans har_pL
                have hwv_pD : hD.watch_vec = h0.watch_vec :=
                  (congrArg FullHdrCfg.watch_vec hcfgD.symm).trans hwv_pL
                have hws_pD : hD.watch_stk = h0.watch_stk :=
                  (congrArg FullHdrCfg.watch_stk hcfgD.symm).trans hws_pL
                have hfl_pD : hD.flags = h0.flags :=
                  (congrArg FullHdrCfg.flags hcfgD.symm).trans hfl_pL
                have hval_pD : hD.values = h0.values :=
                  (congrArg FullHdrCfg.values hcfgD.symm).trans hval_pL
                have hscr_pD : hD.scratch_buf = h0.scratch_buf :=
                  (congrArg FullHdrCfg.scratch_buf hcfgD.symm).trans hscr_pL
                have harlD : vsL.arena.length = hD.arena_cap.toNat := hsD.lens .arena (by decide)
                have halD_le := hsD.bounds.arena_len_le
                have hacD := hsD.bounds.arena_cap_lt
                have hcrD : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat := by
                  rw [halD]; exact hcr_ref
                rw [har_pD, hwv_pD, hws_pD] at hmD_p
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  rename_i mA pkA hpkA_eq hpkA_len hmA mG hmG
                  clear hmA
                  cases hpkA_eq
                  rw [← har_pD, ← hwv_pD, ← hws_pD] at hmG
                  simp only [hcr_eq] at hmG ⊢
                  let arG := vsL.arena.set cr.toNat
                    (vsL.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)
                  let ag' := (hD.arena_garbage + 3#64) +
                    (vsL.arena[cr.toNat + 2]'(by rw [harlD]; omega)).setWidth 64
                  have hsG : ElimVarInv F F0 F_cur hp h0 vs0 R (hD.set_arena_garbage ag')
                      { vsL with arena := arG } mG :=
                    elimVar_mark_garb hF hsD hcrD (by rw [← hhdr_eq]; exact hmG)
                  have hmark_refs :=
                    (arenaClausesInv_markGarb (by rw [harlD]; exact halD_le) hsD.wit.arena hcrD).1
                  dsimp only [arenaHdr] at hmark_refs
                  have hcr_G : cr.toNat ∈ arenaClauseRefs arG hD.arena_len.toNat := by
                    dsimp only [arG]; rw [hmark_refs]; exact hcrD
                  have hcsz_G : vsL.arena[cr.toNat + 2]'(by rw [harlD]; omega) =
                      arG[cr.toNat + 2]?.getD 0#32 := by
                    dsimp only [arG]
                    rw [List.getElem?_set_ne (by omega),
                      List.getElem?_eq_getElem (by rw [harlD]; omega), Option.getD_some]
                  have har_G : (hD.set_arena_garbage ag').arena = h0.arena := by
                    dsimp only [FullHdr.set_arena_garbage]; exact har_pD
                  have hfl_G : (hD.set_arena_garbage ag').flags = h0.flags := by
                    dsimp only [FullHdr.set_arena_garbage]; exact hfl_pD
                  have hval_G : (hD.set_arena_garbage ag').values = h0.values := by
                    dsimp only [FullHdr.set_arena_garbage]; exact hval_pD
                  have hscr_G : (hD.set_arena_garbage ag').scratch_buf = h0.scratch_buf := by
                    dsimp only [FullHdr.set_arena_garbage]; exact hscr_pD
                  have hcv_G : (hD.set_arena_garbage ag').cur_vars = hL.cur_vars := by
                    dsimp only [FullHdr.set_arena_garbage]; exact hcvD
                  have hsc_G : (hD.set_arena_garbage ag').scratch_cap = h0.scratch_cap := by
                    dsimp only [FullHdr.set_arena_garbage]; exact hscD.trans hscL
                  have hhiG :
                      (vsL.scratch_buf[bveHeapIdx (hD.set_arena_garbage ag')]?.getD 0#32).toNat ≤
                      (hD.set_arena_garbage ag').cur_vars.toNat := by
                    rw [hcv_G]; dsimp only [bveHeapIdx]; rw [hsc_G, ← hscL]; exact hhiL
                  have hhidx_G : hidx.toNat = bveHeapIdx (hD.set_arena_garbage ag') := by
                    rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hsc_G]
                  have har_eqG : ({ vsL with arena := arG } : ArrVals).arena = arG := rfl
                  have hcr_G' : cr.toNat ∈ arenaClauseRefs
                      ({ vsL with arena := arG } : ArrVals).arena
                      (hD.set_arena_garbage ag').arena_len.toNat := by
                    rw [har_eqG]; exact hcr_G
                  have hcsz_G' : vsL.arena[cr.toNat + 2]'(by rw [harlD]; omega) =
                      ({ vsL with arena := arG } : ArrVals).arena[cr.toNat + 2]?.getD 0#32 := by
                    rw [har_eqG]; exact hcsz_G
                  have hsc_geG : 2048 ≤ (hD.set_arena_garbage ag').scratch_cap.toNat := by
                    rw [hsc_G]; exact hscap_ge
                  rw [← har_G, ← hfl_G, ← hval_G, ← hscr_G, ← hcvL, ← hcv_G]
                  refine ev_pure_occ_mark_loop_wp hPush hsG hcr_G' hcsz_G' hsc_geG hhidx_G hhiG ?_
                  intro vs' m' hs' har' hwv' hws' hhi'
                  have htailG : DenseWatchSliceOk F_cur hD.cur_vars.toNat hD.arena_len.toNat
                      vs'.arena vs'.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
                      (pend.toNat - ((p + 1#64) + 1#64).toNat) := by
                    rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega,
                      hcvD, halD, har', har_eqG, hws']
                    dsimp only [arG]
                    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
                      rw [CNF.entails_def]; exact fun _ h => h
                    exact denseWatchSliceOk_mono hent (Nat.le_refl _)
                      (fun r hr => by rw [halD] at hmark_refs; exact hmark_refs ▸ hr)
                      (fun _ _ => rfl) htail
                  have hwv_G' : vs'.watch_vec = vsL.watch_vec := hwv'
                  exact hJg (hD.set_arena_garbage ag', vs') m'
                    ⟨hs',
                     show (hD.set_arena_garbage ag').extend_len.toNat <
                         (hD.set_arena_garbage ag').extend_cap.toNat by
                       rw [show (hD.set_arena_garbage ag').extend_len = hD.extend_len from rfl,
                         show (hD.set_arena_garbage ag').extend_cap = hD.extend_cap from rfl,
                         helD, hecD]
                       exact helL,
                     hsc_G,
                     show watchOff vs'.watch_vec pure_lit.toNat = poff.toNat by
                       rw [hwv_G']; exact hoffL,
                     show watchSize vs'.watch_vec pure_lit.toNat = psz.toNat by
                       rw [hwv_G']; exact hszL,
                     hhi',
                     show DenseWatchSliceOk F_cur (hD.set_arena_garbage ag').cur_vars.toNat
                         (hD.set_arena_garbage ag').arena_len.toNat vs'.arena vs'.watch_stk
                         pure_lit.toNat ((p + 1#64) + 1#64).toNat
                         (pend.toNat - ((p + 1#64) + 1#64).toNat) by
                       rw [show (hD.set_arena_garbage ag').cur_vars = hD.cur_vars from rfl,
                         show (hD.set_arena_garbage ag').arena_len = hD.arena_len from rfl]
                       exact htailG⟩
             · ftactic =>
                have htail2 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
                    vsL.arena vsL.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
                    (pend.toNat - ((p + 1#64) + 1#64).toNat) := by
                  rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega]; exact htail
                exact hJg (hL, vsL) mL ⟨hsL, helL, hscL, hoffL, hszL, hhiL, htail2⟩

private theorem ev_pure_clear_deact_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pure_lit : BitVec 32}
    {poff psz pend : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hv0 : v.toNat < h0.cur_vars.toNat) (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hpo_le : poff.toNat ≤ pend.toNat) (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (hmL_p : (Eq (hL.At hp) ⋆ (array (t := i32) h0.arena vsL.arena ⋆
      (array (t := i32) h0.watch_vec vsL.watch_vec ⋆ (array (t := i32) h0.watch_stk vsL.watch_stk ⋆
        (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R)))))) mL)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evPureClearDeactExpr hp h0.watch_vec h0.watch_stk v pure_lit poff psz pend) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
  have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
  have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
  have hwvlL : vsL.watch_vec.length = 4 * hL.max_vars.toNat := hsL.lens .watch_vec (by decide)
  have hmvL := hsL.bounds.max_vars_lt
  have hcvL_le := hsL.bounds.cur_vars_le
  have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
  have hwcapL := hsL.bounds.wcap_lt
  have hwlenL := hsL.bounds.wlen_le
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
    (by rw [hcvL]; exact hpure_lt)
  let SentInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
    fun (k, wstkK) mK =>
      poff.toNat ≤ k.toNat ∧ k.toNat ≤ pend.toNat ∧ wstkK.length = hL.wcap.toNat ∧
      (∀ idx < hL.wcap.toNat, (idx < poff.toNat ∨ pend.toNat ≤ idx) →
        wstkK[idx]? = vsL.watch_stk[idx]?) ∧
      (Eq (hL.At hp) ⋆ (array (t := i32) h0.arena vsL.arena ⋆
        (array (t := i32) h0.watch_vec vsL.watch_vec ⋆ (array (t := i32) h0.watch_stk wstkK ⋆
          (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R)))))) mK
  dsimp only [evPureClearDeactExpr]
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat) SentInv ?_ ?_
  · intro _ hKinit
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hKinit (poff, vsL.watch_stk) mL ⟨Nat.le_refl _, hpo_le, hwslL, fun _ _ _ => rfl, hmL_p⟩
  · rintro _ ⟨k, wstkK⟩ mK ⟨hk_lo, hk_hi, hkl, hothK, hmK⟩ hKloop
    rw [Blocks.get_here]; dsimp only
    sym =>
     fsteps_nogrp
     · ftactic =>
        rename_i mK' pk hpk_eq hpk_len hmK'
        have hk_lt : k.toNat < pend.toNat := by assumption
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine hKloop (k + 1#64, pk) mK' (by dsimp only; omega)
          ⟨by omega, by omega, hpk_len.trans hkl, fun idx hidx hor => ?_, hmK'⟩
        rw [hpk_eq, List.getElem?_set_ne (by omega)]
        exact hothK idx hidx hor
     · ftactic =>
        sym =>
         fsteps_nogrp
         ftactic =>
          rename_i mW pkW hpkW_eq _ hmW mClr hmClr
          rw [hpkW_eq, ← har_pL, ← hwv_pL, ← hws_pL] at hmClr
          have hsClr := elimVar_clear_pure_watches hF hsL
            (by rw [hcvL]; exact hpure_lt) hkl
            (fun idx hidx hor => hothK idx hidx (by rw [hoffL, hszL] at hor; omega)) hmClr
          have hmExt := elimVar_carve_ext hsClr
          dsimp only at hmExt
          rw [show ∀ x, (hL.set_wusable x).extend_stk = hL.extend_stk from fun _ => rfl] at hmExt
          have hex_len : vsL.extend_stk.length = hL.extend_cap.toNat :=
            hsClr.lens .extend_stk (by decide)
          have hec_lt : hL.extend_cap.toNat < dimacsBound := hsClr.cap.extend_cap_lt
          unfold dimacsBound at hec_lt
          clear hmK hmW hmClr
          sym =>
           fsteps_nogrp
           ftactic =>
            rename_i mE pkE hpkE_eq hpkE_len pkW2 hpkW2_eq _ hmE mExt hmExt'
            rw [hpkW2_eq] at hmExt'
            have hel1 : (hL.extend_len + 1#64).toNat = hL.extend_len.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hsExt := elimVar_update_ext hF hsClr (hpkE_len.trans hex_len)
              (by omega : (hL.extend_len + 1#64).toNat ≤ hL.extend_cap.toNat) hmExt'
            refine elimVar_call_deactivate hDeact hsExt (by rw [hsExt.frame.cur_vars]; exact hv0) ?_
            intro hD vsD mD hsD _ _ hscrD hcvD hscD
            have hmD4 := ev_sep_lr4.mpr hsD.mem
            sym =>
             fsteps_nogrp
             ftactic =>
              rename_i mFin hmFin
              have hsFin := ev_set_bve_cnt hF hsD hmFin
              have hhiFin : (vsD.scratch_buf[bveHeapIdx hD]?.getD 0#32).toNat ≤
                  hD.cur_vars.toNat := by
                rw [hcvD]; dsimp only [bveHeapIdx]; rw [hscD, hscrD]; exact hhiL
              exact hQ 1#64 _ _ _ hsFin.frame hsFin.bounds hsFin.lens hsFin.wit
                hsFin.lm hsFin.tmk hsFin.nodup (fun _ => hhiFin) hsFin.refs_mono
                (Or.inl rfl) (fun h => by cases h) hsFin.gu23 hsFin.mem

private theorem ev_pure_loop_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx pure_lit : BitVec 32} {poff psz pend : BitVec 64}
    {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hhi_ok : (vs2.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hel_lt : h0.extend_len.toNat < h0.extend_cap.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat) (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hpoff_eq : poff.toNat = watchOff vs2.watch_vec pure_lit.toNat)
    (hpsz_eq : psz.toNat = watchSize vs2.watch_vec pure_lit.toNat)
    (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (evPureLoopExpr hp h0.arena h0.watch_vec h0.watch_stk h0.flags h0.values h0.scratch_buf
        h0.cur_vars v hidx pure_lit poff psz pend) m2 := by
  have hdw2 := elimVar_dense_watches hs2
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hs2.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hs2.bounds.cur_vars_le
  have hwcap0 := hs2.bounds.wcap_lt
  have hwlen0 := hs2.bounds.wlen_le
  have hlay_bd := hdw2.layout.bounds pure_lit.toNat hpure_lt
  let PureInv : (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
    fun (p, hL, vsL) mL =>
      ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL ∧
      poff.toNat ≤ p.toNat ∧ p.toNat ≤ pend.toNat ∧
      hL.extend_len.toNat < hL.extend_cap.toNat ∧
      hL.scratch_cap = h0.scratch_cap ∧
      watchOff vsL.watch_vec pure_lit.toNat = poff.toNat ∧
      watchSize vsL.watch_vec pure_lit.toNat = psz.toNat ∧
      (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat ∧
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
        vsL.arena vsL.watch_stk pure_lit.toNat p.toNat (pend.toNat - p.toNat)
  dsimp only [evPureLoopExpr]
  refine wp_while_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat) PureInv ?_ ?_
  · intro _ hInit
    have hslice0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
        vs2.arena vs2.watch_stk pure_lit.toNat poff.toNat (pend.toNat - poff.toNat) := by
      rw [show pend.toNat - poff.toNat = watchSize vs2.watch_vec pure_lit.toNat by omega,
        hpoff_eq]
      exact hdw2.slices pure_lit.toNat hpure_lt
    sym =>
     fsteps_nogrp
     ftactic =>
      exact hInit (poff, h0, vs2) m2
        ⟨hs2, Nat.le_refl _, by omega, hel_lt, rfl, hpoff_eq.symm, hpsz_eq.symm,
         hhi_ok, hslice0⟩
  · rintro _ ⟨p, hL, vsL⟩ mL
      ⟨hsL, hpo_le, hp_le, helL, hscL, hoffL, hszL, hhiL, hsliceL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
    have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
    have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
    have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
    have hmL_p := elimVar_carve_pure hsL
    rw [har_pL, hwv_pL, hws_pL] at hmL_p
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals]; rw [wp_jnz]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hp_lt : p.toNat < pend.toNat := by
        simpa [liftCmp, CmpOp.evalBits, CmpOp.evalBool, BitVec.ult] using hc
      have hwslL : vsL.watch_stk.length = hL.wcap.toNat :=
        hsL.lens .watch_stk (by decide)
      have hwcapL := hsL.bounds.wcap_lt; have hwlenL := hsL.bounds.wlen_le
      have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
        (by rw [hcvL]; exact hpure_lt)
      have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym =>
       fsteps_nogrp
       ftactic =>
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
          (fun s => (s.1, ()))
          (fun s m' => pend.toNat - s.1.toNat < pend.toNat - p.toNat ∧ PureInv s m')
          ?_ ?_
        · rintro _ s m' ⟨hlt, hinv⟩
          rw [Blocks.get_here]; dsimp only; exact hLoop s m' hlt hinv
        · intro _ hJstep
          generalize hrem_eq : pend.toNat - p.toNat = rem_tot at hsliceL
          cases hsliceL with
          | empty => omega
          | @bin _ rem w0 hw0_get hbin_ne _ hot_lt _ htail =>
            have hw0_eq : vsL.watch_stk[p.toNat]'(by rw [hwslL]; omega) = w0 := by
              have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
              rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
              exact Option.some.inj h1
            simp only [hw0_eq]
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine ev_pure_bin_branch_wp hF hRem hPush hsL hscap_ge hhidx_eq hscL hhiL
                  helL hpure_lt hoffL hszL hpo_le hpend_eq hp_lt (by omega) hp1_nat
                  hw0_eq hbin_ne htail ?_
                intro hR vsR mR hsR helR hscR hoffR hszR hhiR hslR
                exact hJstep (p + 1#64, hR, vsR) mR
                  ⟨by dsimp only; omega, hsR, by omega, by omega, helR, hscR, hoffR, hszR,
                   hhiR, hslR⟩
          | @occ _ rem w0 cr hw0_get hcr_get hbin0 _ _ hcr_ref htail =>
            have hw0_eq : vsL.watch_stk[p.toNat]'(by rw [hwslL]; omega) = w0 := by
              have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
              rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
              exact Option.some.inj h1
            have hcr_eq : vsL.watch_stk[p.toNat + 1]'(by rw [hwslL]; omega) = cr := by
              have h1 : vsL.watch_stk[p.toNat + 1]? = some cr := hcr_get
              rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
              exact Option.some.inj h1
            have hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2 := by
              rw [BitVec.toNat_add, hp1_nat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            simp only [hw0_eq]
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine ev_pure_occ_branch_wp hF hDec hPush hsL hscap_ge hhidx_eq hscL hhiL
                  helL hpure_lt hoffL hszL hpend_eq hrem_eq hp1_nat hp2_nat hcr_eq
                  hcr_ref htail hmL_p ?_
                intro hG vsG mG hsG helG hscG hoffG hszG hhiG hslG
                exact hJstep ((p + 1#64) + 1#64, hG, vsG) mG
                  ⟨by dsimp only; omega, hsG, by omega, by omega, helG, hscG, hoffG, hszG,
                   hhiG, hslG⟩
    · have hp_ge : ¬ p.toNat < pend.toNat := fun hlt =>
        absurd (by simpa [BitVec.ult] using hlt : BitVec.ult p pend = true)
          (by simpa [liftCmp, CmpOp.evalBits, CmpOp.evalBool] using hc)
      exact ev_pure_clear_deact_wp hF hDeact hsL hv0 hpure_lt (by omega) hpend_eq
        hoffL hszL helL hhiL hmL_p hQ

public theorem elimVar_pure_fast_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl nn : BitVec 32}
    {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhi_ok : (vs2.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evPureFastExpr (hp, v, ()) h0.watch_vec h0.values h0.scratch_buf pl nl nn) m2 := by
  have hm2_4 := ev_sep_lr4.mpr hs2.mem
  dsimp only [evPureFastExpr]
  sym =>
   fsteps_nogrp
   · ftactic =>
      rename_i mOom hmOom
      have hsOom := ev_set_oom hF hs2 hmOom
      exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm hsOom.tmk
        hsOom.nodup (fun _ => hhi_ok) hsOom.refs_mono (Or.inr (Or.inl rfl)) (fun h => by cases h)
        hsOom.gu23 hsOom.mem
   · ftactic =>
      have hel_lt : h0.extend_len.toNat < h0.extend_cap.toNat := by
        have : ¬ h0.extend_cap.toNat ≤ h0.extend_len.toNat := by assumption
        omega
      refine wp_ternary_u32_eq0 nn pl nl _ ?_
      dsimp only
      generalize hpure_def : (if (nn == 0#32) = true then pl else nl) = pure_lit
      have hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat := by
        rw [← hpure_def]; split <;> assumption
      refine wp_ev_pure_load4 hm2_4 _ ?_
      have hm2_4' := ev_sep_lr4.mpr hs2.mem
      clear hm2_4
      refine wp_ternary_u32_load_sc hm2_4' _ ?_
      dsimp only
      let hidx : BitVec 32 := if BitVec.ule 16384#64 h0.scratch_cap then 4133#32 else 1059#32
      have hhidx_eq : hidx.toNat = bveHeapIdx h0 := by
        dsimp only [hidx, bveHeapIdx]
        by_cases h16 : BitVec.ule 16384#64 h0.scratch_cap = true
        · simp [h16, (by simpa [BitVec.ule] using h16 : 16384 ≤ h0.scratch_cap.toNat)]
        · have hnot16 : ¬ 16384 ≤ h0.scratch_cap.toNat := fun hle16 =>
            h16 (by simpa [BitVec.ule] using hle16)
          simp [h16, hnot16]
      have hdw2 := elimVar_dense_watches hs2
      have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hs2.bounds.max_vars_lt
      have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hs2.bounds.cur_vars_le
      have hwv_len2 : vs2.watch_vec.length = 4 * h0.max_vars.toNat :=
        hs2.lens .watch_vec (by decide)
      have hwcap0 := hs2.bounds.wcap_lt
      have hwlen0 := hs2.bounds.wlen_le
      have hm2_p := elimVar_carve_pure hs2
      clear hm2_4'
      sym =>
       fsteps_nogrp
       ftactic =>
        generalize hpoff_def :
          (vs2.watch_vec[2 * pure_lit.toNat]'(by rw [hwv_len2]; omega)).setWidth 64 = poff
        generalize hpsz_def :
          (vs2.watch_vec[2 * pure_lit.toNat + 1]'(by rw [hwv_len2]; omega)).setWidth 64 = psz
        generalize hpend_def : poff + psz = pend
        have hpoff_eq : poff.toNat = watchOff vs2.watch_vec pure_lit.toNat := by
          rw [← hpoff_def]; dsimp only [watchOff]
          rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem (by rw [hwv_len2]; omega),
            Option.getD_some]
        have hpsz_eq : psz.toNat = watchSize vs2.watch_vec pure_lit.toNat := by
          rw [← hpsz_def]; dsimp only [watchSize]
          rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem (by rw [hwv_len2]; omega),
            Option.getD_some]
        have hlay_bd := hdw2.layout.bounds pure_lit.toNat hpure_lt
        have hpend_eq : pend.toNat = poff.toNat + psz.toNat := by
          rw [← hpend_def, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        exact ev_pure_loop_wp hF hRem hDeact hDec hPush hs2 hscap_ge hhidx_eq hhi_ok
          hel_lt hv0 hpure_lt hpoff_eq hpsz_eq hpend_eq hQ

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
