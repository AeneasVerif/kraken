/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Pure-Literal Fast-Path WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarPureFast`)

Zero public `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Eliminate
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib

c0_arr_set_lens!

/-! ## 1. Scalar Update & Ternary Control Shorthands -/

public theorem ev_set_oom {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_oom 1#64).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_oom 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_bve_cnt {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_bve_cnt v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_bve_cnt v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

private theorem ev_set_num_binary {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_num_binary v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_num_binary v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_res_sz {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_res_sz v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_res_sz v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_res_sz_inc {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (huns : (cnfOfClauses F_cur).Unsat)
    (hm' : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_inconsistent 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => huns)
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem wp_ternary_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.imm t, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  fjoin_same fun (x, ()) => x = if b then t else f
  · rename_i x hx; subst hx; exact hk
  · cases b <;> sym => fsteps_nogrp; ftactic => rfl

public theorem wp_ternary_u64_zext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t : BitVec 32) (f : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t.setWidth 64 else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm t, ()) }
            fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m := by
  fjoin_same fun (x, ()) => x = if b then t.setWidth 64 else f
  · rename_i x hx; subst hx; exact hk
  · cases b <;> sym => fsteps_nogrp; ftactic => rfl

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
  fjoin_same fun (x, ()) => x = res
  · rename_i x hx; subst hx; exact hk
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hle16 : 16384 ≤ h.scratch_cap.toNat := by assumption
          have hbt : BitVec.ule 16384#64 h.scratch_cap = true :=
            by simpa [BitVec.ule] using hle16
          simp [res, hbt]
      · ftactic =>
          have hnot16 : ¬ 16384 ≤ h.scratch_cap.toNat := by assumption
          have hbf : BitVec.ule 16384#64 h.scratch_cap = false :=
            Bool.eq_false_iff.mpr fun hbt => hnot16 (by simpa [BitVec.ule] using hbt)
          simp [res, hbf]

/-! ## 2. Clause-Count & Flag/Scratch Updates -/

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
  have _ := hs.mem
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m _ _ ?_)
  refine ⟨h, ArrSet h elimVarArrs vs ⋆ R, by framecalc, fun m' hm' => ?_⟩
  let hD := decClauseCountHdr h hdr
  have hcases : (h.CfgEq hD ∧ hD.cur_vars = h.cur_vars ∧ hD.arena_len = h.arena_len ∧
      hD.wlen = h.wlen ∧ hD.trail_end = h.trail_end ∧ hD.propagated = h.propagated ∧
      hD.cur_level = h.cur_level ∧ hD.dense_mode = h.dense_mode ∧
      hD.inconsistent = h.inconsistent ∧ hD.fuel = h.fuel ∧ hD.min_clr_len = h.min_clr_len ∧
      hD.delayed_len = h.delayed_len ∧ hD.extend_len = h.extend_len ∧ hD.tmp_len = h.tmp_len ∧
      hD.d.cur = h.d.cur ∧ hD.d.val = h.d.val ∧
      hD.first_reducible = h.first_reducible) := by
    dsimp only [hD, decClauseCountHdr]
    split <;> first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | (split <;> split <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl⟩)
  rcases hcases with
    ⟨hcfg, hcv, hal, hwl, hte, hpr, hcl, hdm, hinc, hfu, hmcl, hdel, hel, htl, hdc, hdv, hfr⟩
  have hsc : hD.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : hD.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : hD.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  exact hK hD m'
    (elimVar_set_scalar hF hs hcfg hcv hal hwl hte hpr hcl hdm
      (fun hi => hs.wit.inconsistent_sound (hinc ▸ hi)) (by rw [hfu]; exact Nat.le_refl _)
      hmcl hdel (by rw [hel, hec]; exact hs.cap.extend_len_le)
      (by rw [htl, hmv]; exact hs.cap.tmp_len_le) hdc hdv hfr
      (by rw [← hF hp h hD hcfg] at hm'; framecalc))
    hcv hal hsc hel hec hcfg.symm

public theorem ev_set_fl_elim_c {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hfl : fl'.length = vs.flags.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap,
   arrLensOk_set hs.lens .flags fl' (hfl.trans (hs.lens .flags (by decide))),
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
   by fcarve [.flags]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

public theorem ev_set_scr_hidx {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hscr : scr'.length = vs.scratch_buf.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap,
   arrLensOk_set hs.lens .scratch_buf scr' (hscr.trans (hs.lens .scratch_buf (by decide))),
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23,
   by fcarve [.scratch_buf]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc⟩

private theorem ev_set_ws2 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {ws2' : List (BitVec 32)} (hws2 : ws2'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs { vs with work_stk2 := ws2' } ⋆ F hp h ⋆ R) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with work_stk2 := ws2' } m' :=
  ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk2 ws2' hws2,
   coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
     rfl rfl rfl rfl rfl rfl rfl rfl rfl,
   hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23, hm'⟩

private theorem elimVar_lens_fl_val_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    ∃ R_sub, (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R_sub) m ∧
      ∀ pkF mF, pkF.length = vs.flags.length →
        (Eq (h.At hp) ⋆ array (t := i32) h.flags pkF ⋆
          array (t := i8) h.values vs.values ⋆
          array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R_sub) mF →
        ElimVarInv F F0 F_cur hp h0 vs0 R h (vs.set .flags pkF) mF := by
  have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hm := hs.mem
  rw [arrSet_eq_wsAt h elimVarArrs elimVarArrs_nodup] at hm
  focus_slice [.flags, .values, .scratch_buf] at hm; dsimp only [ArrVals.get] at hm
  refine ⟨_, by framecalc using hm, fun pkF mF hpkF hmF => ?_⟩
  have h1 : (Eq (h.At hp) ⋆ ((array (t := i32) h.flags pkF ⋆
      (array (t := i8) h.values vs.values ⋆
        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          Ws.Rest (arrSetLens h elimVarArrs elimVarArrs_nodup).toStateLens
            vs [.flags, .values, .scratch_buf]))) ⋆ (F hp h ⋆ R))) mF := by framecalc using hmF
  unfocus_slice at h1
  rw [wsAt_eq_arrSet h elimVarArrs elimVarArrs_nodup] at h1
  dsimp only [SetLens.set, id] at h1
  exact ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .flags pkF (hpkF.trans hfl_len),
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense, hs.gu23, by framecalc using h1⟩

private theorem elimVar_lens_scr {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hs1 : ElimVarInv F F0 F_cur hp h0 vs0 R h vs1 m1) :
    ∃ R_sub, (array (t := i32) h.scratch_buf vs1.scratch_buf ⋆ R_sub) m1 ∧
      ∀ pkS mS, pkS.length = vs1.scratch_buf.length →
        (array (t := i32) h.scratch_buf pkS ⋆ R_sub) mS →
        ElimVarInv F F0 F_cur hp h0 vs0 R h (vs1.set .scratch_buf pkS) mS := by
  have hscr_len1 : vs1.scratch_buf.length = h.scratch_cap.toNat :=
    hs1.lens .scratch_buf (by decide)
  have hm1 := hs1.mem
  rw [arrSet_eq_wsAt h elimVarArrs elimVarArrs_nodup] at hm1
  focus_slice .scratch_buf at hm1; dsimp only [ArrVals.get] at hm1
  refine ⟨_, by framecalc using hm1, fun pkS mS hpkS hmS => ?_⟩
  have h1 : (Eq (h.At hp) ⋆ ((array (t := i32) h.scratch_buf pkS ⋆
      Ws.Rest (arrSetLens h elimVarArrs elimVarArrs_nodup).toStateLens vs1 [.scratch_buf]) ⋆
      (F hp h ⋆ R))) mS := by framecalc using hmS
  unfocus_slice at h1
  rw [wsAt_eq_arrSet h elimVarArrs elimVarArrs_nodup] at h1
  dsimp only [SetLens.set, id] at h1
  exact ⟨hs1.frame, hs1.bounds, hs1.cap,
    arrLensOk_set hs1.lens .scratch_buf pkS (hpkS.trans hscr_len1),
    coreWitnessInv_congr hs1.wit rfl rfl rfl rfl rfl rfl hs1.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs1.lm, hs1.tmk, hs1.nodup, hs1.refs_mono, hs1.dense, hs1.gu23, by framecalc using h1⟩

private theorem elimVar_read_wv {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp wv_p : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hpwv : hL.watch_vec = wv_p) (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL) :
    ∃ R_sub, (array (t := i32) wv_p vsL.watch_vec ⋆ R_sub) mL := by
  have hm := hsL.mem
  rw [arrSet_eq_wsAt hL elimVarArrs elimVarArrs_nodup] at hm
  focus_slice .watch_vec at hm; dsimp only [ArrVals.get] at hm; rw [hpwv] at hm
  exact ⟨_, by framecalc using hm⟩

private theorem elimVar_lens_wv_ws2 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp wv_p : BitVec 64} {h0 hR : FullHdr} {vs0 vsR : ArrVals}
    {R : Mem 64 → Prop} {mR : Mem 64}
    (hpwv : hR.watch_vec = wv_p) (hsR : ElimVarInv F F0 F_cur hp h0 vs0 R hR vsR mR) :
    ∃ R_sub, (Eq (hR.At hp) ⋆ array (t := i32) wv_p vsR.watch_vec ⋆
        array (t := i32) hR.work_stk2 vsR.work_stk2 ⋆ R_sub) mR ∧
      ∀ ws2' mD, ws2'.length = 2 * hR.max_vars.toNat →
        (Eq (hR.At hp) ⋆ array (t := i32) wv_p vsR.watch_vec ⋆
          array (t := i32) hR.work_stk2 ws2' ⋆ R_sub) mD →
        ElimVarInv F F0 F_cur hp h0 vs0 R hR { vsR with work_stk2 := ws2' } mD := by
  have hm := hsR.mem
  rw [arrSet_eq_wsAt hR elimVarArrs elimVarArrs_nodup] at hm
  focus_slice [.watch_vec, .work_stk2] at hm; dsimp only [ArrVals.get] at hm; rw [hpwv] at hm
  refine ⟨_, by framecalc using hm, fun ws2' mD hlen hmD => ?_⟩
  rw [← hpwv] at hmD
  have h1 : (Eq (hR.At hp) ⋆ ((array (t := i32) hR.watch_vec vsR.watch_vec ⋆
      (array (t := i32) hR.work_stk2 ws2' ⋆
        Ws.Rest (arrSetLens hR elimVarArrs elimVarArrs_nodup).toStateLens
          vsR [.watch_vec, .work_stk2])) ⋆ (F hp hR ⋆ R))) mD := by framecalc using hmD
  unfocus_slice at h1
  rw [wsAt_eq_arrSet hR elimVarArrs elimVarArrs_nodup] at h1
  dsimp only [SetLens.set, id, ArrVals.set] at h1
  exact ev_set_ws2 hsR hlen (by framecalc using h1)

private theorem elimVar_lens_ws2 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hClr : FullHdr} {vs0 vsClr : ArrVals}
    {R : Mem 64 → Prop} {mClr : Mem 64}
    (hsClr : ElimVarInv F F0 F_cur hp h0 vs0 R hClr vsClr mClr) :
    ∃ R_sub, (Eq (hClr.At hp) ⋆ array (t := i32) hClr.work_stk2 vsClr.work_stk2 ⋆ R_sub) mClr ∧
      ∀ ws2' mO, ws2'.length = 2 * hClr.max_vars.toNat →
        (Eq (hClr.At hp) ⋆ array (t := i32) hClr.work_stk2 ws2' ⋆ R_sub) mO →
        ElimVarInv F F0 F_cur hp h0 vs0 R hClr { vsClr with work_stk2 := ws2' } mO := by
  have hm := hsClr.mem
  rw [arrSet_eq_wsAt hClr elimVarArrs elimVarArrs_nodup] at hm
  focus_slice .work_stk2 at hm; dsimp only [ArrVals.get] at hm
  refine ⟨_, by framecalc using hm, fun ws2' mO hlen hmO => ?_⟩
  have h1 : (Eq (hClr.At hp) ⋆ ((array (t := i32) hClr.work_stk2 ws2' ⋆
      Ws.Rest (arrSetLens hClr elimVarArrs elimVarArrs_nodup).toStateLens vsClr [.work_stk2]) ⋆
      (F hp hClr ⋆ R))) mO := by framecalc using hmO
  unfocus_slice at h1
  rw [wsAt_eq_arrSet hClr elimVarArrs elimVarArrs_nodup] at h1
  dsimp only [SetLens.set, id, ArrVals.set] at h1
  exact ev_set_ws2 hsClr hlen (by framecalc using h1)

/-! ## 3. Sub-Block Expressions Extracted via `c0_subexpr!` -/

c0_subexpr! evPureFastSub from kissat_eliminate_variable_body at
  [to_jnz, jnzF, to_group, body 0, body 0, body 0, body 0, body 0, body 0, body 0,
   to_group, body 0]
private c0_subexpr_slice! evPureFastHeadSlice from evPureFastSub at
  []
  cut [kAfterLit at [to_jnz, jnzF, body 0]]
private c0_subexpr! evPureFastAfterLitSub from evPureFastSub at
  [to_jnz, jnzF, body 0]
private c0_subexpr_slice! evPureFastMidSlice from evPureFastAfterLitSub at
  []
  cut [kAfterHidx at [to_group, body 0]]
private c0_subexpr! evPureFastAfterHidxSub from evPureFastAfterLitSub at
  [to_group, body 0]
private c0_subexpr_slice! evPureFastPreLoopSlice from evPureFastAfterHidxSub at
  []
  cut [kLoop at [to_group]]
private c0_subexpr! evPureLoopSub from evPureFastSub at
  [to_jnz, jnzF, body 0, to_group, body 0, to_group]
private c0_subexpr! evPureLoopIterSub from evPureLoopSub at [body 0]
private c0_subexpr_slice! evPureLoopIterSlice from evPureLoopIterSub at
  []
  cut [kExit at [to_jnz, jnzF], kStep at [to_jnz, jnzT, to_group]]
private c0_subexpr! evPureClearDeactSub from evPureLoopSub at
  [body 0, to_jnz, jnzF]
private c0_subexpr! evPureBinBranchSub from evPureLoopSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr! evPureOccBranchSub from evPureLoopSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
private c0_subexpr! evPureMarkPushSub from evPureBinBranchSub at
  [to_group, entry, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, entry]
private c0_subexpr! evPureOccMarkLoopSub from evPureOccBranchSub at
  [entry, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group]

@[expose] public noncomputable def evPureFastExpr (p : Tup Val [i64, i32])
    (wvec vals scr : BitVec 64) (pl nl nn : BitVec 32) : Expr Val Cont [i64] :=
  evPureFastSub p.fst p.snd.fst scr vals wvec pl nl nn

/-! ## 4. Mark-Push & Clause-Literal Loop Sub-Proofs -/

private theorem ev_pure_mark_push_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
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
        evPureMarkPushSub hp v h.scratch_buf h.values h.flags h.cur_vars hidx ov Js) m := by
  fjoin0! fun m' => ∃ vs' : ArrVals,
    ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' ∧
    vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
    vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
    (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
    (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  · rename_i _ m' vs' hs' har' hval' hwv' hws' hscr_oth hhi'
    exact hK vs' m' hs' har' hval' hwv' hws' hscr_oth hhi'
  · rename_i _ hJ
    have hnoop := hJ m ⟨vs, hs, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hhlen_ok⟩
    have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
    have hval_len : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
      hs.lens .scratch_buf (by decide)
    have hmv := hs.bounds.max_vars_lt
    have hcv := hs.bounds.cur_vars_le
    have hsc := hs.cap.scratch_cap_lt
    have hhidx_lt : hidx.toNat < h.scratch_cap.toNat := by
      rw [hhidx_eq]; unfold bveHeapIdx; split <;> omega
    obtain ⟨R_fvs, hm, hback_fl⟩ := elimVar_lens_fl_val_scr hs
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i mF pkF _ hpkF_len hmF
          have hsF := hback_fl pkF mF hpkF_len (by simpa only [sep_assoc] using hmF)
          clear hm hmF hback_fl R_fvs
          have hhlenF : ((vs.scratch_buf[hidx.toNat]'(by
              rw [hscr_len]; exact hhidx_lt)).setWidth 64).toNat ≤ h.cur_vars.toNat := by
            rw [FC.bv32_setWidth64_toNat]
            rw [← hhidx_eq] at hhlen_ok
            rwa [List.getElem?_eq_getElem (by rw [hscr_len]; exact hhidx_lt),
              Option.getD_some] at hhlen_ok
          refine elimVar_call_heap_push hPush hsF hhlenF ?_
          intro hlen1 vs1 m1 hle1 hs1 har1 hval1 hscr1 hwv1 hws1 _
          have hscr_len1 : vs1.scratch_buf.length = h.scratch_cap.toNat :=
            hs1.lens .scratch_buf (by decide)
          obtain ⟨R_s1, hm1, hback_s1⟩ := elimVar_lens_scr hs1
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mS pkS hpkS_eq hpkS_len hmS
              have hsS := hback_s1 pkS mS hpkS_len hmS
              clear hm1 hmS hback_s1 R_s1
              refine hJ mS ⟨vs1.set .scratch_buf pkS, hsS, har1, hval1, hwv1, hws1,
                fun i _ hne => ?_, ?_⟩
              · dsimp only [ArrVals.set] at hscr1 ⊢
                rw [hpkS_eq, List.getElem?_set_ne (by rw [hhidx_eq]; exact fun e => hne e.symm),
                  hscr1]
              · dsimp only [ArrVals.set]; unfold dimacsBound at hmv
                rw [hpkS_eq, ← hhidx_eq, List.getElem?_set_self (by rw [hscr_len1]; exact hhidx_lt),
                  Option.getD_some, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                exact hle1
      · ftactic => exact hnoop
      · ftactic => exact hnoop
      · ftactic => exact hnoop
      · ftactic => exact hnoop
      · ftactic => exact hnoop

private noncomputable def EvPureOccMarkLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (csz : BitVec 32)
    (h0 h : FullHdr) (vs0 vs : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 32 × ArrVals) → Mem 64 → Prop :=
  fun (jj, vsL) mL =>
    ElimVarInv F F0 F_cur hp h0 vs0 R h vsL mL ∧
    jj.toNat ≤ csz.toNat ∧ vsL.arena = vs.arena ∧ vsL.watch_vec = vs.watch_vec ∧
    vsL.watch_stk = vs.watch_stk ∧
    (vsL.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat

private noncomputable def EvPureStepJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend : BitVec 64) (p_next : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s m' =>
    ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
    s.1.extend_len.toNat < s.1.extend_cap.toNat ∧
    s.1.scratch_cap = h0.scratch_cap ∧
    watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
    watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
    (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
    DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
      s.2.arena s.2.watch_stk pure_lit.toNat p_next (pend.toNat - p_next)

private noncomputable def EvPureWs2JoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hBase hCur : FullHdr) (vs0 vsCur : ArrVals) (R : Mem 64 → Prop) :
    List (BitVec 32) → Mem 64 → Prop :=
  fun ws2' mO =>
    ws2'.length = 2 * hBase.max_vars.toNat ∧
    ElimVarInv F F0 F_cur hp h0 vs0 R hCur { vsCur with work_stk2 := ws2' } mO

private noncomputable def EvPureSentInv (wstk_p poff pend : BitVec 64)
    (wcap : Nat) (wstk0 : List (BitVec 32)) (R_ws : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (k, wstkK) mK =>
    poff.toNat ≤ k.toNat ∧ k.toNat ≤ pend.toNat ∧ wstkK.length = wcap ∧
    (∀ idx < wcap, (idx < poff.toNat ∨ pend.toNat ≤ idx) →
      wstkK[idx]? = wstk0[idx]?) ∧
    (array (t := i32) wstk_p wstkK ⋆ R_ws) mK

private noncomputable def EvPureLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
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

private noncomputable def EvPureNextInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend p : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s m' =>
    pend.toNat - s.1.toNat < pend.toNat - p.toNat ∧
    EvPureLoopInv F F0 F_cur hp pure_lit poff psz pend h0 vs0 R s m'

private theorem ev_pure_occ_mark_loop_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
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
      (evPureOccMarkLoopSub hp v h.scratch_buf h.values h.arena h.flags h.cur_vars hidx cr (Js, ())
        csz) m := by
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
    (fun s => csz.toNat - s.1.toNat)
    (EvPureOccMarkLoopInv F F0 F_cur hp csz h0 h vs0 vs R) ?_ ?_
  · intro _ hInit
    sym =>
      fsteps_nogrp
      ftactic => exact hInit (0#32, vs) m ⟨hs, Nat.zero_le _, rfl, rfl, rfl, hhlen_ok⟩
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
            have _ := hsL.mem; framecalc
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hm_ar
              have hjj1 : (jj + 1#32).toNat = jj.toNat + 1 := by wnf_omega
              refine ev_pure_mark_push_wp hPush hsL hscap_ge hhidx_eq hhiL ?_
              intro vs' m' hs' har' _ hwv' hws' _ hhi'
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hLoop (jj + 1#32, vs') m' (by dsimp only; omega)
                    ⟨hs', by omega, har'.trans harL, hwv'.trans hwvL, hws'.trans hwsL, hhi'⟩
      · ftactic => exact hJ vsL mL hsL harL hwvL hwsL hhiL

/-! ## 5. Pure-Literal Fast-Path Branch & Loop Proofs -/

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
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat)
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
      (evPureBinBranchSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit h0.flags h0.cur_vars
        hidx w0 (p + 1#64) (Js, ())) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have hwlenL := hsL.bounds.wlen_le
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
    (by rw [hcvL]; exact hpure_lt)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
        (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend (p + 1#64).toNat h0 vs0 R) ?_ ?_
      · rintro _ ⟨hR, vsR⟩ mR ⟨hsR, helR, hscR, hoffR, hszR, hhiR, hslR⟩
        rw [Blocks.get_here]; exact hJbin hR vsR mR hsR helR hscR hoffR hszR hhiR hslR
      · intro _ hJstep
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hot_ne : (w0 &&& 0x7FFFFFFF#32) ≠ pure_lit := by assumption
              have hmvL := hsL.bounds.max_vars_lt; unfold dimacsBound at hmvL
              have hcvL_le := hsL.bounds.cur_vars_le
              have hwv_pL : hL.watch_vec = h0.watch_vec :=
                congrArg FullHdrCfg.watch_vec hsL.frame.cfg
              have hwvlL : vsL.watch_vec.length = 4 * hL.max_vars.toNat :=
                hsL.lens .watch_vec (by decide)
              obtain ⟨R_wv0, hmW0⟩ := elimVar_read_wv hwv_pL hsL
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hmW0 R_wv0
                  refine elimVar_call_remove_bin hRem hsL hot_ne
                    (by rw [hcvL]; exact hpure_lt) ?_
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
                  let hR := hL.set_wusable wu'
                  have hws2_R : vsR.work_stk2.length = 2 * hL.max_vars.toNat :=
                    hsR.lens .work_stk2 (by decide)
                  have hwvlR : vsR.watch_vec.length = 4 * hL.max_vars.toNat :=
                    hsR.lens .watch_vec (by decide)
                  refine wp_join_state0 (α := List (BitVec 32))
                    (EvPureWs2JoinInv F F0 F_cur hp h0 hL hR vs0 vsR R)
                    (fun _ ws2' mO ⟨_, hsO⟩ => ?_)
                    (fun _ hJocc => ?_)
                  · rw [Blocks.get_here]
                    let vsO := { vsR with work_stk2 := ws2' }
                    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                      (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend
                        (p + 1#64).toNat h0 vs0 R) ?_ ?_
                    · rintro _ ⟨hM, vsM⟩ mM ⟨hsM, helM, hscM, hoffM, hszM, hhiM, hslM⟩
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hfl_M : hM.flags = h0.flags :=
                            congrArg FullHdrCfg.flags hsM.frame.cfg
                          have hval_M : hM.values = h0.values :=
                            congrArg FullHdrCfg.values hsM.frame.cfg
                          have hscr_M : hM.scratch_buf = h0.scratch_buf :=
                            congrArg FullHdrCfg.scratch_buf hsM.frame.cfg
                          have hcv_M : hM.cur_vars = h0.cur_vars := hsM.frame.cur_vars
                          have hhidxM : hidx.toNat = bveHeapIdx hM := by
                            rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hscM]
                          rw [← hfl_M, ← hval_M, ← hscr_M, ← hcv_M]
                          refine ev_pure_mark_push_wp hPush hsM (by rw [hscM]; exact hscap_ge)
                            hhidxM hhiM ?_
                          intro vsN mN hsN harN _ hwvN hwsN _ hhiN
                          exact hJstep (hM, vsN) mN
                            ⟨hsN, helM, hscM, by rw [hwvN]; exact hoffM,
                             by rw [hwvN]; exact hszM, hhiN, by rw [harN, hwsN]; exact hslM⟩
                    · intro _ hJnb
                      have hmO4 := ev_sep_lr4.mpr hsO.mem
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i mNb hmNb
                            exact hJnb (hR.set_num_binary (hR.num_binary - 1#64), vsO) mNb
                              ⟨ev_set_num_binary hF hsO hmNb, helL, hscL, hoffR.trans hoffL,
                               hszR.trans hszL, by rw [hscrR]; exact hhiL, htailR⟩
                        · ftactic =>
                            exact hJnb (hR, vsO) mO
                              ⟨hsO, helL, hscL, hoffR.trans hoffL, hszR.trans hszL,
                               by rw [hscrR]; exact hhiL, htailR⟩
                  · obtain ⟨R_occ, hmO, hback_occ⟩ :=
                      elimVar_lens_wv_ws2 (show hR.watch_vec = h0.watch_vec from hwv_pL) hsR
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_state0 (α := List (BitVec 32))
                            (EvPureWs2JoinInv F F0 F_cur hp h0 hL hR vs0 vsR R)
                            (fun _ ws2' mO hinv => by
                              rw [Blocks.get_here]; exact hJocc ws2' mO hinv)
                            (fun _ hJdec => ?_)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i mD ws2' _ hpk_l hmD
                                exact hJdec ws2' mD ⟨hpk_l.trans hws2_R,
                                  hback_occ ws2' mD (hpk_l.trans hws2_R)
                                    (by simpa only [sep_assoc] using hmD)⟩
                            · ftactic => exact hJdec vsR.work_stk2 mR ⟨hws2_R, hsR⟩
                      · ftactic => exact hJocc vsR.work_stk2 mR ⟨hws2_R, hsR⟩
                      · ftactic => exact hJocc vsR.work_stk2 mR ⟨hws2_R, hsR⟩
          · ftactic =>
              exact hJstep (hL, vsL) mL
                ⟨hsL, helL, hscL, hoffL, hszL, hhiL, by rw [hp1_nat, hpend_rem]; exact htail⟩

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
      have hlb := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
        (by rw [hsL.frame.cur_vars]; exact hpure_lt)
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
      (evPureOccBranchSub hp v h0.scratch_buf h0.values h0.arena h0.watch_stk h0.flags h0.cur_vars
        hidx pend (p + 1#64) (Js, ())) mL := by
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
  refine wp_join_state (ts := [i64]) (α := FullHdr × ArrVals) (fun _ => ((p + 1#64) + 1#64, ()))
    (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend
      ((p + 1#64) + 1#64).toNat h0 vs0 R) ?_ ?_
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
            (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend
              ((p + 1#64) + 1#64).toNat h0 vs0 R) ?_ ?_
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
                  have hcrD : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat :=
                    halD.symm ▸ hcr_ref
                  rw [har_pD, hwv_pD, hws_pD] at hmD_p
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i mA pkA hpkA_eq _ hmA mG hmG
                      clear hmA; cases hpkA_eq
                      rw [← har_pD, ← hwv_pD, ← hws_pD] at hmG
                      simp only [hcr_eq] at hmG ⊢
                      let arG := vsL.arena.set cr.toNat
                        (vsL.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)
                      let ag' := (hD.arena_garbage + 3#64) +
                        (vsL.arena[cr.toNat + 2]'(by rw [harlD]; omega)).setWidth 64
                      let hG := hD.set_arena_garbage ag'
                      have hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG
                          { vsL with arena := arG } mG :=
                        elimVar_mark_garb hF hsD hcrD (by rw [← hhdr_eq]; exact hmG)
                      have hmark_refs :=
                        (arenaClausesInv_markGarb (by rw [harlD]; exact halD_le)
                          hsD.wit.arena hcrD).1
                      dsimp only [arenaHdr] at hmark_refs
                      have hcr_G : cr.toNat ∈ arenaClauseRefs arG hG.arena_len.toNat := by
                        dsimp only [arG, hG, FullHdr.set_arena_garbage]
                        rw [hmark_refs]; exact hcrD
                      have hcsz_G : vsL.arena[cr.toNat + 2]'(by rw [harlD]; omega) =
                          arG[cr.toNat + 2]?.getD 0#32 := by
                        dsimp only [arG]
                        rw [List.getElem?_set_ne (by omega),
                          List.getElem?_eq_getElem (by rw [harlD]; omega), Option.getD_some]
                      have hsc_G : hG.scratch_cap = h0.scratch_cap := hscD.trans hscL
                      have hhiG : (vsL.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤
                          hG.cur_vars.toNat := by
                        change _ ≤ hD.cur_vars.toNat
                        rw [hcvD]; dsimp only [bveHeapIdx]; rw [hsc_G, ← hscL]; exact hhiL
                      have hhidx_G : hidx.toNat = bveHeapIdx hG := by
                        rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hsc_G]
                      have hcv_G : hG.cur_vars = h0.cur_vars := hcvD.trans hcvL
                      rw [show h0.arena = hG.arena from har_pD.symm,
                          show h0.flags = hG.flags from hfl_pD.symm,
                          show h0.values = hG.values from hval_pD.symm,
                          show h0.scratch_buf = hG.scratch_buf from hscr_pD.symm,
                          ← hcv_G]
                      refine ev_pure_occ_mark_loop_wp hPush hsG hcr_G hcsz_G
                        (by rw [hsc_G]; exact hscap_ge) hhidx_G hhiG ?_
                      intro vs' m' hs' har' hwv' hws' hhi'
                      have htailG : DenseWatchSliceOk F_cur hG.cur_vars.toNat hG.arena_len.toNat
                          vs'.arena vs'.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
                          (pend.toNat - ((p + 1#64) + 1#64).toNat) := by
                        change DenseWatchSliceOk F_cur hD.cur_vars.toNat hD.arena_len.toNat
                          _ _ _ _ _
                        rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega,
                          hcvD, halD, har', hws']
                        dsimp only [arG]
                        have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
                          rw [CNF.entails_def]; exact fun _ h => h
                        exact denseWatchSliceOk_mono hent (Nat.le_refl _)
                          (fun r hr => by rw [halD] at hmark_refs; exact hmark_refs ▸ hr)
                          (fun _ _ => rfl) htail
                      exact hJg (hG, vs') m'
                        ⟨hs', by change hD.extend_len.toNat < hD.extend_cap.toNat
                                 rw [helD, hecD]; exact helL,
                         hsc_G, by rw [hwv']; exact hoffL, by rw [hwv']; exact hszL,
                         hhi', htailG⟩
              · ftactic =>
                  exact hJg (hL, vsL) mL
                    ⟨hsL, helL, hscL, hoffL, hszL, hhiL,
                     by rw [hp2_nat, show pend.toNat - (p.toNat + 2) = rem by omega]; exact htail⟩

private theorem ev_pure_clear_occ_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {pure_lit : BitVec 32}
    {h0 hClr : FullHdr} {vs0 vsClr : ArrVals} {R : Mem 64 → Prop} {mClr : Mem 64}
    {Q : Post [i64]} {X : XPost} {J0 : Cont []}
    (hsClr : ElimVarInv F F0 F_cur hp h0 vs0 R hClr vsClr mClr)
    (hpure_lt : pure_lit.toNat < 2 * hClr.cur_vars.toNat)
    (hJ0 : ∀ ws2' mO, ws2'.length = 2 * hClr.max_vars.toNat ∧
      ElimVarInv F F0 F_cur hp h0 vs0 R hClr { vsClr with work_stk2 := ws2' } mO →
      J0 () mO) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ())) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
         (Arg.var ld, Arg.imm 1, ())) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 856, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pure_lit, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
          Expr.store (Arg.imm (t := i32) 0) (Arg.var p.fst) (Expr.jump (rs := [i64]) J0 ()))
         (Expr.jump (rs := [i64]) J0 ())) mClr := by
  have hmv := hsClr.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hsClr.bounds.cur_vars_le
  have hws2_l : vsClr.work_stk2.length = 2 * hClr.max_vars.toNat :=
    hsClr.lens .work_stk2 (by decide)
  obtain ⟨R_ws2, hmO, hback_ws2⟩ := elimVar_lens_ws2 hsClr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mO ws2' _ hpk_l hmO'
        exact hJ0 ws2' mO ⟨hpk_l.trans hws2_l,
          hback_ws2 ws2' mO (hpk_l.trans hws2_l) (by simpa only [sep_assoc] using hmO')⟩
    · ftactic => exact hJ0 vsClr.work_stk2 mClr ⟨hws2_l, hsClr⟩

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
    wp Γ Q X (evPureClearDeactSub hp v h0.watch_vec pure_lit h0.watch_stk poff psz pend) mL := by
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
  generalize hR_ws : (Eq (hL.At hp) ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R))) = R_ws
  have hmL_ws : (array (t := i32) h0.watch_stk vsL.watch_stk ⋆ R_ws) mL := by
    rw [← hR_ws]; framecalc using hmL_p
  clear hmL_p
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat)
    (EvPureSentInv h0.watch_stk poff pend hL.wcap.toNat vsL.watch_stk R_ws) ?_ ?_
  · intro _ hKinit
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hKinit (poff, vsL.watch_stk) mL
          ⟨Nat.le_refl _, hpo_le, hwslL, fun _ _ _ => rfl, hmL_ws⟩
  · rintro _ ⟨k, wstkK⟩ mK ⟨hk_lo, hk_hi, hkl, hothK, hmK_ws⟩ hKloop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i mK' pk hpk_eq hpk_len hmK'
          have hk_lt : k.toNat < pend.toNat := by assumption
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := by wnf_omega
          refine hKloop (k + 1#64, pk) mK' (by dsimp only; omega)
            ⟨by omega, by omega, hpk_len.trans hkl, fun idx hidx hor => ?_, hmK'⟩
          rw [hpk_eq, List.getElem?_set_ne (by omega)]; exact hothK idx hidx hor
      · ftactic =>
          rw [← hR_ws] at hmK_ws
          have hmK : (Eq (hL.At hp) ⋆ (array (t := i32) h0.arena vsL.arena ⋆
              (array (t := i32) h0.watch_vec vsL.watch_vec ⋆
                (array (t := i32) h0.watch_stk wstkK ⋆
                  (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R)))))) mK := by
            framecalc using hmK_ws
          clear hmK_ws hmL_ws
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i mW pkW hpkW_eq _ hmW mClr hmClr
              rw [hpkW_eq, ← har_pL, ← hwv_pL, ← hws_pL] at hmClr
              have hsClr := elimVar_clear_pure_watches hF hsL
                (by rw [hcvL]; exact hpure_lt) hkl
                (fun idx hidx hor => hothK idx hidx (by rw [hoffL, hszL] at hor; omega)) hmClr
              let hClr := hL.set_wusable (hL.wusable + psz)
              let vsClr := { vsL with watch_vec := vsL.watch_vec.set (2 * pure_lit.toNat + 1) 0#32,
                                      watch_stk := wstkK }
              clear hmK hmW hmClr
              refine wp_join_state0 (α := List (BitVec 32))
                (EvPureWs2JoinInv F F0 F_cur hp h0 hL hClr vs0 vsClr R)
                (fun _ ws2' mO ⟨_, hsClr2⟩ => ?_)
                (fun _ hJocc => ?_)
              · rw [Blocks.get_here]
                have hmExt := elimVar_carve_ext hsClr2
                dsimp only at hmExt
                have hex_len : vsClr.extend_stk.length = hClr.extend_cap.toNat :=
                  hsClr2.lens .extend_stk (by decide)
                have hec_lt : hClr.extend_cap.toNat < dimacsBound := hsClr2.cap.extend_cap_lt
                have helL' : hClr.extend_len.toNat < hClr.extend_cap.toNat := helL
                unfold dimacsBound at hec_lt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i mE pkE _ hpkE_len hmE mExt hmExt'
                    have hel1 : (hClr.extend_len + 1#64).toNat = hClr.extend_len.toNat + 1 := by
                      wnf_omega
                    have hsExt := elimVar_update_ext hF hsClr2 (hpkE_len.trans hex_len)
                      (by omega : (hClr.extend_len + 1#64).toNat ≤ hClr.extend_cap.toNat) hmExt'
                    refine elimVar_call_deactivate hDeact hsExt
                      (by rw [hsExt.frame.cur_vars]; exact hv0) ?_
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
              · exact ev_pure_clear_occ_wp hsClr
                  (by change pure_lit.toNat < 2 * hL.cur_vars.toNat; rw [hcvL]; exact hpure_lt)
                  hJocc

private theorem ev_pure_loop_iter_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wstk_p pend p : BitVec 64} {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop} {mL : Mem 64}
    {kExit : Expr Val Cont [i64]} {kStep : BitVec 32 → BitVec 64 → Expr Val Cont [i64]}
    (hpend_ws : pend.toNat ≤ wstk.length)
    (hm_ws : (array (t := i32) wstk_p wstk ⋆ R_ws) mL)
    (hExit : ¬p.toNat < pend.toNat → wp Γ Q X kExit mL)
    (hStep : ∀ (_hp_lt : p.toNat < pend.toNat) (hp_ws : p.toNat < wstk.length),
      wp Γ Q X (kStep (wstk[p.toNat]'hp_ws) (p + 1#64)) mL) :
    wp Γ Q X (evPureLoopIterSlice wstk_p pend p kExit kStep) mL := by
  unfold evPureLoopIterSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hp_lt : p.toNat < pend.toNat := by assumption
        exact hStep hp_lt (by omega)
    · ftactic => exact hExit (by assumption)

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
      (evPureLoopSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit h0.arena h0.watch_stk
        h0.flags h0.cur_vars hidx poff psz pend) m2 := by
  have hdw2 := elimVar_dense_watches hs2
  have hmv0 := hs2.bounds.max_vars_lt
  have hcv0 := hs2.bounds.cur_vars_le
  have hwcap0 := hs2.bounds.wcap_lt
  have hwlen0 := hs2.bounds.wlen_le
  have hlay_bd := hdw2.layout.bounds pure_lit.toNat hpure_lt
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat)
    (EvPureLoopInv F F0 F_cur hp pure_lit poff psz pend h0 vs0 R) ?_ ?_
  · intro _ hInit
    have hslice0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
        vs2.arena vs2.watch_stk pure_lit.toNat poff.toNat (pend.toNat - poff.toNat) := by
      rw [show pend.toNat - poff.toNat = watchSize vs2.watch_vec pure_lit.toNat by omega, hpoff_eq]
      exact hdw2.slices pure_lit.toNat hpure_lt
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hInit (poff, h0, vs2) m2
          ⟨hs2, Nat.le_refl _, by omega, hel_lt, rfl, hpoff_eq.symm, hpsz_eq.symm,
           hhi_ok, hslice0⟩
  · rintro Jloop ⟨p, hL, vsL⟩ mL
      ⟨hsL, hpo_le, hp_le, helL, hscL, hoffL, hszL, hhiL, hsliceL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
    have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
    have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
    have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
    have hmL_p := elimVar_carve_pure hsL
    rw [har_pL, hwv_pL, hws_pL] at hmL_p
    have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
    have hwcapL := hsL.bounds.wcap_lt; have hwlenL := hsL.bounds.wlen_le
    have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat
      (by rw [hcvL]; exact hpure_lt)
    have hpend_ws : pend.toNat ≤ vsL.watch_stk.length := by rw [hwslL]; omega
    have hmL_ws : (array (t := i32) h0.watch_stk vsL.watch_stk ⋆
        (Eq (hL.At hp) ⋆ array (t := i32) h0.arena vsL.arena ⋆
          array (t := i32) h0.watch_vec vsL.watch_vec ⋆
          (ArrSet hL (elimVarArrs.filter (· ∉ evPureArrs)) vsL ⋆ (F hp hL ⋆ R)))) mL := by
      framecalc using hmL_p
    change wp Γ Q X (evPureLoopIterSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit
      h0.arena h0.watch_stk h0.flags h0.cur_vars hidx poff psz pend (Jloop, ()) p) mL
    fsplit_wp (ev_pure_loop_iter_slice_wp hpend_ws hmL_ws ?_ ?_)
    · intro hp_ge
      clear hmL_ws
      exact ev_pure_clear_deact_wp hF hDeact hsL hv0 hpure_lt (by omega) hpend_eq
        hoffL hszL helL hhiL hmL_p hQ
    · intro hp_lt hp_ws
      clear hmL_ws
      have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := by wnf_omega
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
        (fun s => (s.1, ()))
        (EvPureNextInv F F0 F_cur hp pure_lit poff psz pend p h0 vs0 R) ?_ ?_
      · rintro _ s m' ⟨hlt, hinv⟩
        rw [Blocks.get_here]; dsimp only; exact hLoop s m' hlt hinv
      · intro _ hJstep
        generalize hrem_eq : pend.toNat - p.toNat = rem_tot at hsliceL
        cases hsliceL with
        | empty => omega
        | @bin _ rem w0 hw0_get hbin_ne _ hot_lt _ htail =>
          have hw0_eq : vsL.watch_stk[p.toNat]'hp_ws = w0 := by
            have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
            rw [List.getElem?_eq_getElem hp_ws] at h1
            exact Option.some.inj h1
          simp only [hw0_eq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ev_pure_bin_branch_wp (w0 := w0) hF hRem hPush hsL hscap_ge hhidx_eq
                  hscL hhiL helL hpure_lt hoffL hszL hpo_le hpend_eq hp_lt (by omega) hp1_nat
                  (by rw [← hcvL]; exact hot_lt) htail ?_
                intro hR vsR mR hsR helR hscR hoffR hszR hhiR hslR
                exact hJstep (p + 1#64, hR, vsR) mR
                  ⟨by dsimp only; omega, hsR, by omega, by omega, helR, hscR, hoffR, hszR,
                   hhiR, hslR⟩
        | @occ _ rem w0 cr hw0_get hcr_get hbin0 _ _ hcr_ref htail =>
          have hw0_eq : vsL.watch_stk[p.toNat]'hp_ws = w0 := by
            have h1 : vsL.watch_stk[p.toNat]? = some w0 := hw0_get
            rw [List.getElem?_eq_getElem hp_ws] at h1
            exact Option.some.inj h1
          have hcr_eq : vsL.watch_stk[p.toNat + 1]'(by rw [hwslL]; omega) = cr := by
            have h1 : vsL.watch_stk[p.toNat + 1]? = some cr := hcr_get
            rw [List.getElem?_eq_getElem (by rw [hwslL]; omega)] at h1
            exact Option.some.inj h1
          have hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2 := by wnf_omega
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

private theorem ev_pure_fast_head_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {pl nl nn : BitVec 32} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m2 : Mem 64}
    {kAfterLit : BitVec 32 → Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m2)
    (hOom : ∀ mOom, (Eq ((h0.set_oom 1#64).At hp) ⋆ R_hdr) mOom → Q (2#64, ()) mOom)
    (hOk : h0.extend_len.toNat < h0.extend_cap.toNat →
      ∀ pure_lit, pure_lit = (if nn == 0#32 then pl else nl) →
        wp Γ Q X (kAfterLit pure_lit) m2) :
    wp Γ Q X (evPureFastHeadSlice hp pl nl nn kAfterLit) m2 := by
  unfold evPureFastHeadSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mOom hmOom
        exact hmOom
    · ftactic =>
        have hel_lt : h0.extend_len.toNat < h0.extend_cap.toNat := by
          have : ¬ h0.extend_cap.toNat ≤ h0.extend_len.toNat := by assumption
          omega
        fjoin_same fun (pure_lit, ()) => pure_lit = if nn == 0#32 then pl else nl
        · rename_i pure_lit hpure_eq
          exact hOk hel_lt pure_lit hpure_eq
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hnn0 : nn = 0#32 := by assumption
                simp [hnn0]
            · ftactic =>
                have hne : nn ≠ 0#32 := by assumption
                simp [beq_eq_false_iff_ne.mpr hne]

private theorem ev_pure_fast_mid_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m2 : Mem 64}
    {kAfterHidx : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 →
      Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m2)
    (hk : ∀ hidx : BitVec 32, hidx.toNat = bveHeapIdx h0 →
      wp Γ Q X (kAfterHidx h0.arena h0.watch_stk h0.flags h0.cur_vars hidx) m2) :
    wp Γ Q X (evPureFastMidSlice hp kAfterHidx) m2 := by
  unfold evPureFastMidSlice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_ternary_u32_load_sc hm _ ?_
      dsimp only
      let hidx : BitVec 32 := if BitVec.ule 16384#64 h0.scratch_cap then 4133#32 else 1059#32
      have hhidx_eq : hidx.toNat = bveHeapIdx h0 := by
        dsimp only [hidx, bveHeapIdx]
        by_cases h16 : BitVec.ule 16384#64 h0.scratch_cap = true
        · simp [h16, (by simpa [BitVec.ule] using h16 : 16384 ≤ h0.scratch_cap.toNat)]
        · have hnot16 : ¬ 16384 ≤ h0.scratch_cap.toNat := fun hle16 =>
            h16 (by simpa [BitVec.ule] using hle16)
          simp [h16, hnot16]
      exact hk hidx hhidx_eq

private theorem ev_pure_fast_pre_loop_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wvec_p : BitVec 64} {pure_lit : BitVec 32} {wvec : List (BitVec 32)}
    {R_wv : Mem 64 → Prop} {m2 : Mem 64}
    {kLoop : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (h2_lt : 2 * pure_lit.toNat + 1 < wvec.length)
    (hwcap_ok : watchOff wvec pure_lit.toNat + watchSize wvec pure_lit.toNat < 2 ^ 64)
    (hm_wv : (array (t := i32) wvec_p wvec ⋆ R_wv) m2)
    (hk : ∀ poff psz pend : BitVec 64,
      poff.toNat = watchOff wvec pure_lit.toNat →
      psz.toNat = watchSize wvec pure_lit.toNat →
      pend.toNat = poff.toNat + psz.toNat →
      wp Γ Q X (kLoop poff psz pend) m2) :
    wp Γ Q X (evPureFastPreLoopSlice wvec_p pure_lit kLoop) m2 := by
  unfold evPureFastPreLoopSlice
  have hshl_ok : 2 * pure_lit.toNat + 1 < 2 ^ 33 := by have := pure_lit.isLt; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      have hpoff :
          ((wvec[2 * pure_lit.toNat]'(by omega)).setWidth 64).toNat =
            watchOff wvec pure_lit.toNat := by
        dsimp only [watchOff]
        rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hpsz :
          ((wvec[2 * pure_lit.toNat + 1]'h2_lt).setWidth 64).toNat =
            watchSize wvec pure_lit.toNat := by
        dsimp only [watchSize]
        rw [FC.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2_lt, Option.getD_some]
      refine hk _ _ _ hpoff hpsz ?_
      rw [BitVec.toNat_add, hpoff, hpsz, Nat.mod_eq_of_lt hwcap_ok]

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
  dsimp only [evPureFastExpr]
  have hm2_4 := ev_sep_lr4.mpr hs2.mem
  fsplit_wp (ev_pure_fast_head_slice_wp hm2_4 ?_ ?_)
  · intro mOom hmOom
    have hsOom := ev_set_oom hF hs2 hmOom
    exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm hsOom.tmk
      hsOom.nodup (fun _ => hhi_ok) hsOom.refs_mono (Or.inr (Or.inl rfl)) (fun h => by cases h)
      hsOom.gu23 hsOom.mem
  · intro hel_lt pure_lit hpure_eq
    have hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat := by
      rw [hpure_eq]; split <;> assumption
    change wp Γ Q X
      (evPureFastAfterLitSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit) m2
    fsplit_wp (ev_pure_fast_mid_slice_wp hm2_4 ?_)
    intro hidx hhidx_eq
    clear hm2_4
    have hdw2 := elimVar_dense_watches hs2
    have hmv0 := hs2.bounds.max_vars_lt; unfold dimacsBound at hmv0
    have hcv0 := hs2.bounds.cur_vars_le
    have hwcap0 := hs2.bounds.wcap_lt; unfold dimacsBound at hwcap0
    have hwlen0 := hs2.bounds.wlen_le
    have hwv_len2 : vs2.watch_vec.length = 4 * h0.max_vars.toNat :=
      hs2.lens .watch_vec (by decide)
    have hlay_bd := hdw2.layout.bounds pure_lit.toNat hpure_lt
    obtain ⟨R_wv2, hm2_wv⟩ := elimVar_read_wv rfl hs2
    change wp Γ Q X (evPureFastAfterHidxSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit
      h0.arena h0.watch_stk h0.flags h0.cur_vars hidx) m2
    have h2_lt : 2 * pure_lit.toNat + 1 < vs2.watch_vec.length := by omega
    have hwcap_ok : watchOff vs2.watch_vec pure_lit.toNat +
        watchSize vs2.watch_vec pure_lit.toNat < 2 ^ 64 := by omega
    fsplit_wp (ev_pure_fast_pre_loop_slice_wp h2_lt hwcap_ok hm2_wv ?_)
    intro poff psz pend hpoff_eq hpsz_eq hpend_eq
    clear hm2_wv R_wv2
    exact ev_pure_loop_wp hF hRem hDeact hDec hPush hs2 hscap_ge hhidx_eq hhi_ok
      hel_lt hv0 hpure_lt hpoff_eq hpsz_eq hpend_eq hQ

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
