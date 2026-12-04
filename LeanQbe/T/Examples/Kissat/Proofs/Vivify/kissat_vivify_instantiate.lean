/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_instantiate` (`Proofs.Vivify.kissat_vivify_instantiate`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Decide

/-! ## 1. Memory Views -/

/-- Footprint rest outside `tmp_lits`, `values`, `level`, `reason`. -/
public abbrev instRest4 : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits, .values, .level, .reason])

private theorem inst_sub4 (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.tmp_lits, .values, .level, .reason] vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

public theorem inst_view4 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest4 vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .values, .level, .reason] (by decide)
    vivFullArrs_nodup (by decide), inst_sub4] at hm
  framecalc using hm

public theorem inst_fold4 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest4 vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .values, .level, .reason] (by decide)
    vivFullArrs_nodup (by decide), inst_sub4]
  framecalc using hm

/-- Footprint rest outside `tmp_lits`, `work_stk2`. -/
public abbrev instRest2 : List ArrayFieldTag :=
  vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits, .work_stk2])

private theorem inst_sub2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.tmp_lits, .work_stk2] vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, sep_emp]

public theorem inst_view2 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest2 vs ⋆ R)) m := by
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .work_stk2] (by decide)
    vivFullArrs_nodup (by decide), inst_sub2] at hm
  framecalc using hm

public theorem inst_fold2 {hp : BitVec 64} {hA h : FullHdr} {vs : ArrVals}
    {e : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {ws : List (BitVec 32)}
    (hm : (Eq (hA.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.work_stk2 ws ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h instRest2 vs ⋆ R)) m) :
    (Eq (hA.At hp) ⋆ array64 (hp - 2304#64) e ⋆
      ArrSet h vivFullArrs { vs with work_stk2 := ws } ⋆ R) m := by
  have hrest : ArrSet h instRest2 vs = ArrSet h instRest2 { vs with work_stk2 := ws } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [instRest2, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hrest] at hm
  rw [ArrSet.carve [ArrayFieldTag.tmp_lits, .work_stk2] (by decide)
    vivFullArrs_nodup (by decide), inst_sub2]
  framecalc using hm

/-- Conflict-header reset (`confl_type := a`, `confl_ref := b`) keeps the relation. -/
public theorem viv_rel_confl_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {a b : BitVec 64}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) :
    VivRel F0 F_cur hp h0 vs0 e0 ((h.set_confl_type a).set_confl_ref b) vs e :=
  r.hdr (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    (by cases h; rfl)

/-- A `work_stk2` update of the same length keeps the relation. -/
public theorem viv_rel_ws2 {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {ws : List (BitVec 32)}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hl : ws.length = vs.work_stk2.length) :
    VivRel F0 F_cur hp h0 vs0 e0 h { vs with work_stk2 := ws } e := by
  have r1 : VivRel F0 F_cur hp h vs e h { vs with work_stk2 := ws } e :=
    ⟨FullHdr.CfgEq.refl h, r.m6, vivM6Rel_refl e, r.bounds, r.cap,
      fun a ha => by
        cases a <;> first | exact hl.trans (r.lens .work_stk2 ha) | exact r.lens _ ha,
      viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      r.nodup, r.lm, r.mrk, r.dm, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl,
      fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩),
      rfl, rfl, fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl⟩
  exact r.trans r1

/-- The decision literal stays true with no reason through `kissat_propagate_ignore`. -/
public theorem inst_lit_after_prop {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {hA h3 : FullHdr} {eA e3 : List (BitVec 64)} {vA vs3 : ArrVals} {pr : BitVec 64}
    {lit : BitVec 32} (hvp : VivPropPost F0 F_cur hp hA h3 eA e3 vA vs3 pr)
    (hlt : lit.toNat < 2 * hA.cur_vars.toNat) {i : Nat} (hi : i < hA.trail_end.toNat)
    (htr : vA.trail[i]? = some lit)
    (hrs : vA.reason[lit.toNat / 2]? = some 0xFFFFFFFF#32) :
    vs3.values[lit.toNat]?.getD 0#8 = 1#8 ∧
      vs3.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
  have htr3 : vs3.trail[i]? = some lit := (hvp.trail_pres i hi).trans htr
  have hcv : h3.cur_vars = hA.cur_vars := hvp.hdr.cur_vars
  have hte := hvp.trail_end_ge
  refine ⟨(hvp.core.vals_true_iff lit.toNat (by rw [hcv]; exact hlt)).mpr
    ⟨i, by omega, by rw [htr3]; rfl⟩, ?_⟩
  have hr := hvp.reason_pres i hi
  rw [htr, Option.getD_some, hrs] at hr
  rw [hr]; rfl

/-! ## 2. Copy Loop `out[k] := tmp[k]` for `k < nsz` -/

/-- Copy loop followed by the exit continuation `K`. -/
public abbrev instCopyExpr (pws ptmp : Val i64) (nsz : Val i32) (K : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var p.fst, Arg.var nsz, ()) fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p2 =>
       dfv (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 4, ()) fun p3 =>
       dfv (OpCode.add i64) (Arg.var pws, Arg.var p3.fst, ()) fun p4 =>
       dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p5 =>
       dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
       dfv (OpCode.add i64) (Arg.var ptmp, Arg.var p6.fst, ()) fun p7 =>
       Expr.load i32 (Arg.var p7.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p4.fst)
         (dfv (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()) fun p8 =>
          Expr.jump Js.fst (Arg.var p8.fst, ())))
      K) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem inst_copy_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp : BitVec 64}
    {hd : FullHdr} {pws ptmp : BitVec 64} {tmp ws : List (BitVec 32)} {F : Mem 64 → Prop}
    {nsz : Val i32} {K : Expr Val Cont [i64]} {m : Mem 64}
    (hn : nsz.toNat ≤ tmp.length) (hnw : nsz.toNat ≤ ws.length)
    (hm : (Eq (hd.At hp) ⋆ array (t := i32) ptmp tmp ⋆ array (t := i32) pws ws ⋆ F) m)
    (hK : ∀ (ws' : List (BitVec 32)) (m' : Mem 64), ws'.length = ws.length →
      (∀ j < nsz.toNat, ws'[j]? = tmp[j]?) →
      (Eq (hd.At hp) ⋆ array (t := i32) ptmp tmp ⋆ array (t := i32) pws ws' ⋆ F) m' →
      wp Γ Q X K m') :
    wp Γ Q X (instCopyExpr pws ptmp nsz K) m := by
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mo => ∃ ws' : List (BitVec 32), k.toNat ≤ nsz.toNat ∧
      ws'.length = ws.length ∧ (∀ j < k.toNat, ws'[j]? = tmp[j]?) ∧
      (Eq (hd.At hp) ⋆ array (t := i32) ptmp tmp ⋆ array (t := i32) pws ws' ⋆ F) mo)
    (fun (k, ()) _ => nsz.toNat - k.toNat) (fun Js hJs => ?_) (fun Js a mo hinv hrec => ?_)
  · exact hJs (0#32, ()) m ⟨ws, Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      hm⟩
  · obtain ⟨k, ⟨⟩⟩ := a
    obtain ⟨ws', hk, hl, hpre, hmo⟩ := hinv
    rw [Blocks.get_here]
    dsimp only [dfv]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc : k.toNat < nsz.toNat := by assumption
          have hk1 : (k + (1 : BitVec 32)).toNat = k.toNat + 1 := by bv_omega
          simp only [hk1]; omega
      · ftactic =>
          have hc : k.toNat < nsz.toNat := by assumption
          have hk1 : (k + (1 : BitVec 32)).toNat = k.toNat + 1 := by bv_omega
          refine ⟨ws'.set k.toNat (tmp[k.toNat]'(by omega)), by simp only [hk1]; omega,
            by simp [hl], fun j hj => ?_, by framecalc⟩
          simp only [hk1] at hj
          rcases (by omega : j < k.toNat ∨ j = k.toNat) with hj' | rfl
          · rw [List.getElem?_set_ne (by omega)]; exact hpre j hj'
          · rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
      · ftactic =>
          have hge : ¬k.toNat < nsz.toNat := by assumption
          exact hK ws' mo hl (fun j hj => hpre j (by omega)) hmo

/-! ## 3. Instantiation Tail (check, copy, commit) -/

/-- Tail after `kissat_vivify_deduce`: failure join, `instantiate_check`, copy loop, commit. -/
public abbrev instTailExpr (hp ptmp : Val i64) (cref sz olen lit : Val i32) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    dfv (OpCode.sub i64) (Arg.var ld, Arg.imm 1, ()) fun p =>
    Expr.call "kissat_backtrack" (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.var p.fst, ())
      fun _ => Expr.ret (Arg.imm 0, ())) Blocks.nil) fun Js =>
  dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var olen, Arg.imm 4294967295, ()) fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
    (dfv (OpCode.xor i32) (Arg.var lit, Arg.imm 1, ()) fun p =>
     Expr.call "kissat_vivify_instantiate_check" (as := [i64, i32, i32, i32]) (bs := [.bool])
       (Arg.var hp, Arg.var sz, Arg.var olen, Arg.var p.fst, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 856, ()) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        dfv (OpCode.sub i32) (Arg.var sz, Arg.imm 1, ()) fun p =>
        instCopyExpr ld ptmp p.fst
          (Expr.call "kissat_vivify_commit" (as := [i64, i32, i32, i32]) (bs := [i64])
            (Arg.var hp, Arg.var cref, Arg.var p.fst, Arg.imm 4294967295, ()) fun p =>
           Expr.ret (Arg.var p.fst, ())))
       (Expr.jump Js.fst ()))

public theorem inst_tail_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hChk : Γ.Has "kissat_vivify_instantiate_check" vivInstCheckSpec)
    (hCommit : Γ.Has "kissat_vivify_commit" vivCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h h3 : FullHdr}
    {vs vs3 : ArrVals} {ext e3 : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {cref sz olen : BitVec 32} {asz' rsz' : BitVec 64}
    {ar' mclr' ws1' ws2' : List (BitVec 32)} {mrk' lm' : List (BitVec 8)} {m4 : Mem 64}
    (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), VivRel F0 F_cur hp h vs ext h' vs' ext' →
      (rr = 0#64 → h'.oom = 0#64) →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rr, ()) m')
    (hsz_ge : 3 ≤ sz.toNat) (hsz : sz.toNat ≤ h.max_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlast_lt : sz.toNat - 1 < vs.tmp_lits.length)
    (hperm : ((vs.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vs.arena cref.toNat))
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (htmp_lt : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3) (htmp3 : vs3.tmp_lits = vs.tmp_lits)
    (hcv3 : h3.cur_vars = h.cur_vars)
    (hv3 : vs3.values[(vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat]?.getD 0#8 = 1#8)
    (hr3 : vs3.reason[(vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat / 2]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32)
    (hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hmem3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (r4 : VivRel F0 F_cur hp h vs ext ((h3.set_ant_sz asz').set_res_sz rsz')
      { vs3 with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
                 work_stk1 := ws1', work_stk2 := ws2' } e3)
    (hoom3 : h3.oom = 0#64)
    (hpres : VivArenaGluePres h3.arena_len.toNat vs3.arena ar')
    (hent : asz' = 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
      olen.toNat ≤ h3.cur_vars.toNat ∧
      (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat) ∧
      ((ws2'.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((ws2'.take olen.toNat).map BitVec.toNat)))
    (hwit : asz' ≠ 0xFFFFFFFFFFFFFFFF#64 → olen ≠ 0xFFFFFFFF#32 →
      olen.toNat ≤ h3.cur_vars.toNat ∧
      (∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat) ∧
      VivDeduceSubWitness F_cur h3 vs3 sz.toNat)
    (hm4 : (Eq (((h3.set_ant_sz asz').set_res_sz rsz').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet ((h3.set_ant_sz asz').set_res_sz rsz') vivFullArrs
        { vs3 with arena := ar', min_clr := mclr', mark := mrk', lit_mark := lm',
                   work_stk1 := ws1', work_stk2 := ws2' } ⋆ R) m4) :
    wp Γ Q X (instTailExpr hp h.tmp_lits cref sz olen (vs.tmp_lits[sz.toNat - 1]'hlast_lt)) m4 := by
  have hmx := hw.cur_level_le
  have hdb := r4.bounds
  dsimp only [instTailExpr, dfv]
  have hoom4 : ((h3.set_ant_sz asz').set_res_sz rsz').oom = 0#64 := by cases h3; exact hoom3
  refine wp_join_group (ts := [])
    (fun () mo => ∃ (h' : FullHdr) (vs' : ArrVals),
      VivRel F0 F_cur hp h vs ext h' vs' e3 ∧ h'.oom = 0#64 ∧
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
        ArrSet h' vivFullArrs vs' ⋆ R) mo)
    (fun _ () mo ⟨h', vs', r', hoom', hmo⟩ => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine viv_rel_bt_call hBt _ r' hmo _
            fun h6 vs6 m6 r6 _ hoom6 _ hm6 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ' 0#64 e3 h6 vs6 m6 r6 (fun _ => hoom6.trans hoom') (Or.inl rfl)
                (fun h => absurd h (by decide)) hm6)
    (fun _ hJf => ?_)
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨_, _, r4, hoom4, hm4⟩
    · ftactic =>
        have hne : ¬olen = 4294967295#32 := by assumption
        have hob : olen.toNat ≤ h.cur_vars.toNat ∧
            ∀ k < olen.toNat, (ws2'[k]?.getD 0#32).toNat <
              2 * h.cur_vars.toNat := by
          rw [← hcv3]
          by_cases hasz : asz' = 0xFFFFFFFFFFFFFFFF#64
          · exact ⟨(hent hasz hne).1, (hent hasz hne).2.1⟩
          · exact ⟨(hwit hasz hne).1, (hwit hasz hne).2.1⟩
        have hmv4 : ((h3.set_ant_sz asz').set_res_sz rsz').max_vars =
            h.max_vars := congrArg FullHdrCfg.max_vars r4.cfg
        refine viv_rel_check_call hChk (Arg.var sz) (Arg.var olen)
          (Arg.var ((vs.tmp_lits[sz.toNat - 1]'hlast_lt) ^^^ 1))
          r4 (by show 1 ≤ sz.toNat; omega)
          (by show sz.toNat ≤ _; rw [hmv4]; exact hsz)
          (by show olen.toNat ≤ _; rw [hmv4]; omega)
          (fun k hk => by
            show (vs3.tmp_lits[k]?.getD 0#32).toNat < _
            rw [htmp3, r4.cv]; exact htmp_lt k hk)
          (fun i hi => by
            show (ws2'[i]?.getD 0#32).toNat < _
            rw [r4.cv]; exact hob.2 i hi)
          hm4 _ fun ok lm5 m5 r5 hok hm5 => ?_
        have htl4 : ((h3.set_ant_sz asz').set_res_sz rsz').tmp_lits =
            h.tmp_lits := congrArg FullHdrCfg.tmp_lits r4.cfg
        have hws4 : ((h3.set_ant_sz asz').set_res_sz rsz').work_stk2 =
            h3.work_stk2 := by cases h3; rfl
        have hw2l : ws2'.length = 2 * h.max_vars.toNat := by
          rw [← hmv4]; exact r4.lens .work_stk2 (by decide)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hmc := inst_view2 hm5
              rw [htl4, hws4] at hmc
              clear hm5
              have hsz1' : (sz - 1).toNat = sz.toNat - 1 := by
                bv_omega
              refine inst_copy_wp (by
                  show (sz - 1).toNat ≤ vs3.tmp_lits.length
                  rw [htmp3]; omega)
                (by show (sz - 1).toNat ≤ ws2'.length; omega)
                hmc fun ws6 m6 hl6 hpre6 hm6 => ?_
              have hpre6' : ∀ j < sz.toNat - 1,
                  ws6[j]? = vs.tmp_lits[j]? := fun j hj =>
                (hpre6 j (by show j < (sz - 1).toNat; omega)).trans
                  (congrArg (fun t : List (BitVec 32) => t[j]?)
                    htmp3)
              have htake : ws6.take (sz.toNat - 1) =
                  vs.tmp_lits.take (sz.toNat - 1) :=
                inst_take_eq_of_copy hpre6'
              have r6 := viv_rel_ws2 (ws := ws6) r5 hl6
              have hentails : (cnfOfClauses F_cur).EntailsClause
                  (cnfClause ((vs.tmp_lits.take (sz.toNat - 1)).map
                    BitVec.toNat)) := by
                by_cases hasz : asz' = 0xFFFFFFFFFFFFFFFF#64
                · refine inst_entails_of_deduce (ws2 := ws2')
                    (iolen := olen.toNat)
                    (lit := vs.tmp_lits[sz.toNat - 1]'hlast_lt)
                    (by omega) (by omega)
                    (inst_entails_of_perm hperm
                      (hw.arena.entails cref.toNat href hng))
                    rfl (by omega) (hent hasz hne).2.2.2
                    fun i hi => ?_
                  rcases hok hc i hi with h1 | ⟨j, hj, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨j, hj, h2.trans (congrArg
                      (fun t : List (BitVec 32) => t[j]?.getD 0#32)
                      htmp3)⟩
                · have hidx3 : vs3.tmp_lits[sz.toNat - 1]'(by
                      rw [htmp3]; omega) =
                      vs.tmp_lits[sz.toNat - 1]'hlast_lt :=
                    List.getElem_of_eq htmp3 _
                  have he := inst_sub_witness_entails hw3
                    (sz := sz.toNat) (by omega) (by rw [htmp3]; omega)
                    (hwit hasz hne).2.2 (by rw [hidx3]; exact hv3)
                    (by rw [hidx3]; exact hr3)
                  rwa [htmp3] at he
              refine viv_rel_commit_call hCommit (Arg.var cref)
                (Arg.var (sz - 1)) (Arg.imm 4294967295) r6 hoom4
                (Eq.mpr (congrArg (cref.toNat ∈ ·) r6.refs) href)
                ((hpres.2 cref.toNat hmem3).1.trans hng3)
                (by show (sz - 1).toNat ≤ _; rw [hmv4]; omega)
                (fun _ => by
                  show (∀ i < (sz - 1).toNat,
                    (ws6[i]?.getD 0#32).toNat <
                      2 * ((h3.set_ant_sz asz').set_res_sz
                        rsz').cur_vars.toNat) ∧ _ ∧ _
                  dsimp only [Arg.val]
                  rw [hsz1', htake, r4.cv]
                  refine ⟨fun i hi => ?_, inst_nodup_prefix_of_perm
                    (by omega) hperm (hnd cref.toNat href hng),
                    hentails⟩
                  rw [hpre6' i hi]; exact htmp_lt i (by omega))
                (inst_fold2 (by rw [htl4, hws4]; exact hm6)) _
                fun cr h7 vs7 m7 r7 hcr7 h207 hm7 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hQ' cr e3 h7 vs7 m7 r7
                    (fun hcr0 => False.elim (by rcases hcr7 with rfl | rfl | rfl <;> cases hcr0))
                    (Or.inr hcr7) h207 hm7
          all_goals ftactic => exact ⟨_, _, r5, hoom4, hm5⟩

/-! ## 4. Top-Level Proof -/

public theorem kissat_vivify_instantiate_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hDed : Γ.Has "kissat_vivify_deduce" vivDeduceSpec)
    (hChk : Γ.Has "kissat_vivify_instantiate_check" vivInstCheckSpec)
    (hCommit : Γ.Has "kissat_vivify_commit" vivCommitSpec) :
    ∀ a m Q X, vivInstSpec a m Q X → Func.wp Γ kissat_vivify_instantiate_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hbd, hcap, hlen, hw, hnd, hdw, hlm, hmrk, hdm, hoom0, href,
      hng, hsize, hsz, hperm, hm, hQ⟩
  have r0 : VivRel F0 F_cur hp h vs ext h vs ext :=
    VivRel.refl hm6 hbd hcap hlen hw hnd hlm hmrk hdm
  have hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), VivRel F0 F_cur hp h vs ext h' vs' ext' →
      (rr = 0#64 → h'.oom = 0#64) →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rr, ()) m' := fun rr ext' h' vs' m' rel hoom' hr h20 hm' =>
    hQ rr ext' h' vs' m' rel.cfg rel.m6 rel.m6_rel rel.bounds rel.lens rel.core rel.nodup rel.lm
      rel.mrk rel.dm rel.cv rel.prob rel.fuel rel.alen rel.tl rel.mcl rel.extl hoom' rel.dw
      rel.refs rel.rr rel.unowned hr h20 hm'
  clear hQ
  unfold Func.wp kissat_vivify_instantiate_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Or.inl rfl)
          (fun h => absurd h (by decide)) hm
    · ftactic =>
        exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Or.inl rfl)
          (fun h => absurd h (by decide)) hm
    · ftactic =>
        have hsz3 : ¬sz.toNat < (3 : BitVec 32).toNat := by assumption
        have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
        have hsz1 : (sz - 1#32).toNat = sz.toNat - 1 := by
          have : (3 : BitVec 32).toNat = 3 := rfl
          bv_omega
        have hlast : (sz - 1#32).toNat < vs.tmp_lits.length := by
          have : (3 : BitVec 32).toNat = 3 := rfl
          omega
        have h3 : (3 : BitVec 32).toNat = 3 := rfl
        have hsz_ge : 3 ≤ sz.toNat := by omega
        have hmx := hbd.max_vars_lt; unfold dimacsBound at hmx
        have hcv := hbd.cur_vars_le
        have htmp_mem := inst_tmp_mem_of_perm (by omega) hperm
        have htmp_lt : ∀ k < sz.toNat,
            (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := fun k hk =>
          hw.arena.lits_lt cref.toNat href hng _ (htmp_mem k hk)
        have hlast_lt : sz.toNat - 1 < vs.tmp_lits.length := by omega
        have hlast_get : vs.tmp_lits[sz.toNat - 1]?.getD 0#32 =
            vs.tmp_lits[sz.toNat - 1]'hlast_lt := by
          rw [List.getElem?_eq_getElem hlast_lt, Option.getD_some]
        have hlit_lt : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat < 2 * h.cur_vars.toNat := by
          rw [← hlast_get]; exact htmp_lt _ (by omega)
        have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
        have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
        have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
        have hlit_v : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat < vs.values.length := by omega
        have hlit_l : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat / 2 < vs.level.length := by
          omega
        have hlit_r : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat / 2 < vs.reason.length := by
          omega
        have hm1 := inst_view4 hm
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine viv_rel_bt_call hBt _ r0 (inst_fold4 hm1) _
                fun h1 vs1 m1 r1 hcl1 hoom1 hun1 hm1' => ?_
              have hoom1' : h1.oom = 0#64 := hoom1.trans hoom0
              have hcl1' : h1.cur_level.toNat = h.cur_level.toNat - 1 := by
                have hne : ¬h.cur_level = 0#64 := by assumption
                have : h.cur_level.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                simp only [Arg.val] at hcl1
                have : (h.cur_level - 1).toNat = h.cur_level.toNat - 1 := by bv_omega
                omega
              have htmp1 : vs1.tmp_lits = vs.tmp_lits := hun1 .tmp_lits (by decide)
              rw [← ArrSet.congr_hdr r1.cfg] at hm1'
              have hm2 := inst_view4 hm1'
              clear hm1'
              have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars r1.cfg
              have hcv1 : h1.cur_vars = h.cur_vars := r1.cv
              have hv1 : vs1.values.length = 2 * h.max_vars.toNat := by
                rw [← hmv1]; exact r1.lens .values (by decide)
              have hlit_v1 : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat < vs1.values.length := by
                omega
              have hret0 : ∀ m', (Eq (h1.At hp) ⋆ array (t := i32) h.tmp_lits vs1.tmp_lits ⋆
                  array (t := i8) h.values vs1.values ⋆ array (t := i32) h.level vs1.level ⋆
                  array (t := i32) h.reason vs1.reason ⋆
                  (array64 (hp - 2304#64) ext ⋆ ArrSet h instRest4 vs1 ⋆ R)) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                have hf := inst_fold4 hm'
                rw [ArrSet.congr_hdr r1.cfg] at hf
                exact hQ' 0#64 ext h1 vs1 m' r1 (fun _ => hoom1') (Or.inl rfl)
                  (fun h => absurd h (by decide)) hf
              sym =>
                fsteps_nogrp
                · ftactic => exact hret0 m1 hm2
                · ftactic => exact hret0 m1 hm2
                · ftactic =>
                    have h1v : (1 : BitVec 64).toNat = 1 := rfl
                    have hle : ¬h1.max_vars.toNat <
                        (h1.cur_level.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 := by assumption
                    have hnl1 : h1.cur_level.toNat + 1 ≤ h1.max_vars.toNat := by
                      rw [hmv1] at hle ⊢; omega
                    have hft1 : vs1.frame_trail.length = h1.max_vars.toNat + 1 :=
                      r1.lens .frame_trail (by decide)
                    have hfd1 : vs1.frame_dec.length = h1.max_vars.toNat + 1 :=
                      r1.lens .frame_dec (by decide)
                    have hf := inst_fold4 hm2
                    rw [ArrSet.congr_hdr r1.cfg] at hf
                    have hm3 := viv_frame_carve hf
                    clear hm2 hf
                    have hidx : (h1.cur_level + 1#64).toNat = h1.cur_level.toNat + 1 := by
                      have := hmx; rw [← hmv1] at this; bv_omega
                    have hlit1 : (vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat <
                        2 * h1.cur_vars.toNat := by rw [hcv1]; exact hlit_lt
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hs0 : BitVec.signExtend 32
                            (vs1.values[(vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat]'hlit_v1) =
                            0#32 := by assumption
                        have hval0 : vs1.values[(vs.tmp_lits[sz.toNat - 1]'hlast_lt).toNat]?.getD
                            0#8 = 0#8 := by
                          rw [List.getElem?_eq_getElem hlit_v1, Option.getD_some]
                          exact bv8_sext32_eq_zero _ hs0
                        refine viv_rel_assign_call (R := R) hAssign
                          (Arg.var (vs.tmp_lits[sz.toNat - 1]'hlast_lt)) (Arg.imm 4294967295)
                          r1 rfl hlit1 hval0 ?_ _
                          fun m2 r2 hnl2 hm2 => ?_
                        · rw [hidx]
                          exact viv_frame_merge (h := h1) (vs := vs1) (by cases h1; rfl)
                            (by simp only [Arg.val]; framecalc)
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine viv_rel_prop_call hProp _
                                (viv_rel_confl_hdr (a := 0#64) (b := 4294967295#64) r2) hdw
                                (by framecalc) _ fun pr e3 h3 vs3 m3 r3 hvp hign hm3 => ?_
                              have r2' := viv_rel_confl_hdr (a := 0#64) (b := 4294967295#64) r2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine viv_rel_bt_call hBt _ r3 hm3 _
                                      fun h4 vs4 m4 r4 _ _ _ hm4 => ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hQ' 2#64 e3 h4 vs4 m4 r4
                                          (fun h => absurd h (by decide))
                                          (Or.inr (Or.inr (Or.inl rfl)))
                                          (fun h => absurd h (by decide)) hm4
                                · ftactic =>
                                    have hoom3 : h3.oom = 0#64 := by
                                      rcases hvp.ret with rfl | rfl | rfl
                                      · exact (hvp.on_0 rfl).2.2 (by cases h1; exact hoom1')
                                      · exact (hvp.on_1 rfl).1
                                      · exact absurd rfl (by assumption)
                                    refine wp_join_group (ts := [i64])
                                      (fun _ mo => (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                                        ArrSet h3 vivFullArrs vs3 ⋆ R) mo)
                                      (fun _ (t, ()) mo hmo => by
                                        rw [Blocks.get_here]
                                        refine viv_rel_bt_call hBt _ r3 hmo _
                                          fun h4 vs4 m4 r4 _ hoom4 _ hm4 => ?_
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hQ' 0#64 e3 h4 vs4 m4 r4
                                              (fun _ => hoom4.trans hoom3) (Or.inl rfl)
                                              (fun h => absurd h (by decide)) hm4)
                                      (fun _ hJs => ?_)
                                    sym =>
                                      fsteps_nogrp
                                      all_goals ftactic => exact hm3
                                · ftactic =>
                                    have hpr1 : pr = 1#64 := by assumption
                                    have hon1 := hvp.on_1 hpr1
                                    have htmp3 : vs3.tmp_lits = vs.tmp_lits :=
                                      (hvp.unowned .tmp_lits (by decide)).trans htmp1
                                    have har1 : vs1.arena = vs.arena := hun1 .arena (by decide)
                                    have hmem2 := Eq.mpr (congrArg (cref.toNat ∈ ·) r2'.refs) href
                                    have hg3 := (hvp.arena_perm.2 _ hmem2).2.1
                                    have hng3 : arenaClauseGarb vs3.arena cref.toNat = false :=
                                      hg3.trans (by
                                        show arenaClauseGarb vs1.arena _ = _; rw [har1]; exact hng)
                                    have hmv3 : h3.max_vars = h.max_vars :=
                                      congrArg FullHdrCfg.max_vars r3.cfg
                                    refine viv_rel_ded_call hDed (Arg.var cref) (Arg.var sz)
                                      (Arg.imm 4294967295) r3
                                      (Eq.mpr (congrArg (cref.toNat ∈ ·) r3.refs) href) hng3
                                      (by show sz.toNat ≤ _; rw [hmv3]; exact hsz)
                                      (fun k hk => by
                                        show (vs3.tmp_lits[k]?.getD 0#32).toNat < _
                                        rw [htmp3, r3.cv]; exact htmp_lt k hk)
                                      (fun _ => Or.inl hon1.2) (fun hne => absurd rfl hne) hm3 _
                                      fun olen asz' rsz' ar' mclr' ws1' ws2' mrk' lm' m4 r4 hrefs
                                        hpres hent hwit hm4 => ?_
                                    have hte1 := coreWitness_trail_end_lt r1.core hlit1 hval0
                                    have htl1 : vs1.trail.length = h.max_vars.toNat := by
                                      rw [← hmv1]; exact r1.lens .trail (by decide)
                                    have hrl1 : vs1.reason.length = h.max_vars.toNat := by
                                      rw [← hmv1]; exact r1.lens .reason (by decide)
                                    obtain ⟨hv3, hr3⟩ := inst_lit_after_prop hvp
                                      (lit := vs.tmp_lits[sz.toNat - 1]'hlast_lt)
                                      (i := h1.trail_end.toNat)
                                      (by show _ < 2 * h1.cur_vars.toNat
                                          rw [hcv1]; exact hlit_lt)
                                      (by show _ < (h1.trail_end + 1#64).toNat
                                          rw [hcv1] at hte1; bv_omega)
                                      (by
                                        simp only [assignVals, Arg.val]
                                        rw [hcv1] at hte1
                                        exact List.getElem?_set_self (by
                                          show h1.trail_end.toNat < _; omega))
                                      (by
                                        simp only [assignVals, Arg.val, ite_self]
                                        exact List.getElem?_set_self (by omega))
                                    exact inst_tail_wp hBt hChk hCommit hQ' hsz_ge hsz hcv hlast_lt
                                      hperm href hng hw hnd htmp_lt hvp.core htmp3 r3.cv hv3 hr3
                                      hng3 (Eq.mpr (congrArg (cref.toNat ∈ ·) r3.refs) href) r4
                                      hon1.1 hpres hent hwit hm4
          all_goals ftactic =>
            exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Or.inl rfl)
              (fun h => absurd h (by decide)) (inst_fold4 hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
