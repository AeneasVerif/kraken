/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variable
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_simulate
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_backbone_units
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_dense_substitute
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Proof for `kissat_sweep_variable` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Pure C0 AST Shorthands -/

private def swVarTmkClearAst (nv : Val i32) (ws1 tmk : Val i64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    swC32 .ult (Arg.var p.1) (Arg.var nv) fun p1 => Expr.jnz (Arg.var p1.1)
      (swOff4 (Arg.var ws1) (Arg.var p.1) fun p2 => Expr.load i32 (Arg.var p2.1) fun ld =>
        swOff4 (Arg.var tmk) (Arg.var ld) fun p3 => Expr.store (t := i32) (Arg.imm 0)
          (Arg.var p3.1) (swA32 (Arg.var p.1) (Arg.imm 1) fun p4 =>
            Expr.jump Js.1 (Arg.var p4.1, ()))) cont) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))

private def swVarInconsRet20Ast (hp : Val i64) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 1024) fun p =>
    Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm 20, ()))

private def swVarAfterClassesAst (hp k_ptr ws1 tmk cr : Val i64)
    (nv : Val i32) : Expr Val Cont [i64] :=
  swVarTmkClearAst nv ws1 tmk
    (swC64 .eq (Arg.var cr) (Arg.imm 20) fun p1 => Expr.jnz (Arg.var p1.1)
      (Expr.ret (Arg.imm 20, ()))
      (swA64 (Arg.var hp) (Arg.imm 1024) fun p2 => Expr.load i64 (Arg.var p2.1) fun ld =>
        swC64 .ne (Arg.var ld) (Arg.imm 0) fun p3 => Expr.jnz (Arg.var p3.1)
          (Expr.ret (Arg.imm 20, ()))
          (swLoad32 (Arg.var k_ptr) (Arg.imm 24) fun neq =>
            Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
              Expr.group (sig := [[i64]]) (fun _Je => Blocks.cons (fun pr =>
                Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Je =>
              swA64 (Arg.var hp) (Arg.imm 1024) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
              swC64 .ne (Arg.var ld) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
                (Expr.jump Je.1 (Arg.imm 20, ())) (Expr.jump Je.1 (Arg.imm 1, ()))) Blocks.nil)
              fun Js => swC32 .ugt (Arg.var neq) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
                (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_sweep_dense_substitute"
                  (Arg.var hp, Arg.var neq, ()) fun ok => Expr.jnz (Arg.var ok.1)
                    (Expr.jump Js.1 ()) (Expr.ret (Arg.imm 20, ())))
                (Expr.jump Js.1 ()))))

private def swVarAfterUnitsAst (hp tick_lim ws1 tmk k_ptr : Val i64) (rbit nv : Val i32) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32, i32, i64]) (bs := [i64]) "kissat_sweep_backbone_units"
    (Arg.var hp, Arg.var nv, Arg.var rbit, Arg.var tick_lim, ()) fun ur =>
  swC64 .eq (Arg.var ur.1) (Arg.imm 0xFFFFFFFFFFFFFFFF#64) fun p26 => Expr.jnz (Arg.var p26.1)
    (swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 20, ())))
    (swL (OpCode.trunc 64 32) (Arg.var ur.1, ()) fun p27 =>
      Expr.call (as := [i64, i32, i32, i64]) (bs := [i64]) "kissat_sweep_equivalence_classes"
        (Arg.var hp, Arg.var nv, Arg.var p27.1, Arg.var tick_lim, ()) fun cr =>
      swVarAfterClassesAst hp k_ptr ws1 tmk cr.1 nv)

private def swVarAfterConeAst (hp tick_lim ws1 tmk k_ptr : Val i64)
    (nv nc : Val i32) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k_ptr) (Arg.imm 6) fun ld3 =>
  swC32 .ne (Arg.var ld3) (Arg.imm 0) fun p19 => Expr.jnz (Arg.var p19.1)
    (swVarTmkClearAst nv ws1 tmk (swVarInconsRet20Ast hp))
    (Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
      swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun Js =>
      swC32 .ult (Arg.var nv) (Arg.imm 2) fun p20 => Expr.jnz (Arg.var p20.1) (Expr.jump Js.1 ())
        (swC32 .eq (Arg.var nc) (Arg.imm 0) fun p21 => Expr.jnz (Arg.var p21.1) (Expr.jump Js.1 ())
          (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_sweep_simulate"
            (Arg.var hp, Arg.var nv, Arg.var tick_lim, ()) fun rbit =>
            swC32 .eq (Arg.var rbit.1) (Arg.imm 0xFFFFFFFF#32) fun p23 =>
              Expr.jnz (Arg.var p23.1) (swVarTmkClearAst nv ws1 tmk (swVarInconsRet20Ast hp))
                (swC32 .eq (Arg.var rbit.1) (Arg.imm 0) fun p24 =>
                  Expr.jnz (Arg.var p24.1) (swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 1, ())))
                    (swVarAfterUnitsAst hp tick_lim ws1 tmk k_ptr rbit.1 nv)))))

private def swVarTopAst (hp : Val i64) (root_v : Val i32)
    (tick_lim : Val i64) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
  Expr.call (as := [i64]) (bs := [i64]) "kitten_max_vars" (Arg.var ld, ()) fun pmv =>
  swL (OpCode.trunc 64 32) (Arg.var pmv.1, ()) fun mv =>
  swC32 .eq (Arg.var mv.1) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1)
    (Expr.ret (Arg.imm 1, ()))
    (swA64 (Arg.var hp) (Arg.imm 816) fun p2 => Expr.load i64 (Arg.var p2.1) fun lrp =>
      swShl32 (Arg.var root_v) (Arg.imm 1) fun p3 =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (Arg.var lrp, Arg.var p3.1, ()) fun p4 =>
      swShl32 (Arg.var root_v) (Arg.imm 1) fun p5 =>
      swC32 .ne (Arg.var p4.1) (Arg.var p5.1) fun p6 => Expr.jnz (Arg.var p6.1)
        (Expr.ret (Arg.imm 1, ()))
        (Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_sweep_add_cone"
          (Arg.var hp, Arg.var root_v, ()) fun pk =>
          swN64 (Arg.var pk.1) (Arg.imm 0xFFFF#64) fun p8 =>
          swL (OpCode.trunc 64 32) (Arg.var p8.1, ()) fun p9 =>
          swSext32 (Arg.imm 16) fun p10 =>
          swL (OpCode.lshr i64) (Arg.var pk.1, Arg.var p10.1, ()) fun p11 =>
          swL (OpCode.trunc 64 32) (Arg.var p11.1, ()) fun p12 =>
          swA64 (Arg.var hp) (Arg.imm 848) fun p13 => Expr.load i64 (Arg.var p13.1) fun ld =>
          swA64 (Arg.var hp) (Arg.imm 864) fun p14 => Expr.load i64 (Arg.var p14.1) fun ld1 =>
          swA64 (Arg.var hp) (Arg.imm 920) fun p15 => Expr.load i64 (Arg.var p15.1) fun ld2 =>
          swShl32 (Arg.var mv.1) (Arg.imm 1) fun p =>
          swA32 (Arg.imm 1280) (Arg.var p.1) fun p =>
          swOff4 (Arg.var ld2) (Arg.var p.1) fun p =>
          swVarAfterConeAst hp tick_lim ld ld1 p.1 p9.1 p12.1))

/-! ## 2. Pure State & Postcondition Helpers -/

private abbrev VarPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr) (hp : BitVec 64)
    (vs₀ : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepKittenHdr h' hp → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepVarArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs' a = vs₀ a) →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs₀.arena h₀.arena_len.toNat →
    SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
    CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
    (∀ i < 64, i ≠ swpGuHwm → vs'.glue_used[i]? = vs₀.glue_used[i]?) →
    KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat) (vs'.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf) →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs' ⋆ R) m' → Q (r, ()) m'

private theorem scr_k6_neq_eq {L : KittenLayout} {scr : List (BitVec 32)}
    (hbd : L.k6Base + 24 < scr.length) :
    (kittenStateOfScratch L scr).neq = scr[L.k6Base + 24] := by
  change ((scr.drop L.k6Base)[24]?.getD 0#32) = _
  rw [List.getElem?_drop, List.getElem?_eq_getElem hbd, Option.getD_some]

private theorem sweepVar_carve_repr (h : FullHdr) (vs : ArrVals) : ArrSet h sweepVarArrs vs =
    (array (t := i32) h.repr vs.repr ⋆ ArrSet h (sweepVarArrs.erase .repr) vs) := by
  simpa only [arrAtom] using ArrSet.extract (h := h) (as := sweepVarArrs) (vs := vs)
    (a := .repr) (by decide)

private theorem sweepVar_set_repr_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {rp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.repr rp' ⋆
      ArrSet h (sweepVarArrs.erase .repr) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .repr rp') ⋆ R) m := by
  have hnot : ArrayFieldTag.repr ∉ sweepVarArrs.erase .repr := by decide
  have hrest : ArrSet h (sweepVarArrs.erase .repr) vs =
      ArrSet h (sweepVarArrs.erase .repr) (vs.set .repr rp') :=
    ArrSet.congr_vals fun a ha =>
      (@ArrVals.get_set_ne vs .repr a (fun he => hnot (he ▸ ha)) rp').symm
  rw [hrest] at hm
  rw [sweepVar_carve_repr h (vs.set .repr rp'), show (vs.set .repr rp').repr = rp' from rfl]
  framecalc

private theorem sweepVar_carve2 (h : FullHdr) (vs : ArrVals) : ArrSet h sweepVarArrs vs =
    (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs) := by
  rw [ArrSet.extract (a := .work_stk1) (by decide),
    ArrSet.extract (a := .tarjan_mark) (by decide)]
  dsimp only [arrAtom]
  refine funext fun m => propext
    ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem sweepVar_set_tmk_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmk' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark tmk' ⋆
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m := by
  have hnot : ArrayFieldTag.tarjan_mark ∉ (sweepVarArrs.erase .work_stk1).erase .tarjan_mark := by
    decide
  have hrest : ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs =
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) (vs.set .tarjan_mark tmk') :=
    ArrSet.congr_vals fun a ha =>
      (@ArrVals.get_set_ne vs .tarjan_mark a (fun he => hnot (he ▸ ha)) tmk').symm
  rw [hrest] at hm
  rw [sweepVar_carve2 h (vs.set .tarjan_mark tmk'),
    show (vs.set .tarjan_mark tmk').work_stk1 = vs.work_stk1 from rfl,
    show (vs.set .tarjan_mark tmk').tarjan_mark = tmk' from rfl]
  framecalc

private theorem var_merge_eq {h h' : FullHdr} {hp : BitVec 64} {sub : List ArrayFieldTag}
    {vs vs_sub : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ sweepVarArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hout : ∀ a, a ∉ sub → vs_sub a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆
      ArrSet h (sweepVarArrs.filter (· ∉ sub)) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs_sub ⋆ R) m := by
  obtain ⟨hm', _, _⟩ := arrSet_merge_call hsub sweepVarArrs_nodup hnd hcfg hm
  have hvs : (ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a) = vs_sub :=
    ArrVals.ext fun a => by
      rw [ArrVals.get_ofFn]; by_cases hmem : a ∈ sub
      · simp [hmem]
      · simp [hmem, hout a hmem]
  rwa [hvs] at hm'

private theorem var_tmk_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h : FullHdr}
    {nv : BitVec 32} {ws1 tmk : List (BitVec 32)} {R' : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hws_len : ws1.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = 2 * h.max_vars.toNat) (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (ws1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h.cur_vars.toNat, tmk[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (ws1[k]?.getD 0#32).toNat = u)
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R') m)
    (hcont : ∀ tmk' m', tmk'.length = 2 * h.max_vars.toNat → SweepTmkZero h.cur_vars.toNat tmk' →
      (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R') m' →
      wp Γ Q X cont m') :
    wp Γ Q X (swVarTmkClearAst nv h.work_stk1 h.tarjan_mark cont) m := by
  unfold swVarTmkClearAst
  let St := BitVec 32 × List (BitVec 32)
  refine wp_while_state (ts := [i32]) (fun st : St => (st.1, ()))
    (fun st => nv.toNat - st.1.toNat) (fun (i, tc) mi => i.toNat ≤ nv.toNat ∧
      tc.length = 2 * h.max_vars.toNat ∧ (∀ u < h.cur_vars.toNat, tc[u]?.getD 0#32 ≠ 0#32 →
        ∃ k, i.toNat ≤ k ∧ k < nv.toNat ∧ (ws1[k]?.getD 0#32).toNat = u) ∧
      (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tc ⋆ R') mi) ?_ ?_
  · intro _ hJl
    sym => (fstep; ftactic => exact hJl (0#32, tmk) m ⟨Nat.zero_le _, htmk_len,
      fun u hu hne => let ⟨k, hk, hwk⟩ := htmk_sub u hu hne; ⟨k, Nat.zero_le _, hk, hwk⟩, hm⟩)
  · rintro Jl ⟨i, tc⟩ mi ⟨hi_le, ht_len, ht_inv, hmi⟩ hJl
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < nv.toNat := by assumption
          have hmx := hmv_lt; unfold dimacsBound at hmx
          have hi_bd : i.toNat < ws1.length := by rw [hws_len]; omega
          have hv_cv : ws1[i.toNat].toNat < h.cur_vars.toNat := by
            have h1 := hcone i.toNat hi_lt
            rwa [List.getElem?_eq_getElem hi_bd, Option.getD_some] at h1
          have hv_bd : ws1[i.toNat].toNat < tc.length := by rw [ht_len]; omega
          have hi1 : (i + 1 : BitVec 32).toNat = i.toNat + 1 := by
            change (i + 1#32).toNat = _; rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1
              from rfl, Nat.mod_eq_of_lt (by omega)]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hJl (i + 1, tc.set ws1[i.toNat].toNat 0#32) _
                (by dsimp only; rw [hi1]; omega)
                ⟨by omega, List.length_set.trans ht_len, fun u hu hne => ?_, ?_⟩
              · by_cases huv : u = ws1[i.toNat].toNat
                · subst huv
                  rw [List.getElem?_set_self hv_bd, Option.getD_some] at hne; contradiction
                · rw [List.getElem?_set_ne (Ne.symm huv)] at hne
                  obtain ⟨k, hk1, hk2, hwk⟩ := ht_inv u hu hne
                  have hkne : k ≠ i.toNat := by
                    rintro rfl; rw [List.getElem?_eq_getElem hi_bd, Option.getD_some] at hwk
                    exact huv hwk.symm
                  exact ⟨k, by rw [hi1]; omega, hk2, hwk⟩
              · framecalc
      · ftactic =>
          refine hcont tc mi ht_len (fun u hu => Classical.byContradiction fun hne => ?_) hmi
          obtain ⟨k, hk1, hk2, _⟩ := ht_inv u hu hne; omega

private theorem var_arr_tmk_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv : BitVec 32} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]} (hb : SweepHdrBounds h) (hlens : ArrLensOk h sweepVarArrs vs)
    (hcv : h.cur_vars = h₀.cur_vars) (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m)
    (hcont : ∀ tmk' m', tmk'.length = 2 * h.max_vars.toNat →
      SweepTmkZero h.cur_vars.toNat tmk' →
      (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (swVarTmkClearAst nv h.work_stk1 h.tarjan_mark cont) m := by
  rw [sweepVar_carve2 h vs] at hm
  have hws_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlens .tarjan_mark (by decide)
  have hm_c : (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆ (Eq (h.At hp) ⋆
        ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs ⋆ R)) m := by framecalc
  exact var_tmk_clear_wp hb.dense.cur_vars_le hb.dense.max_vars_lt hws_len htmk_len hnv_mx hcone
    (hcv ▸ htmk_sub) hm_c fun tmk' m' ht_len ht_z hm' =>
    hcont tmk' m' ht_len ht_z (sweepVar_set_tmk_mem (sep_cast hm' (by ac_rfl)))

private theorem var_set_tmk_q {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    {tmk' : List (BitVec 32)} {r : BitVec 64} (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hout : ∀ a, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : ∀ i < 64, i ≠ swpGuHwm → vs.glue_used[i]? = vs₀.glue_used[i]?)
    (hhwm : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (ht_len : tmk'.length = 2 * h.max_vars.toNat) (ht_z : SweepTmkZero h.cur_vars.toNat tmk')
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m') :
    Q (r, ()) m' := by
  have hd' : SweepDenseInvW F0 F_cur h (vs.set .tarjan_mark tmk') := sweepDenseInvW_congr hd rfl
    rfl rfl rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl
    rfl rfl fun l hl => by
      rw [show (vs.set .tarjan_mark tmk').lit_mark = vs.lit_mark from
        @ArrVals.get_set_ne vs .tarjan_mark .lit_mark (by decide) tmk']
      exact hd.lit_marks_clear l hl
  exact hQ r h (vs.set .tarjan_mark tmk') m' hfr hcv hfuel hkh hd'
    (arrLensOk_set hlens .tarjan_mark tmk' ht_len)
    (fun a ha => by
      rw [show (vs.set .tarjan_mark tmk').get a = vs a from
        @ArrVals.get_set_ne vs .tarjan_mark a (fun he => ha (by subst he; decide)) tmk']
      exact hout a ha)
    (by rw [show (vs.set .tarjan_mark tmk').arena = vs.arena from
          @ArrVals.get_set_ne vs .tarjan_mark .arena (by decide) tmk']; exact hrefs)
    ht_z
    (by rw [show (vs.set .tarjan_mark tmk').repr = vs.repr from
          @ArrVals.get_set_ne vs .tarjan_mark .repr (by decide) tmk']; exact hrep)
    (fun i hi hne => by
      rw [show (vs.set .tarjan_mark tmk').glue_used = vs.glue_used from
        @ArrVals.get_set_ne vs .tarjan_mark .glue_used (by decide) tmk']
      exact hgu i hi hne)
    (by rw [show (vs.set .tarjan_mark tmk').glue_used = vs.glue_used from
          @ArrVals.get_set_ne vs .tarjan_mark .glue_used (by decide) tmk',
        show (vs.set .tarjan_mark tmk').scratch_buf = vs.scratch_buf from
          @ArrVals.get_set_ne vs .tarjan_mark .scratch_buf (by decide) tmk']
        exact hhwm)
    hr huns hm'

/-! ## 3. Continuation Helper Proofs (`AfterClasses`, `AfterUnits`, `AfterCone`) -/

private theorem var_after_classes_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64} {nv : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (cr : BitVec 64)
    (hEls : Γ.Has "kissat_sweep_dense_substitute" sweepDenseElsSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hb : SweepHdrBounds h) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : ∀ i < 64, i ≠ swpGuHwm → vs.glue_used[i]? = vs₀.glue_used[i]?)
    (hhwm : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (hcr_disj : cr = 1#64 ∨ cr = 20#64)
    (hcr1 : cr = 1#64 → h.inconsistent = 0#64 ∧ SweepEqBufOk F_cur h.cur_vars.toNat vs.work_stk2
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).neq.toNat)
    (hcr20 : cr = 20#64 → F0.Unsat ∧ h.inconsistent ≠ 0#64)
    (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarAfterClassesAst hp
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64)
      h.work_stk1 h.tarjan_mark cr nv) m := by
  intro L
  refine var_arr_tmk_clear_wp hb hlens hcv hnv_mx hcone htmk_sub hm
    fun tmk' m1 ht_len ht_z hm1 => ?_
  let vs1 := vs.set .tarjan_mark tmk'
  have hL := sweep_layout_valid hkh.scr_ge hb.scratch_cap_lt
  have ⟨hk_nat, hk32⟩ := classes_k6_base_toNat L hL (sweep_maxV_bounds hkh.scr_ge).2.1
  have hscr_len : vs1.scratch_buf.length = h.scratch_cap.toNat :=
    (arrLensOk_set hlens .tarjan_mark tmk' ht_len) .scratch_buf (by decide)
  have hkb24 : L.k6Base + 24 < vs1.scratch_buf.length := by
    have hk_le := (classes_k6_scr_le h vs1.scratch_buf.length nv.toNat hkh.scr_ge
      hb.scratch_cap_lt hscr_len).1
    rw [show L.k6Base = 1280 + 2 * L.maxV from rfl]; dsimp only [L]; omega
  have hk24_bd : (1280#32 + L.mv32 <<< 1).toNat + 24 < vs1.scratch_buf.length := by
    rw [hk32]; exact hkb24
  have hneq_eq : (kittenStateOfScratch L vs1.scratch_buf).neq = vs1.scratch_buf[L.k6Base + 24] :=
    scr_k6_neq_eq hkb24
  rcases hcr_disj with rfl | rfl
  · obtain ⟨hinc0, heqb⟩ := hcr1 rfl
    sym =>
      fsteps_nogrp; ftactic =>
        let neq : BitVec 32 := vs1.scratch_buf[(1280#32 + L.mv32 <<< 1).toNat + 24]
        have hneq_v : neq = (kittenStateOfScratch L vs1.scratch_buf).neq := by
          have h1 := hneq_eq
          exact (Option.some.inj (by
            rw [← List.getElem?_eq_getElem hk24_bd, hk32,
              List.getElem?_eq_getElem hkb24])).trans h1.symm
        rw [ArrSet.extract (a := .scratch_buf) (by decide)] at hm1; dsimp only [arrAtom] at hm1
        sym =>
          fsteps_nogrp; ftactic =>
            have hm1' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs1 ⋆ R) m1 := by
              rw [ArrSet.extract (a := .scratch_buf) (by decide)]; dsimp only [arrAtom]; framecalc
            refine wp_join0 (fun mE => ∃ hE vsE, SweepDenseFrame h₀ hE ∧
                hE.cur_vars = h₀.cur_vars ∧ hE.fuel.toNat ≤ h₀.fuel.toNat ∧ SweepKittenHdr hE hp ∧
                SweepDenseInvW F0 F_cur hE vsE ∧ ArrLensOk hE sweepVarArrs vsE ∧
                (∀ a, a ∉ sweepVarArrs → vsE a = vs₀ a) ∧
                arenaClauseRefs vsE.arena hE.arena_len.toNat =
                  arenaClauseRefs vs₀.arena h₀.arena_len.toNat ∧
                SweepTmkZero hE.cur_vars.toNat vsE.tarjan_mark ∧
                CongReprInv F_cur (2 * hE.cur_vars.toNat) vsE.repr ∧
                (∀ i < 64, i ≠ swpGuHwm → vsE.glue_used[i]? = vs₀.glue_used[i]?) ∧
                KittenHwmClean (kittenLayoutOfCap hE.scratch_cap.toNat)
                  (vsE.glue_used[swpGuHwm]?.getD 0#32) (kittenStateOfScratch
                    (kittenLayoutOfCap hE.scratch_cap.toNat) vsE.scratch_buf) ∧
                (Eq (hE.At hp) ⋆ ArrSet hE sweepVarArrs vsE ⋆ R) mE) ?_ ?_
            · intro _Js mE ⟨hE, vsE, hfrE, hcvE, hfuelE, hkhE, hdE, hlensE, houtE, hrefsE, htmkE,
                  hrepE, hguE, hhwmE, hmE⟩
              rw [Blocks.get_here]
              refine wp_join_state1 (t := i64) (fun x => x) (fun r' m' =>
                (r' = 1#64 ∨ r' = 20#64) ∧ (r' = 20#64 → hE.inconsistent ≠ 0#64) ∧ m' = mE) ?_ ?_
              · intro _Je r' m' ⟨hr', hinc', rfl⟩; rw [Blocks.get_here]
                sym =>
                  fstep
                  ftactic =>
                    rcases hr' with rfl | rfl
                    · exact hQ 1#64 hE vsE _ hfrE hcvE hfuelE hkhE hdE hlensE houtE hrefsE htmkE
                        hrepE hguE hhwmE (Or.inl rfl) (fun h => by cases h) hmE
                    · exact hQ 20#64 hE vsE _ hfrE hcvE hfuelE hkhE hdE hlensE houtE hrefsE htmkE
                        hrepE hguE hhwmE (Or.inr rfl)
                        (fun _ => sweepDenseInvW_unsat_of_inconsistent hdE (hinc' rfl)) hmE
              · intro _Je _hJe
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨Or.inr rfl, fun _ => by assumption, rfl⟩
                  · ftactic => exact ⟨Or.inl rfl, fun h => absurd h (by decide), rfl⟩
            · intro _Js hJs
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlens1 : ArrLensOk h sweepVarArrs vs1 :=
                      arrLensOk_set hlens .tarjan_mark tmk' ht_len
                    have hd1 : SweepDenseInvW F0 F_cur h vs1 := sweepDenseInvW_congr hd rfl rfl rfl
                      rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl
                      rfl rfl rfl rfl fun l hl => by
                        rw [show vs1.lit_mark = vs.lit_mark from
                          @ArrVals.get_set_ne vs .tarjan_mark .lit_mark (by decide) tmk']
                        exact hd.lit_marks_clear l hl
                    rw [ArrSet.carve sweepDenseElsArrs sweepDenseElsArrs_sub_sweepVar
                      sweepVarArrs_nodup sweepDenseElsArrs_nodup] at hm1'
                    c0_hcall hEls
                    refine ⟨h, F0, F_cur, vs1, _, hb, hd1,
                      arrLensOk_subset sweepDenseElsArrs_sub_sweepVar hlens1,
                      by change SweepEqBufOk F_cur h.cur_vars.toNat vs1.work_stk2 neq.toNat
                         rw [hneq_v]; exact heqb,
                      hrep, by framecalc, fun ok h' vs_sub m' hfr' hcv' hfuel' hb' hd' hlen' hout'
                        _ hrefs' hrep' hokf hm' => ?_⟩
                    have hrefs_0 : arenaClauseRefs vs_sub.arena h'.arena_len.toNat =
                        arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
                      have h1 : vs1.arena = vs.arena :=
                        @ArrVals.get_set_ne vs .tarjan_mark .arena (by decide) tmk'
                      exact hrefs'.trans (h1 ▸ hrefs)
                    have hm'' : (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs_sub ⋆ R) m' :=
                      var_merge_eq sweepDenseElsArrs_sub_sweepVar sweepDenseElsArrs_nodup
                        hfr'.hdr.cfg hout' (by framecalc)
                    have hkh' := sweepKittenHdr_of_frame hkh hb' hfr'.hdr.cfg
                    have hlens' := arrLensOk_merge hfr'.hdr.cfg hlens1 hlen' hout'
                    have hout_0 : ∀ a, a ∉ sweepVarArrs → vs_sub a = vs₀ a := fun a ha =>
                      (hout' a fun hm => ha (sweepDenseElsArrs_sub_sweepVar hm)).trans (by
                        rw [show vs1.get a = vs a from @ArrVals.get_set_ne vs .tarjan_mark a
                          (fun he => ha (by subst he; decide)) tmk']
                        exact hout a ha)
                    have ht_z' : SweepTmkZero h'.cur_vars.toNat vs_sub.tarjan_mark :=
                      fun v hv => by
                        rw [show vs_sub.tarjan_mark = vs1.tarjan_mark from
                          hout' .tarjan_mark (by decide)]
                        exact ht_z v (hcv' ▸ hv)
                    have hgu' : ∀ i < 64, i ≠ swpGuHwm →
                        vs_sub.glue_used[i]? = vs₀.glue_used[i]? := fun i hi hne => by
                      rw [show vs_sub.glue_used = vs1.glue_used from hout' .glue_used (by decide)]
                      exact hgu i hi hne
                    have hhwm' : KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
                        (vs_sub.glue_used[swpGuHwm]?.getD 0#32) (kittenStateOfScratch
                          (kittenLayoutOfCap h'.scratch_cap.toNat) vs_sub.scratch_buf) := by
                      rw [show h'.scratch_cap = h.scratch_cap from
                          by exact congrArg FullHdrCfg.scratch_cap hfr'.hdr.cfg,
                        show vs_sub.glue_used = vs1.glue_used from hout' .glue_used (by decide),
                        show vs_sub.scratch_buf = vs1.scratch_buf from
                          hout' .scratch_buf (by decide)]
                      exact hhwm
                    have hcv_0 := hcv'.trans hcv
                    have hfuel_0 : h'.fuel.toNat ≤ h₀.fuel.toNat := by
                      rw [hfuel']; exact hfuel
                    cases ok
                    · sym =>
                        fstep
                        ftactic =>
                          exact hQ 20#64 h' vs_sub m' (hfr.trans hfr') hcv_0 hfuel_0 hkh' hd'
                            hlens' hout_0 hrefs_0 ht_z' hrep' hgu' hhwm' (Or.inr rfl)
                            (fun _ => (hokf rfl).1) hm''
                    · sym =>
                        fstep
                        ftactic =>
                          exact hJs _ ⟨h', vs_sub, hfr.trans hfr', hcv_0, hfuel_0, hkh', hd',
                            hlens', hout_0, hrefs_0, ht_z', hrep', hgu', hhwm', hm''⟩
                · ftactic =>
                    have hlens1 : ArrLensOk h sweepVarArrs vs1 :=
                      arrLensOk_set hlens .tarjan_mark tmk' ht_len
                    have hd1 : SweepDenseInvW F0 F_cur h vs1 := sweepDenseInvW_congr hd rfl rfl rfl
                      rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl
                      rfl rfl rfl rfl fun l hl => by
                        rw [show vs1.lit_mark = vs.lit_mark from
                          @ArrVals.get_set_ne vs .tarjan_mark .lit_mark (by decide) tmk']
                        exact hd.lit_marks_clear l hl
                    have hout1 : ∀ a, a ∉ sweepVarArrs → vs1 a = vs₀ a := fun a ha => by
                      rw [show vs1.get a = vs a from @ArrVals.get_set_ne vs .tarjan_mark a
                        (fun he => ha (by subst he; decide)) tmk']
                      exact hout a ha
                    have hrefs1 : arenaClauseRefs vs1.arena h.arena_len.toNat =
                        arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
                      rw [show vs1.arena = vs.arena from
                        @ArrVals.get_set_ne vs .tarjan_mark .arena (by decide) tmk']
                      exact hrefs
                    exact ⟨h, vs1, hfr, hcv, hfuel, hkh, hd1, hlens1, hout1, hrefs1, ht_z,
                      hrep, hgu, hhwm, hm1'⟩
  · sym =>
      fsteps_nogrp; ftactic =>
        exact var_set_tmk_q hQ hfr hcv hfuel hkh hd hlens hout hrefs hrep hgu hhwm ht_len ht_z
          (Or.inr rfl) (fun _ => (hcr20 rfl).1) hm1

private theorem var_after_units_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tick_lim : BitVec 64} {rbit nv : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hEls : Γ.Has "kissat_sweep_dense_substitute" sweepDenseElsSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : ∀ i < 64, i ≠ swpGuHwm → vs.glue_used[i]? = vs₀.glue_used[i]?)
    (hcone : SweepConeOk F_cur h vs nv.toNat) (hrb : rbit.toNat ≤ 64)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarAfterUnitsAst hp tick_lim h.work_stk1 h.tarjan_mark
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64) rbit nv) m := by
  intro L
  unfold swVarAfterUnitsAst
  rw [ArrSet.carve sweepUnitsArrs sweepUnitsArrs_sub_sweepVar sweepVarArrs_nodup
    sweepUnitsArrs_nodup] at hm
  c0_hcall hUnits
  refine ⟨h, F0, F_cur, vs, _, hkh, hd.toCoreInvW,
    arrLensOk_subset sweepUnitsArrs_sub_sweepVar hlens, hcone, hrb, hhwm, by framecalc,
    fun ur h1 vs1 m1 hfr1 hcv1 hfuel1 hb1 hcore1 hlen1 hout1 har1 hws1 hcone1 hhwm1 huns1 hur1
      hm1 => ?_⟩
  have hrefs1 : arenaClauseRefs vs1.arena h1.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
    rw [show h1.arena_len = h.arena_len from hfr1.arena_len, har1]; exact hrefs
  have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 sweepVarArrs vs1 ⋆ R) m1 :=
    var_merge_eq sweepUnitsArrs_sub_sweepVar sweepUnitsArrs_nodup hfr1.hdr.cfg hout1 (by framecalc)
  have hmv_eq : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.hdr.cfg
  have hd1 : SweepDenseInvW F0 F_cur h1 vs1 := hcore1.toDenseInvW fun l hl => by
    rw [show vs1.lit_mark = vs.lit_mark from hout1 .lit_mark (by decide)]
    exact hd.lit_marks_clear l (hmv_eq ▸ hl)
  have hkh1 := sweepKittenHdr_of_frame hkh hb1 hfr1.hdr.cfg
  have hlens1 := arrLensOk_merge hfr1.hdr.cfg hlens hlen1 hout1
  have hout1_0 : ∀ a, a ∉ sweepVarArrs → vs1 a = vs₀ a := fun a ha =>
    (hout1 a fun hmem => ha (sweepUnitsArrs_sub_sweepVar hmem)).trans (hout a ha)
  have hcv1_0 := hcv1.trans hcv; have hfuel1_0 := Nat.le_trans hfuel1 hfuel
  have hrep1 : CongReprInv F_cur (2 * h1.cur_vars.toNat) vs1.repr := by
    rw [hcv1, show vs1.repr = vs.repr from hout1 .repr (by decide)]; exact hrep
  have hgu1 : ∀ i < 64, i ≠ swpGuHwm → vs1.glue_used[i]? = vs₀.glue_used[i]? := fun i hi hne =>
    by rw [show vs1.glue_used = vs.glue_used from hout1 .glue_used (by decide)]; exact hgu i hi hne
  have htmk_sub1 : ∀ u < h₀.cur_vars.toNat, vs1.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs1.work_stk1[k]?.getD 0#32).toNat = u := by
    rw [show vs1.tarjan_mark = vs.tarjan_mark from hout1 .tarjan_mark (by decide), hws1]
    exact htmk_sub
  have hnv_cv1 : nv.toNat ≤ h1.cur_vars.toNat := hcv1 ▸ hcone.nv_le_cv
  have hws_lt1 : ∀ i < nv.toNat, (vs1.work_stk1[i]?.getD 0#32).toNat < h1.cur_vars.toNat :=
    fun i hi => by rw [hws1, hcv1]; exact hcone.cone_lt i hi
  have hws1_eq1 : h1.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr1.hdr.cfg
  have htmk_eq1 : h1.tarjan_mark = h.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr1.hdr.cfg
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← hws1_eq1, ← htmk_eq1]
        exact var_arr_tmk_clear_wp hb1 hlens1 hcv1_0 hnv_cv1 hws_lt1 htmk_sub1 hm1'
          fun tmk' m_end ht_len ht_z hm_end => by
            sym =>
              fstep
              ftactic =>
                exact var_set_tmk_q hQ (hfr.trans hfr1) hcv1_0 hfuel1_0 hkh1 hd1 hlens1 hout1_0
                  hrefs1 hrep1 hgu1 hhwm1.1 ht_len ht_z (Or.inr rfl)
                  (fun _ => huns1 (by assumption)) hm_end
    · ftactic =>
        have hur_le64 : (ur.setWidth 32).toNat ≤ 64 := by
          have h1 := hur1 (by assumption)
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact h1
        rw [ArrSet.carve sweepClassesArrs sweepClassesArrs_sub_sweepVar sweepVarArrs_nodup
          sweepClassesArrs_nodup] at hm1'
        c0_hcall hClasses
        refine ⟨h1, F0, F_cur, vs1, _, hkh1, hd1.cur_level_zero,
          arrLensOk_subset sweepClassesArrs_sub_sweepVar hlens1,
          hd1.witness.ext_sound, hd1.witness.inconsistent_sound, hd1.witness.arena,
          hd1.witness.watches, sweepValsSound_of_core hd1.witness hd1.cur_level_zero, hcone1,
          hur_le64, hhwm1, by framecalc, fun cr h2 vs2 m2 hfr2 hcv2 hwl2 hte2 hpr2 hfuel2 hb2
            hlen2 hout2 hva2 har2 hwv2 hws2 hws1_2 hhwm2 hcr_disj hcr1 hcr20 hinc2 hm2 => ?_⟩
        have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs2 ⋆ R) m2 :=
          var_merge_eq sweepClassesArrs_sub_sweepVar sweepClassesArrs_nodup hfr2.hdr.cfg
            hout2 (by framecalc)
        have hkh2 := sweepKittenHdr_of_frame hkh1 hb2 hfr2.hdr.cfg
        have hlens2 := arrLensOk_merge hfr2.hdr.cfg hlens1 hlen2 hout2
        have hmv2 : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hfr2.hdr.cfg
        have hdm2 : h2.dense_mode = h1.dense_mode := hfr2.dense_mode
        have hd2 : SweepDenseInvW F0 F_cur h2 vs2 := sweepDenseInvW_congr hd1 hcv2
          hfr2.arena_len hwl2 hdm2 hfr2.cur_level_zero hte2 hinc2 hva2
          (hout2 .level (by decide)) (hout2 .reason (by decide)) (hout2 .trail (by decide))
          (hout2 .trail_pos (by decide)) (hout2 .frame_trail (by decide)) har2 hwv2 hws2
          fun l hl => by
            rw [show vs2.lit_mark = vs1.lit_mark from hout2 .lit_mark (by decide)]
            exact hd1.lit_marks_clear l (hmv2 ▸ hl)
        have hrep2 : CongReprInv F_cur (2 * h2.cur_vars.toNat) vs2.repr := by
          rw [hcv2, show vs2.repr = vs1.repr from hout2 .repr (by decide)]; exact hrep1
        have hgu2 : ∀ i < 64, i ≠ swpGuHwm → vs2.glue_used[i]? = vs₀.glue_used[i]? :=
          fun i hi hne => by
            rw [show vs2.glue_used = vs1.glue_used from hout2 .glue_used (by decide)]
            exact hgu1 i hi hne
        have hcfg2 : h.CfgEq h2 := hfr1.hdr.cfg.trans hfr2.hdr.cfg
        have hL_eq : (kittenLayoutOfCap h2.scratch_cap.toNat).mv32 = L.mv32 := by
          have hsc : h2.scratch_cap = h.scratch_cap := by
            exact congrArg FullHdrCfg.scratch_cap hcfg2
          rw [hsc]
        have hsb_eq2 : h2.scratch_buf = h.scratch_buf := by
          exact congrArg FullHdrCfg.scratch_buf hcfg2
        have hws1_eq2 : h2.work_stk1 = h.work_stk1 := by
          exact congrArg FullHdrCfg.work_stk1 hcfg2
        have htmk_eq2 : h2.tarjan_mark = h.tarjan_mark := by
          exact congrArg FullHdrCfg.tarjan_mark hcfg2
        rw [← hsb_eq2, ← hL_eq, ← hws1_eq2, ← htmk_eq2]
        exact var_after_classes_wp cr hEls hQ hb2 hkh2 hd2 hlens2 (hfr.trans (hfr1.trans hfr2))
          (hcv2.trans hcv1_0) (Nat.le_trans hfuel2 hfuel1_0)
          (fun a ha => (hout2 a fun hm => ha (sweepClassesArrs_sub_sweepVar hm)).trans
            (hout1_0 a ha))
          (by rw [show h2.arena_len = h1.arena_len from hfr2.arena_len, har2]; exact hrefs1)
          hrep2 hgu2 hhwm2 hcr_disj hcr1 hcr20 (hcv2 ▸ hnv_cv1)
          (fun i hi => by rw [hws1_2, hcv2]; exact hws_lt1 i hi)
          (by rw [show vs2.tarjan_mark = vs1.tarjan_mark from hout2 .tarjan_mark (by decide),
            hws1_2]; exact htmk_sub1) hm2'

private theorem var_after_cone_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tick_lim : BitVec 64} {nv nc : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSim : Γ.Has "kissat_sweep_simulate" sweepSimSpec)
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hEls : Γ.Has "kissat_sweep_dense_substitute" sweepDenseElsSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hb : SweepHdrBounds h) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : ∀ i < 64, i ≠ swpGuHwm → vs.glue_used[i]? = vs₀.glue_used[i]?)
    (hcone : SweepConeOk F_cur h vs nv.toNat)
    (hhwm_c : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (hhwm_ge2 : 2 ≤ nv.toNat → vs.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      nv.toNat ≤ (vs.glue_used[swpGuHwm]?.getD 0#32).toNat)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarAfterConeAst hp tick_lim h.work_stk1 h.tarjan_mark
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64) nv nc) m := by
  intro L
  have hL := sweep_layout_valid hkh.scr_ge hb.scratch_cap_lt
  have hmv_bds := sweep_maxV_bounds hkh.scr_ge
  have ⟨_, hk32⟩ := classes_k6_base_toNat L hL hmv_bds.2.1
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hk_rd :=
    sweep_scr_k6_read hL (hscr_len.trans (sweep_layout_scrLen hkh.scr_ge).symm) hcone.inv
  have hk6_bd : (1280#32 + L.mv32 <<< 1).toNat + 6 < vs.scratch_buf.length := by
    rw [hk32]; exact hk_rd.1 6 (by decide)
  have hnv_cv : nv.toNat ≤ h.cur_vars.toNat := hcone.nv_le_cv
  have hcone_lt : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat :=
    hcone.cone_lt
  let inconsExit : ∀ hE (vsE : ArrVals) mE, SweepDenseInvW F0 F_cur hE vsE →
      SweepDenseFrame h₀ hE → hE.cur_vars = h₀.cur_vars → hE.fuel.toNat ≤ h₀.fuel.toNat →
      SweepHdrBounds hE → ArrLensOk hE sweepVarArrs vsE →
      (∀ a, a ∉ sweepVarArrs → vsE a = vs₀ a) →
      arenaClauseRefs vsE.arena hE.arena_len.toNat =
        arenaClauseRefs vs₀.arena h₀.arena_len.toNat →
      CongReprInv F_cur (2 * hE.cur_vars.toNat) vsE.repr →
      (∀ i < 64, i ≠ swpGuHwm → vsE.glue_used[i]? = vs₀.glue_used[i]?) →
      KittenHwmClean (kittenLayoutOfCap hE.scratch_cap.toNat)
        (vsE.glue_used[swpGuHwm]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap hE.scratch_cap.toNat) vsE.scratch_buf) →
      (∀ u < h₀.cur_vars.toNat, vsE.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
        ∃ k < nv.toNat, (vsE.work_stk1[k]?.getD 0#32).toNat = u) →
      (∀ i < nv.toNat, (vsE.work_stk1[i]?.getD 0#32).toNat < hE.cur_vars.toNat) →
      nv.toNat ≤ hE.cur_vars.toNat → (cnfOfClauses F_cur).Unsat →
      (Eq (hE.At hp) ⋆ ArrSet hE sweepVarArrs vsE ⋆ R) mE →
      wp Γ Q X (swVarTmkClearAst nv hE.work_stk1 hE.tarjan_mark (swVarInconsRet20Ast hp)) mE :=
    fun hE vsE mE hdE hfrE hcvE hfuelE hbE hlensE houtE hrefsE hrepE hguE hhwmE htmkE hconeE hnvE
      hcur hmE =>
      var_arr_tmk_clear_wp hbE hlensE hcvE hnvE hconeE htmkE hmE fun tmk' m' ht_len ht_z hm' => by
        unfold swVarInconsRet20Ast
        sym =>
          fsteps_nogrp
          ftactic =>
            refine var_set_tmk_q hQ
              (hfrE.trans (sweepDenseFrame_set_inconsistent hdE.cur_level_zero 1#64))
              hcvE hfuelE (sweepKittenHdr_set_inconsistent (sweepKittenHdr_of_frame hkh hbE
                (hfr.hdr.cfg.symm.trans hfrE.hdr.cfg)) 1#64)
              (sweepDenseInvW_congr hdE rfl rfl rfl rfl hdE.cur_level_zero rfl (fun _ => hcur)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl fun l hl => hdE.lit_marks_clear l hl)
              (arrLensOk_congr_hdr rfl hlensE) houtE hrefsE hrepE hguE hhwmE ht_len ht_z
              (Or.inr rfl) (fun _ => hdE.witness.ext_sound.2 hcur) ?_
            rw [show ArrSet (hE.set_inconsistent 1#64) sweepVarArrs (vsE.set .tarjan_mark tmk') =
                ArrSet hE sweepVarArrs (vsE.set .tarjan_mark tmk') from ArrSet.congr_hdr rfl]
            framecalc
  unfold swVarAfterConeAst
  rw [ArrSet.extract (a := .scratch_buf) (by decide)] at hm; dsimp only [arrAtom] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbd6 : L.k6Base + 6 < vs.scratch_buf.length := hk_rd.1 6 (by decide)
        have hbd6' : (1280#32 + L.mv32 <<< 1).toNat + 6 < vs.scratch_buf.length := by
          rw [hk32]; exact hbd6
        have hinc_eq : vs.scratch_buf[(1280#32 + L.mv32 <<< 1).toNat + 6] =
            (kittenStateOfScratch L vs.scratch_buf).incons := by
          have h1 := hk_rd.2.1; rw [List.getElem?_eq_getElem hbd6, Option.getD_some] at h1
          exact (Option.some.inj (by
            rw [← List.getElem?_eq_getElem hbd6', hk32, List.getElem?_eq_getElem hbd6])).trans h1
        have hk32' :
            (1280 + 2 * L.mv32.toNat) % 2 ^ 32 + 6 = (1280#32 + L.mv32 <<< 1).toNat + 6 := by
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
          simp only [show (1280#32).toNat = 1280 from rfl, Nat.shiftLeft_eq, Nat.pow_one,
            Nat.add_mod_mod, Nat.mul_comm L.mv32.toNat 2]
        have hinc_k6 : (kittenStateOfScratch L vs.scratch_buf).incons ≠ 0#32 := by
          rw [← hinc_eq]
          simpa only [hk32'] using (‹_› : vs.scratch_buf[(1280 + 2 * L.mv32.toNat) % 2 ^ 32 + 6]'
            (by rw [hk32']; exact hbd6') ≠ 0#32)
        have hm_full : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m := by
          rw [ArrSet.extract (a := .scratch_buf) (by decide)]; dsimp only [arrAtom]; framecalc
        exact inconsExit h vs _ hd hfr hcv hfuel hb hlens hout hrefs hrep hgu hhwm_c htmk_sub
          hcone_lt hnv_cv (coneModelSet_unsat_of_empty (hcone.inv.clauses.incons_ok hinc_k6))
          hm_full
    · ftactic =>
        have hm' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m := by
          rw [ArrSet.extract (a := .scratch_buf) (by decide)]; dsimp only [arrAtom]; framecalc
        refine wp_join0 (fun mJ => mJ = m) ?_ ?_
        · intro _Js _m' rfl; rw [Blocks.get_here]
          exact var_arr_tmk_clear_wp hb hlens hcv hnv_cv hcone_lt htmk_sub hm'
            fun tmk' m' ht_len ht_z hm1 => by
              sym =>
                fstep
                ftactic =>
                  exact var_set_tmk_q hQ hfr hcv hfuel hkh hd hlens hout hrefs hrep hgu hhwm_c
                    ht_len ht_z (Or.inl rfl) (fun he => by cases he) hm1
        · intro _Js hJs
          sym =>
            fsteps_nogrp
            · ftactic => exact rfl
            · ftactic => exact rfl
            · ftactic =>
                have hnv_ge2 : 2 ≤ nv.toNat := Nat.le_of_not_lt (by assumption)
                have hhwm1 : SweepHwmOk h vs.glue_used vs.scratch_buf :=
                  ⟨hhwm_c, (hhwm_ge2 hnv_ge2).elim (fun h => Or.inl h) fun hle => Or.inr (by
                    rw [hcone.nv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt]; exact hle)⟩
                rw [ArrSet.carve sweepSimArrs sweepSimArrs_sub_sweepVar sweepVarArrs_nodup
                  sweepSimArrs_nodup] at hm'
                c0_hcall hSim
                refine ⟨h, F_cur, vs, _, hkh, arrLensOk_subset sweepSimArrs_sub_sweepVar hlens,
                  hcone, hhwm1, by framecalc, fun rbit fuel2 sig2 scr2 m2 hlen_sig hlen_scr hfuel2
                    hcone2 hhwm2 huns2 hrb2 hm2 => ?_⟩
                let h2 := h.set_fuel fuel2
                let vs2 := { vs with sim_sig := sig2, scratch_buf := scr2 }
                have hout2 : ∀ a, a ∉ sweepSimArrs → vs2 a = vs a := fun a ha => by
                  cases a <;> first | exact absurd (by decide : _ ∈ sweepSimArrs) ha | rfl
                have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs2 ⋆ R) m2 :=
                  var_merge_eq (h := h) (h' := h2) sweepSimArrs_sub_sweepVar sweepSimArrs_nodup
                    (rfl : h.CfgEq h2) hout2 (by framecalc)
                have hfr2 : SweepDenseFrame h₀ h2 := hfr.trans (sweepDenseFrame_set_fuel
                  hd.cur_level_zero fuel2)
                have hb2 := sweepHdrBounds_set_fuel hb fuel2
                have hkh2 := sweepKittenHdr_set_fuel hkh fuel2
                have hd2 : SweepDenseInvW F0 F_cur h2 vs2 := sweepDenseInvW_congr hd rfl rfl rfl rfl
                  hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl fun l hl => hd.lit_marks_clear l hl
                have hlens2 : ArrLensOk h2 sweepVarArrs vs2 :=
                  arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr rfl hlens) .sim_sig sig2
                    hlen_sig) .scratch_buf scr2 hlen_scr
                have hout2_0 : ∀ a, a ∉ sweepVarArrs → vs2 a = vs₀ a := fun a ha =>
                  (hout2 a fun hm => ha (sweepSimArrs_sub_sweepVar hm)).trans (hout a ha)
                have hrep2 : CongReprInv F_cur (2 * h2.cur_vars.toNat) vs2.repr := hrep
                have hgu2 : ∀ i < 64, i ≠ swpGuHwm →
                    vs2.glue_used[i]? = vs₀.glue_used[i]? := hgu
                have htmk_sub2 : ∀ u < h₀.cur_vars.toNat, vs2.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
                    ∃ k < nv.toNat, (vs2.work_stk1[k]?.getD 0#32).toNat = u := htmk_sub
                have hfuel2_0 : h2.fuel.toNat ≤ h₀.fuel.toNat := Nat.le_trans hfuel2 hfuel
                have hws_h2 : h.work_stk1 = h2.work_stk1 := rfl
                have htmk_h2 : h.tarjan_mark = h2.tarjan_mark := rfl
                have hsb_h2 : h.scratch_buf = h2.scratch_buf := rfl
                have hsc_h2 : (kittenLayoutOfCap h.scratch_cap.toNat).mv32 =
                    (kittenLayoutOfCap h2.scratch_cap.toNat).mv32 := rfl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [hws_h2, htmk_h2]
                      exact inconsExit h2 vs2 m2 hd2 hfr2 hcv hfuel2_0 hb2 hlens2 hout2_0 hrefs
                        hrep2 hgu2 hhwm2.1 htmk_sub2 hcone2.cone_lt hcone2.nv_le_cv
                        (huns2 (by assumption)) hm2'
                  · ftactic =>
                      rw [hws_h2, htmk_h2]
                      exact var_arr_tmk_clear_wp hb2 hlens2 hcv hcone2.nv_le_cv
                        hcone2.cone_lt htmk_sub2 hm2' fun tmk' m' ht_len ht_z hm_end => by
                          sym =>
                            fstep
                            ftactic =>
                              exact var_set_tmk_q hQ hfr2 hcv hfuel2_0 hkh2 hd2 hlens2 hout2_0
                                hrefs hrep2 hgu2 hhwm2.1 ht_len ht_z (Or.inl rfl)
                                (fun he => by cases he) hm_end
                  · ftactic =>
                      rw [hws_h2, htmk_h2, hsb_h2, hsc_h2]
                      exact var_after_units_wp hUnits hClasses hEls hQ hkh2 hd2
                        hlens2 hfr2 hcv hfuel2_0 hout2_0 hrefs hrep2 hgu2 hcone2
                        (hrb2 (by assumption)) hhwm2 htmk_sub2 hm2'

private theorem list_nodup_len_le {xs ys : List Nat} (hx : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    have hat : a ∈ ys := hsub a (by simp)
    obtain ⟨ha_nt, hnd_t⟩ := List.nodup_cons.mp hx
    have hsub' : ∀ b ∈ t, b ∈ ys.erase a := fun b hb =>
      (List.mem_erase_of_ne (fun hba => ha_nt (by subst hba; exact hb))).mpr
        (hsub b (by simp [hb]))
    have hlen := ih hnd_t hsub'
    rw [List.length_erase_of_mem hat] at hlen
    have hy_pos : 0 < ys.length := List.length_pos_of_mem hat
    simp only [List.length_cons]; omega

private theorem list_range_map_nodup (n : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih fun i j hi hj => hinj i j (by omega) (by omega), by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map, List.mem_range] at hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨i, hi, rfl⟩ := hx; subst hy
    exact absurd (hinj i k (by omega) (by omega) hxy) (by omega)

private theorem cone_trail_end_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {vs0 vs1 : ArrVals}
    (hd0 : SweepDenseInvW F0 F_cur h vs0) (hd1 : SweepDenseInvW F0 F_cur h1 vs1)
    (hcv1 : h1.cur_vars = h.cur_vars) (hva1 : vs1.values = vs0.values) :
    h1.trail_end = h.trail_end := by
  let f : Nat → Nat := fun i => (vs0.trail[i]?.getD 0#32).toNat
  let g : Nat → Nat := fun i => (vs1.trail[i]?.getD 0#32).toNat
  let L0 := (List.range h.trail_end.toNat).map f
  let L1 := (List.range h1.trail_end.toNat).map g
  have hf_inj : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat → f i = f j → i = j :=
    fun i j hi hj heq => hd0.witness.trail_vars_nodup i j hi hj (by simp only [f, heq])
  have hg_inj : ∀ i j, i < h1.trail_end.toNat → j < h1.trail_end.toNat → g i = g j → i = j :=
    fun i j hi hj heq => hd1.witness.trail_vars_nodup i j hi hj (by simp only [g, heq])
  have hnd0 : L0.Nodup := list_range_map_nodup _ f hf_inj
  have hnd1 : L1.Nodup := list_range_map_nodup _ g hg_inj
  have hsub01 : ∀ x ∈ L0, x ∈ L1 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    have hlt := hd0.witness.trail_lits_lt i hi
    have hv1 : vs1.values[(f i)]?.getD 0#8 = 1#8 := by
      rw [hva1]; exact (hd0.witness.vals_true_iff _ hlt).mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hgj⟩ := (hd1.witness.vals_true_iff _ (hcv1 ▸ hlt)).mp hv1
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hgj⟩
  have hsub10 : ∀ x ∈ L1, x ∈ L0 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hj
    have hlt := hd1.witness.trail_lits_lt j hj
    have hv0 : vs0.values[(g j)]?.getD 0#8 = 1#8 := by
      rw [← hva1]; exact (hd1.witness.vals_true_iff _ hlt).mpr ⟨j, hj, rfl⟩
    obtain ⟨i, hi, hfi⟩ := (hd0.witness.vals_true_iff _ (hcv1 ▸ hlt)).mp hv0
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hfi⟩
  have hlen01 := list_nodup_len_le hnd0 hsub01
  have hlen10 := list_nodup_len_le hnd1 hsub10
  simp only [L0, L1, List.length_map, List.length_range] at hlen01 hlen10
  exact BitVec.eq_of_toNat_eq (by omega)

private theorem sweepDenseInvW_of_cone_merge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {vs0 vs1 vs1' : ArrVals}
    (hd0 : SweepDenseInvW F0 F_cur h vs0) (hd1 : SweepDenseInvW F0 F_cur h1 vs1)
    (hcv1 : h1.cur_vars = h.cur_vars) (hal1 : h1.arena_len = h.arena_len)
    (hdm1 : h1.dense_mode = h.dense_mode)
    (hva : vs1'.values = vs0.values) (hva1 : vs1.values = vs0.values)
    (har : vs1'.arena = vs1.arena) (har1 : vs1.arena = vs0.arena)
    (hwv : vs1'.watch_vec = vs1.watch_vec)
    (hws : vs1'.watch_stk = vs1.watch_stk) (hlv : vs1'.level = vs0.level)
    (hrs : vs1'.reason = vs0.reason) (htr : vs1'.trail = vs0.trail)
    (htp : vs1'.trail_pos = vs0.trail_pos) (hft : vs1'.frame_trail = vs0.frame_trail)
    (hlm : ∀ l < 2 * h1.max_vars.toNat, vs1'.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvW F0 F_cur h1 vs1' := by
  have hte1 := cone_trail_end_eq hd0 hd1 hcv1 hva1
  have hcl1 : h1.cur_level.toNat = 0 := by rw [hd1.cur_level_zero]; rfl
  have hcl0 : h.cur_level.toNat = 0 := by rw [hd0.cur_level_zero]; rfl
  have hw0 := hd0.witness
  have hw1 := hd1.witness
  refine
    { witness :=
        { ext_sound := hw1.ext_sound
          inconsistent_sound := hw1.inconsistent_sound
          arena := by rw [har]; exact hw1.arena
          watches := by rw [har, hwv, hws]; exact hw1.watches
          cur_level_le := hw1.cur_level_le
          trail_lits_lt := fun i hi => by rw [htr, hcv1]; exact hw0.trail_lits_lt i (hte1 ▸ hi)
          trail_vars_nodup := fun i j hi hj heq => by
            rw [htr] at heq; exact hw0.trail_vars_nodup i j (hte1 ▸ hi) (hte1 ▸ hj) heq
          vals_domain := fun l hl => by rw [hva]; exact hw0.vals_domain l (hcv1 ▸ hl)
          vals_true_iff := fun l hl => by
            rw [hva, htr, hte1]; exact hw0.vals_true_iff l (hcv1 ▸ hl)
          vals_false_iff := fun l hl => by
            rw [hva, htr, hte1]; exact hw0.vals_false_iff l (hcv1 ▸ hl)
          lvl_le := fun i hi => by
            rw [hlv, htr, hcl1]
            have h0 := hw0.lvl_le i (hte1 ▸ hi); rw [hcl0] at h0; exact h0
          dec_earliest := fun l j hj1 hj2 heq hpos => by
            rw [hlv, htr] at heq; rw [hlv, hrs, htr] at hpos
            exact hw0.dec_earliest l j (hte1 ▸ hj1) (hte1 ▸ hj2) heq hpos
          levels_inhabited := fun l h1l hle => by omega
          level0_sound := fun i hi hli => by
            rw [htr]; rw [hlv, htr] at hli; exact hw0.level0_sound i (hte1 ▸ hi) hli
          trail_pos_inv := fun i hi => by
            rw [htp, htr]; exact hw0.trail_pos_inv i (hte1 ▸ hi)
          level0_rsn_none := fun i hi hli => by
            rw [hrs, htr]; rw [hlv, htr] at hli; exact hw0.level0_rsn_none i (hte1 ▸ hi) hli
          frame_trail_lt := fun l hl => by
            rw [hft, hte1]; exact hw0.frame_trail_lt l (by omega)
          frame_trail_mono := fun l1 l2 h12 hl2 => by
            rw [hft]; exact hw0.frame_trail_mono l1 l2 h12 (by omega)
          frame_trail_before_lt := fun l h1l hl => by omega
          reason_inv := fun i hi hne => by
            rw [hrs, htr] at hne; rw [hlv, hrs, htr, hcv1, har, har1, hal1]
            exact hw0.reason_inv i (hte1 ▸ hi) hne
          reason_lit_mem := fun i hi hne => by
            rw [hrs, htr] at hne; rw [hrs, htr, har, har1]
            exact hw0.reason_lit_mem i (hte1 ▸ hi) hne
          srch_ok := by rw [har]; exact hw1.srch_ok }
      cur_level_zero := hd1.cur_level_zero
      lit_marks_clear := hlm
      arena_nodup := by rw [har]; exact hd1.arena_nodup
      dense_nz := by rw [hdm1]; exact hd0.dense_nz }

public theorem kissat_sweep_variable_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hCone : Γ.Has "kissat_sweep_add_cone" sweepConeSpec)
    (hSim : Γ.Has "kissat_sweep_simulate" sweepSimSpec)
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hEls : Γ.Has "kissat_sweep_dense_substitute" sweepDenseElsSpec) :
    ∀ args m Q X, sweepVarSpec args m Q X → Func.wp Γ kissat_sweep_variable_body args m Q X := by
  rintro ⟨hp, root_v, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hkh, hd, hlens, hroot, htmk_z, hrep, hhwm, hm, hQ⟩
  have hrfl : kissat_sweep_variable_body Val Cont (hp, root_v, tick_lim, ()) =
      swVarTopAst hp root_v tick_lim := by set_option maxRecDepth 4096 in rfl
  rw [Func.wp, hrfl]; unfold swVarTopAst
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hb := hkh.toBounds; have hL := sweep_layout_valid hkh.scr_ge hb.scratch_cap_lt
  have hmv_bds := sweep_maxV_bounds hkh.scr_ge
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Proofs.Kitten.kittenLayout_mv32_toNat hL,
        hmv_bds.2.2, Nat.mod_eq_of_lt (by have := hmv_bds.2.1; omega),
        Nat.mod_eq_of_lt (by have := hmv_bds.2.1; omega)])
  have hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    rw [hmv_eq]; intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [Proofs.Kitten.kittenLayout_mv32_toNat hL, hmv_bds.2.2] at h1
    have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [h0n] at h1; have := hmv_bds.1; omega
  have hrl_lt : (root_v <<< 1 : BitVec 32).toNat < 2 * h.cur_vars.toNat := by
    have hcv_le := hb.dense.cur_vars_le; have hmx := hb.dense.max_vars_lt; unfold dimacsBound at hmx
    rw [bv32_shl1_0 (by omega)]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV; dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [sweepVar_carve_repr h vs] at hm
          c0_hcall hFind
          refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr, _, hrep, hrl_lt, by framecalc,
            fun r0 repr0 m0 hrep0_len hrep0 _ _ _ hm0 => ?_⟩
          let vs0 := vs.set .repr repr0
          have hm0' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs0 ⋆ R) m0 :=
            sweepVar_set_repr_mem (sep_cast hm0 (by ac_rfl))
          have hd0 : SweepDenseInvW F0 F_cur h vs0 := sweepDenseInvW_congr hd rfl rfl rfl rfl
            hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl
            rfl rfl fun l hl => by
              rw [show vs0.lit_mark = vs.lit_mark from
                @ArrVals.get_set_ne vs .repr .lit_mark (by decide) repr0]
              exact hd.lit_marks_clear l hl
          have hlens0 : ArrLensOk h sweepVarArrs vs0 :=
            arrLensOk_set hlens .repr repr0 (hrep0_len.trans (hlens .repr (by decide)))
          have hout0 : ∀ a, a ∉ sweepVarArrs → vs0 a = vs a := fun a ha =>
            @ArrVals.get_set_ne vs .repr a (fun he => ha (by subst he; decide)) repr0
          have htmk0 : SweepTmkZero h.cur_vars.toNat vs0.tarjan_mark := fun v hv => by
            rw [show vs0.tarjan_mark = vs.tarjan_mark from
              @ArrVals.get_set_ne vs .repr .tarjan_mark (by decide) repr0]
            exact htmk_z v hv
          have hgu0 : vs0.glue_used = vs.glue_used := rfl
          have hhwm0 : KittenHwmClean L (vs0.glue_used[swpGuHwm]?.getD 0#32)
              (kittenStateOfScratch L vs0.scratch_buf) := hhwm
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 1#64 h vs0 m0 (SweepDenseFrame.refl hd.cur_level_zero) rfl
                  (Nat.le_refl _) hkh hd0 hlens0 hout0 rfl htmk0 hrep0 (fun _ _ _ => rfl) hhwm0
                  (Or.inl rfl) (fun he => by cases he) hm0'
            · ftactic =>
                rw [ArrSet.carve sweepConeArrs sweepConeArrs_sub_sweepVar sweepVarArrs_nodup
                  sweepConeArrs_nodup] at hm0'
                c0_hcall hCone
                refine ⟨h, F0, F_cur, vs0, _, hb, hkh.scr_ge, hd0,
                  arrLensOk_subset sweepConeArrs_sub_sweepVar hlens0, hroot, htmk0, hhwm0,
                  by framecalc,
                  fun pk h1 vs1 m1 heq_h _ hva1 hfl1 hwv1 har1 hws1 hd1 hlen1 hcone1 _ _
                    hgu1 hhwm1 hhw_ge2 htmk1 hm1 => ?_⟩
                subst h1
                obtain ⟨hm1', h1_in, h1_out⟩ := arrSet_merge_call sweepConeArrs_sub_sweepVar
                  sweepVarArrs_nodup sweepConeArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs1)
                  (R := R) (m := m1) (by framecalc)
                let vs1' := ArrVals.ofFn fun a =>
                  if a ∈ sweepConeArrs then vs1 a else vs0 a
                have hkh1 := hkh
                have hlens1 : ArrLensOk h sweepVarArrs vs1' :=
                  arrLensOk_merge rfl hlens0 (fun a ha => by
                    rw [show vs1'.get a = vs1.get a from h1_in a ha]; exact hlen1 a ha) h1_out
                have hd1' : SweepDenseInvW F0 F_cur h vs1' := sweepDenseInvW_of_cone_merge
                  hd0 hd1 rfl rfl rfl
                  ((h1_in .values (by decide)).trans hva1) hva1
                  (h1_in .arena (by decide)) har1 (h1_in .watch_vec (by decide))
                  (h1_in .watch_stk (by decide)) (h1_out .level (by decide))
                  (h1_out .reason (by decide)) (h1_out .trail (by decide))
                  (h1_out .trail_pos (by decide)) (h1_out .frame_trail (by decide)) fun l hl => by
                    rw [show vs1'.lit_mark = vs0.lit_mark from h1_out .lit_mark (by decide)]
                    exact hd0.lit_marks_clear l hl
                have hout1 : ∀ a, a ∉ sweepVarArrs → vs1' a = vs a := fun a ha =>
                  (h1_out a fun hm => ha (sweepConeArrs_sub_sweepVar hm)).trans (hout0 a ha)
                have hrep1 : CongReprInv F_cur (2 * h.cur_vars.toNat) vs1'.repr := by
                  rw [show vs1'.repr = vs0.repr from h1_out .repr (by decide)]
                  exact hrep0
                have hgu1' : ∀ i < 64, i ≠ swpGuHwm →
                    vs1'.glue_used[i]? = vs.glue_used[i]? := fun i hi hne => by
                  rw [show vs1'.glue_used = vs1.glue_used from h1_in .glue_used (by decide)]
                  exact hgu1 i hi hne
                have hcone1' : SweepConeOk F_cur h vs1' (pk &&& 0xFFFF#64).toNat :=
                  sweepConeOk_congr hcone1 rfl rfl (h1_in .work_stk1 (by decide))
                    (by rw [show vs1'.scratch_buf = vs1.scratch_buf from
                          h1_in .scratch_buf (by decide)]; exact hcone1.inv)
                    (by rw [show vs1'.scratch_buf = vs1.scratch_buf from
                          h1_in .scratch_buf (by decide)]; exact hcone1.nv_eq)
                let nv : BitVec 32 := (pk &&& 0xFFFF#64).setWidth 32
                let nc : BitVec 32 := (pk >>> 16).setWidth 32
                have hnv_eq : nv.toNat = (pk &&& 0xFFFF#64).toNat := by
                  dsimp only [nv]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
                    have h1 := hcone1'.nv_le_maxV
                    have h2 := sweep_maxV_bounds hkh1.scr_ge
                    change _ < 2 ^ 32; omega)]
                have hcone1'' : SweepConeOk F_cur h vs1' nv.toNat := by
                  rw [hnv_eq]; exact hcone1'
                have hhwm_c1 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
                    (vs1'.glue_used[swpGuHwm]?.getD 0#32) (kittenStateOfScratch
                      (kittenLayoutOfCap h.scratch_cap.toNat) vs1'.scratch_buf) := by
                  rw [show vs1'.glue_used = vs1.glue_used from h1_in .glue_used (by decide),
                    show vs1'.scratch_buf = vs1.scratch_buf from
                      h1_in .scratch_buf (by decide)]; exact hhwm1
                have hhwm_ge2' : 2 ≤ nv.toNat → vs1'.glue_used[swpGuHwm]? =
                    some 0xFFFFFFFF#32 ∨
                    nv.toNat ≤ (vs1'.glue_used[swpGuHwm]?.getD 0#32).toNat := fun hge => by
                  rw [show vs1'.glue_used = vs1.glue_used from h1_in .glue_used (by decide),
                    hnv_eq]; exact hhw_ge2 (hnv_eq ▸ hge)
                have htmk1' : ∀ u < h.cur_vars.toNat,
                    vs1'.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
                    ∃ k < nv.toNat, (vs1'.work_stk1[k]?.getD 0#32).toNat = u :=
                  fun u hu hne => by
                    rw [show vs1'.tarjan_mark = vs1.tarjan_mark from
                          h1_in .tarjan_mark (by decide),
                        show vs1'.work_stk1 = vs1.work_stk1 from
                          h1_in .work_stk1 (by decide), hnv_eq] at *
                    exact htmk1 u hu hne
                have hrefs1' : arenaClauseRefs vs1'.arena h.arena_len.toNat =
                    arenaClauseRefs vs.arena h.arena_len.toNat := by
                  rw [show vs1'.arena = vs1.arena from h1_in .arena (by decide), har1]; rfl
                clear hm1
                sym =>
                  fsteps_nogrp; ftactic =>
                    rw [hmv_eq]
                    exact var_after_cone_wp hSim hUnits hClasses hEls hQ hb hkh hd1' hlens1
                      (SweepDenseFrame.refl hd.cur_level_zero) rfl (Nat.le_refl _) hout1
                      hrefs1' hrep1 hgu1' hcone1'' hhwm_c1 hhwm_ge2' htmk1' hm1'

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
