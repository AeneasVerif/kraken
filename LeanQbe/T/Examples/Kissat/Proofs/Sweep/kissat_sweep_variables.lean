/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Bytes

/-! # FrameCalc WP Soundness for `kissat_sweep_variables` (`Proofs.Sweep`) -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Pure C0 AST Shorthands -/

section SwVarsAst
open LeanQbe.T.Arg (var imm)
open LeanQbe.T.Expr (load store jnz jump group)

private noncomputable abbrev swVarsClampAst
    (c0 : Val i32) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
    swC32 .ugt (var c0) (imm 5) fun p => jnz (var p.1) (jump Js.1 (imm 5, ()))
      (jump Js.1 (var c0, ()))

private noncomputable abbrev swVarsVal032Ast
    (vals : Val i64) (v : Val i32) (ky kn : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swShl32 (var v) (imm 1) fun ps => swZ32 (var ps.1) fun pz => swA64 (var vals) (var pz.1)
    fun pa => load i8 (var pa.1) fun ld => swTr8 (imm 0) fun z0 => swSx8 (var ld) fun sld =>
    swSx8 (var z0.1) fun sz => swC32 .eq (var sld.1) (var sz.1) fun pc => jnz (var pc.1) ky kn

private noncomputable abbrev swVarsClrSweep32Ast
    (fl : Val i64) (v : Val i32) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swOff4 (var fl) (var v) fun pf1 => swLoad32 (var fl) (var v) fun ld =>
    swNot32 (imm 1024) fun mn => swN32 (var ld) (var mn.1) fun nv =>
    store (t := i32) (var nv.1) (var pf1.1) cont

private noncomputable abbrev swVarsActiveUnasgnAst (fl vals : Val i64) (v : Val i32)
    (ky kn : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (var fl) (var v) fun ldf => swN32 (var ldf) (imm 1) fun pa =>
    swC32 .ne (var pa.1) (imm 0) fun pne => jnz (var pne.1) (swVarsVal032Ast vals v ky kn) kn

end SwVarsAst

private c0_subexpr_slice! swVarsTopSlice from kissat_sweep_variables_body at []
  cut [k at [to_jnz 3, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, letSkip 2]]
private c0_subexpr! swVarsInitSchedSub from kissat_sweep_variables_body at
  [to_jnz 3, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, letSkip 2]
private c0_subexpr_slice! swVarsInitSchedSlice from swVarsInitSchedSub at []
  cut [k at [to_group, body 0, to_jnz, jnzF, to_group]]
private c0_subexpr! swVarsLoadSchedSub from swVarsInitSchedSub at [to_group, body 0, to_jnz, jnzF,
  to_group]
private c0_subexpr_slice! swVarsLoadSchedSlice from swVarsLoadSchedSub at []
  cut [k at [body 0, to_jnz, jnzF, to_call "kissat_sweep_collect_candidates"]]
private c0_subexpr! swVarsCollectSub from swVarsLoadSchedSub at [body 0, to_jnz, jnzF,
  to_call "kissat_sweep_collect_candidates"]
private c0_subexpr_slice! swVarsCollectSlice from swVarsCollectSub at []
  cut [k at [to_group, body 0, to_jnz, jnzF]]
private c0_subexpr! swVarsMarkIncSub from swVarsCollectSub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr_slice! swVarsMarkIncSlice from swVarsMarkIncSub at []
  cut [k at [body 0, body 0]]
private c0_subexpr! swVarsInitReprSub from swVarsMarkIncSub at [body 0, body 0]
private c0_subexpr_slice! swVarsInitReprSlice from swVarsInitReprSub at []
  cut [k at [to_group, body 0, to_jnz, jnzF, to_group, body 0]]
private c0_subexpr! swVarsMainLoopSub from swVarsInitReprSub at [to_group, body 0, to_jnz, jnzF,
  to_group, body 0]
private c0_subexpr_slice! swVarsMainLoopSlice from swVarsMainLoopSub at []
  cut [k_post at [body 0],
       k_body at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz,
         jnzT, to_jnz, jnzT, to_jnz, jnzF]]
private c0_subexpr! swVarsPostSub from swVarsMainLoopSub at [body 0]
private c0_subexpr_slice! swVarsPostSlice from swVarsPostSub at []
  cut [k at [to_jnz, jnzF, to_group, body 0, body 0, to_group]]
private c0_subexpr! swVarsPostEndSub from swVarsPostSub at [to_jnz, jnzF, to_group, body 0, body 0,
  to_group]
private c0_subexpr! swVarsMainBodySub from swVarsMainLoopSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz,
    jnzT, to_jnz, jnzF]
private c0_subexpr_slice! swVarsMainBodySlice from swVarsMainBodySub at []
  cut [k at [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, body 0, to_group, entry, to_jnz, jnzT,
    to_group]]
private c0_subexpr! swVarsEqSchedSub from swVarsMainBodySub at
  [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, body 0, to_group, entry, to_jnz, jnzT, to_group]

private noncomputable def swVarsPostEndAst (gu cv fl swept_cnt : Val i64) : Expr Val Cont [i64] :=
  swVarsPostEndSub gu cv fl swept_cnt

private noncomputable def swVarsPostAst (hp gu cv fl vals sw_next swp_sched swept_cnt : Val i64) :
    Expr Val Cont [i64] :=
  swVarsPostSlice hp gu fl vals sw_next swp_sched (swVarsPostEndAst gu cv fl swept_cnt)

private noncomputable def swVarsEqSchedAst (hp cv fl vals rp nlits eqb : Val i64) (neq : Val i32)
    (J_next : Cont []) : Expr Val Cont [i64] :=
  swVarsEqSchedSub hp cv fl vals rp nlits eqb (J_next, ()) neq

private noncomputable def swVarsMainBodyAst (hp cv fl vals rp nlits k_ptr eqb rt0 tot_ticks
  swept_cnt : Val i64)
    (v : Val i32) (J_loop : Cont [i64, i64]) : Expr Val Cont [i64] :=
  swVarsMainBodySlice hp fl vals k_ptr rt0 (J_loop, ()) tot_ticks swept_cnt v
    (fun J_next neq => swVarsEqSchedAst hp cv fl vals rp nlits eqb neq J_next.1)

private noncomputable def swVarsMainLoopAst (hp gu cv fl vals sw_next swp_sched rp nlits k_ptr eqb
  rt0 : Val i64)
    : Expr Val Cont [i64] :=
  swVarsMainLoopSlice hp gu cv rt0
    (fun swept_cnt => swVarsPostAst hp gu cv fl vals sw_next swp_sched swept_cnt)
    (fun J_loop tot_ticks swept_cnt v =>
      swVarsMainBodyAst hp cv fl vals rp nlits k_ptr eqb rt0 tot_ticks swept_cnt v J_loop.1)

private noncomputable def swVarsInitReprAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv
  : Val i32) :
    Expr Val Cont [i64] :=
  swVarsInitReprSlice hp tlim mv cv
    (fun rp nlits k_ptr eqb rt0 =>
      swVarsMainLoopAst hp gu cv fl vals sw_next swp_sched rp nlits k_ptr eqb rt0)

private noncomputable def swVarsMarkIncAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv :
  Val i32) :
    Expr Val Cont [i64] :=
  swVarsMarkIncSlice gu cv fl sw_next (swVarsInitReprAst hp tlim gu cv fl vals sw_next swp_sched mv)

private noncomputable def swVarsCollectAst (hp tlim gu cv fl vals sw_next swp_sched : Val i64) (mv :
  Val i32) :
    Expr Val Cont [i64] :=
  swVarsCollectSlice hp (swVarsMarkIncAst hp tlim gu cv fl vals sw_next swp_sched mv)

private noncomputable def swVarsLoadSchedAst (hp tlim gu cv fl vals mo sw_prev sw_next swp_sched :
  Val i64)
    (mv slen : Val i32) : Expr Val Cont [i64] :=
  swVarsLoadSchedSlice hp gu cv fl vals mo sw_prev sw_next swp_sched slen
    (swVarsCollectAst hp tlim gu cv fl vals sw_next swp_sched mv)

private noncomputable def swVarsInitSchedAst (hp tlim gu cv fl vals mo : Val i64) (mv : Val i32) :
    Expr Val Cont [i64] :=
  swVarsInitSchedSlice hp gu cv
    (fun sw_prev sw_next swp_sched slen =>
      swVarsLoadSchedAst hp tlim gu cv fl vals mo sw_prev sw_next swp_sched mv slen)

private noncomputable def swVarsTopAst (hp budget tlim : Val i64) : Expr Val Cont [i64] :=
  swVarsTopSlice hp budget tlim
    (fun gu mv cv fl vals mo => swVarsInitSchedAst hp tlim gu cv fl vals mo mv)

set_option maxRecDepth 8192 in
private theorem swVarsTopAst_rfl (hp budget tlim : BitVec 64) :
    kissat_sweep_variables_body Val Cont (hp, budget, tlim, ()) =
      swVarsTopAst hp budget tlim :=
  rfl

attribute [irreducible] swVarsPostEndAst swVarsPostAst swVarsEqSchedAst swVarsMainBodyAst
  swVarsMainLoopAst swVarsInitReprAst swVarsMarkIncAst swVarsCollectAst swVarsLoadSchedAst
  swVarsInitSchedAst swVarsTopAst
private theorem wp_expr_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e₁ e₂ : Expr Val Cont rs} {m : Mem 64} (he : e₁ = e₂) (h : wp Γ Q X e₂ m) :
    wp Γ Q X e₁ m := he ▸ h

/-! ## 2. Pure, Region & Framing Helpers -/

private abbrev VarsF0 := CNF Nat × List Nat
private abbrev VarsMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop := (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R) m
private abbrev VarsHwm (h : FullHdr) (vs : ArrVals) : Prop := KittenHwmClean
  (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
  (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
private abbrev VarsPost (F0 : VarsF0) (h₀ : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), SweepDenseFrame h₀ h' →
    h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat → SweepHdrGeom h' hp →
    SweepDenseInv F0.1 h' vs' → ArrLensOk h' sweepVarsArrs vs' →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = F0.2 →
    SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
    (vs'.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.1.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' → Q (r, ()) m'
private def VarsCtx (Γ : Env) (F0 : VarsF0) (h₀ : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  Γ.Has "kissat_dense_propagate" densePropagateSpec ∧
  Γ.Has "kissat_count_occurrences" countOccurrencesSpec ∧
  Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec ∧
  Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec ∧
  Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec ∧
  Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec ∧
  Γ.Has "kissat_sweep_variable" sweepVarSpec ∧
  Γ.Has "kissat_congruence_find" congFindSpec ∧
  VarsPost F0 h₀ hp R Q ∧ SweepHdrGeom h₀ hp
private theorem VarsCtx.dp {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_dense_propagate" densePropagateSpec := c.1
private theorem VarsCtx.occ {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_count_occurrences" countOccurrencesSpec := c.2.1
private theorem VarsCtx.sIn {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec := c.2.2.1
private theorem VarsCtx.sOut {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec := c.2.2.2.1
private theorem VarsCtx.sNext {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec := c.2.2.2.2.1
private theorem VarsCtx.cands {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec := c.2.2.2.2.2.1
private theorem VarsCtx.var {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_sweep_variable" sweepVarSpec := c.2.2.2.2.2.2.1
private theorem VarsCtx.find {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    Γ.Has "kissat_congruence_find" congFindSpec := c.2.2.2.2.2.2.2.1
private theorem VarsCtx.post {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    VarsPost F0 h₀ hp R Q := c.2.2.2.2.2.2.2.2.1
private theorem VarsCtx.geom {Γ F0 h₀ hp R Q} (c : VarsCtx Γ F0 h₀ hp R Q) :
    SweepHdrGeom h₀ hp := c.2.2.2.2.2.2.2.2.2
private def VarsState (F0 : VarsF0) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h₀ h : FullHdr) (vs : ArrVals) : Prop :=
  SweepDenseFrame h₀ h ∧ h.cur_vars = h₀.cur_vars ∧ h.fuel.toNat ≤ h₀.fuel.toNat ∧
  SweepKittenHdr h hp ∧ SweepDenseInvW F0.1 F_cur h vs ∧ ArrLensOk h sweepVarsArrs vs ∧
  SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
  arenaClauseRefs vs.arena h.arena_len.toNat = F0.2 ∧
  (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
private theorem VarsState.fr {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    SweepDenseFrame h₀ h := s.1
private theorem VarsState.cv_eq {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    h.cur_vars = h₀.cur_vars := s.2.1
private theorem VarsState.fl_le {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    h.fuel.toNat ≤ h₀.fuel.toNat := s.2.2.1
private theorem VarsState.khdr {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    SweepKittenHdr h hp := s.2.2.2.1
private theorem VarsState.dw {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    SweepDenseInvW F0.1 F_cur h vs := s.2.2.2.2.1
private theorem VarsState.lens {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    ArrLensOk h sweepVarsArrs vs := s.2.2.2.2.2.1
private theorem VarsState.tmk {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    SweepTmkZero h.cur_vars.toNat vs.tarjan_mark := s.2.2.2.2.2.2.1
private theorem VarsState.refs {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    arenaClauseRefs vs.arena h.arena_len.toNat = F0.2 := s.2.2.2.2.2.2.2.1
private theorem VarsState.slen {F0 F_cur hp h₀ h vs} (s : VarsState F0 F_cur hp h₀ h vs) :
    (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := s.2.2.2.2.2.2.2.2
private theorem vk_le_lt31 {a mv : Nat} (ha : a ≤ mv) (hmv : mv < 2 * dimacsBound) : a < 2 ^ 31 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_trans hmv (by decide))
private theorem vk_fl_bd {i cv mv len : Nat} (hi : i < cv) (hcv : cv ≤ mv) (hlen : len = mv) :
    i < len := hlen.symm ▸ Nat.lt_of_lt_of_le hi hcv
private theorem vk_2mv_bd {i cv mv len : Nat} (hi : i < 2 * cv) (hcv : cv ≤ mv)
    (hlen : len = 2 * mv) : i < len :=
  hlen.symm ▸ Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 2 hcv)
private theorem vk_1_2mv_bd {i cv mv len : Nat} (hi : i < cv) (hcv : cv ≤ mv)
    (hlen : len = 2 * mv) : i < len := hlen.symm ▸ sweep_lt_2mul (Nat.lt_of_lt_of_le hi hcv)
private theorem vk_tr_bd {i cv mv len : Nat} (hi : i < cv) (hcv : cv ≤ mv)
    (hlen : len = 2 * mv) : cv + i < len :=
  hlen.symm ▸ sweep_add_lt_2mul hcv (Nat.lt_of_lt_of_le hi hcv)
private theorem vk_bv32_add1_mv1 {x : BitVec 32} {mv : Nat} (hx : x.toNat ≤ mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hx 1)
    (Nat.lt_trans (Nat.add_lt_add_right hmv 1) (by decide)))
private theorem vk_bv64_add1_db {x : BitVec 64} {n mv : Nat} (hx : x.toNat < n)
    (hn : n ≤ 4 * mv + 64) (hmv : mv < 2 * dimacsBound) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have h4 : 4 * mv + 64 < 2 ^ 63 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hmv (by decide)) 64) (by decide)
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx)
    (Nat.lt_of_le_of_lt hn h4)) (by decide))
private abbrev VarsWalkCur (nodes : List Nat) (cur_s : BitVec 32) (k : Nat) : Prop :=
  k ≤ nodes.length ∧
    cur_s = if hk : k < nodes.length then BitVec.ofNat 32 (nodes[k]'hk) else 0xFFFFFFFF#32
private theorem vars_walk_init {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    (hs : SweepSchedList cv gu trc nodes) :
    VarsWalkCur nodes (gu[swpGuFirst]?.getD 0xFFFFFFFF#32) 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [hs.2.2.1]; cases nodes with
  | nil => rfl
  | cons v rest => rfl
private theorem vars_walk_step {cv : Nat} {gu trc : List (BitVec 32)} {nodes : List Nat}
    {cur_s : BitVec 32} {k : Nat} (hcv : cv < 2 ^ 31) (hs : SweepSchedList cv gu trc nodes)
    (hw : VarsWalkCur nodes cur_s k) (hne : cur_s ≠ 0xFFFFFFFF#32) :
    ∃ hk : k < nodes.length, cur_s.toNat = nodes[k]'hk ∧ cur_s.toNat < cv ∧
      VarsWalkCur nodes (trc[cv + cur_s.toNat]?.getD 0xFFFFFFFF#32) (k + 1) := by
  by_cases hk : k < nodes.length
  · have heq : cur_s = BitVec.ofNat 32 (nodes[k]'hk) := by
      have h2 := hw.2; simp only [hk, ↓reduceDIte] at h2; exact h2
    have hlt : nodes[k]'hk < cv := hs.2.1 _ (List.getElem_mem hk)
    have hnat : cur_s.toNat = nodes[k]'hk := by
      rw [heq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt (Nat.lt_trans hcv (by decide)))]
    refine ⟨hk, hnat, hnat ▸ hlt, hk, ?_⟩
    rw [hnat]; exact (hs.2.2.2.2.2 k hk).2
  · have h2 := hw.2; simp only [hk, ↓reduceDIte] at h2; exact absurd h2 hne
private theorem VarsState.fl_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.flags.length = h.max_vars.toNat := hst.lens .flags (by decide)
private theorem VarsState.va_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.values.length = 2 * h.max_vars.toNat := hst.lens .values (by decide)
private theorem VarsState.tr_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.tarjan_reach.length = 2 * h.max_vars.toNat := hst.lens .tarjan_reach (by decide)
private theorem VarsState.ws1_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.work_stk1.length = 2 * h.max_vars.toNat := hst.lens .work_stk1 (by decide)
private theorem VarsState.ws2_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.work_stk2.length = 2 * h.max_vars.toNat := hst.lens .work_stk2 (by decide)
private theorem VarsState.rp_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.repr.length = 2 * h.max_vars.toNat := hst.lens .repr (by decide)
private theorem VarsState.gu_len {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    vs.glue_used.length = 64 := hst.lens .glue_used (by decide)
private theorem VarsState.gu_lt {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {i : Nat} (hi : i < 64) : i < vs.glue_used.length := hst.gu_len ▸ hi
private theorem VarsState.ret {F0 F_cur hp h₀ h vs R Q m} (hQ : VarsPost F0 h₀ hp R Q)
    (hg₀ : SweepHdrGeom h₀ hp) (hst : VarsState F0 F_cur hp h₀ h vs) (r : BitVec 64)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.1.Unsat)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) : Q (r, ()) m := by
  dsimp only [VarsMem] at hm
  have hm' : (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m := by
    rw [swpSchedRegion_cfgEq hst.fr.hdr.cfg]; fperm hm
  exact hQ r h vs m hst.fr hst.cv_eq hst.fl_le
    (sweepHdrGeom_of_frame hg₀ hst.khdr.toBounds hst.fr.hdr.cfg) ⟨F_cur, hst.dw⟩ hst.lens
    hst.refs hst.tmk hst.slen hr huns hm'
private theorem swpSched_ub_eq {h : FullHdr} (hb : SweepHdrBounds h) :
    (((h.max_vars + 1#64) <<< BitVec.signExtend 64 2#32) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (swpSchedBytes h) ∧
    h.max_vars.toNat + 1 ≤ swpSchedBytes h / 4 ∧
    4 * (swpSchedBytes h / 4) = swpSchedBytes h ∧
    swpSchedBytes h < 2 ^ 64 := by
  have hmx := hb.dense.max_vars_lt
  let q := (4 * (h.max_vars.toNat + 1) + 7) / 8
  have hdiv : swpSchedBytes h / 4 = q * 2 := by
    change (q * 8) / 4 = q * 2
    rw [show q * 8 = (q * 2) * 4 by rw [Nat.mul_assoc], Nat.mul_div_cancel _ (by decide : 0 < 4)]
  have hmul : 4 * (swpSchedBytes h / 4) = swpSchedBytes h := by
    rw [hdiv]; change 4 * (q * 2) = q * 8; rw [Nat.mul_comm 4 (q * 2), Nat.mul_assoc]
  have hle : h.max_vars.toNat + 1 ≤ swpSchedBytes h / 4 := by
    rw [hdiv]
    have hdm := Nat.div_add_mod (4 * (h.max_vars.toNat + 1) + 7) 8
    have hrem : (4 * (h.max_vars.toNat + 1) + 7) % 8 ≤ 7 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h4le : 4 * (h.max_vars.toNat + 1) ≤ 4 * (q * 2) := by
      have h8 : 4 * (q * 2) = 8 * q := by rw [Nat.mul_comm 4 _, Nat.mul_assoc, Nat.mul_comm q 8]
      rw [h8]; exact Nat.le_of_add_le_add_right (hdm ▸ Nat.add_le_add_left hrem (8 * q))
    exact Nat.le_of_mul_le_mul_left h4le (by decide : 0 < 4)
  have hlt : swpSchedBytes h < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8)
      (Nat.lt_trans (Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hmx 1) (by decide)) 7) (by decide))
  have hub : (((h.max_vars + 1#64) <<< BitVec.signExtend 64 2#32) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (swpSchedBytes h) := by
    unfold swpSchedBytes
    have hse : BitVec.signExtend 64 2#32 = (2#64 : BitVec 64) := rfl
    rw [hse]; grind
  exact ⟨hub, hle, hmul, hlt⟩
private theorem swpSched_unpack {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : SweepHdrBounds h) (hm : (swpSchedRegion h ⋆ R) m) :
    ∃ sched : List (BitVec 32), sched.length = swpSchedBytes h / 4 ∧
      (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m := by
  obtain ⟨_, _, hmul, hlt⟩ := swpSched_ub_eq hb
  have hr : ((fun f => ∃ xs : List (BitVec 32), xs.length = swpSchedBytes h / 4 ∧
      array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) xs f) ⋆ R) m :=
    LeanQbe.T.sep_mono (fun f hf => by
      have hf' : region (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
          (4 * (swpSchedBytes h / 4)) f := hmul.symm ▸ hf
      simpa only [show (8 * 4 : Nat) = 32 from rfl] using
        LeanQbe.T.region_to_array_bits (b := 4) _ (swpSchedBytes h / 4)
          (Nat.le_of_lt (hmul.symm ▸ hlt)) hf') hm
  obtain ⟨xs, hxs⟩ := LeanQbe.T.sep_ex_l.mp hr
  exact ⟨xs, LeanQbe.T.sep_pure_l.mp hxs⟩
private theorem swpSched_pack {h : FullHdr} {sched : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hb : SweepHdrBounds h) (hlen : sched.length = swpSchedBytes h / 4)
    (hm : (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m) :
    (swpSchedRegion h ⋆ R) m := by
  obtain ⟨_, _, hmul, hlt⟩ := swpSched_ub_eq hb
  exact LeanQbe.T.sep_mono (fun _ hf => by
    have hr := array_to_region (t := i32)
      (by simp only [Ty.bytes, Ty.size, i32, hlen]; exact Nat.le_of_lt (hmul.symm ▸ hlt)) hf
    unfold swpSchedRegion
    simpa [Ty.bytes, Ty.size, i32, hlen, hmul] using hr) hm
private theorem kittenHwmClean_set_ticks {L : KittenLayout} {hw : BitVec 32}
    {scr : List (BitVec 32)} (hL : L.Valid) (h11 : L.k6Base + 11 < scr.length)
    (hhwm : KittenHwmClean L hw (kittenStateOfScratch L scr)) (v : BitVec 32) :
    KittenHwmClean L hw (kittenStateOfScratch L (scr.set (L.k6Base + 11) v)) := by
  have hkb := hL.2.2.1
  have hdrop : (scr.set (L.k6Base + 11) v).drop L.k6Base = (scr.drop L.k6Base).set 11 v := by
    apply List.ext_getElem?; intro j; rw [List.getElem?_drop]
    by_cases hj : j = 11
    · subst hj
      have h2 : 11 < (scr.drop L.k6Base).length := by
        rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm L.k6Base 11 ▸ h11)
      rw [List.getElem?_set_self h11, List.getElem?_set_self h2]
    · rw [List.getElem?_set_ne (fun h => hj (Nat.add_left_cancel h).symm),
        List.getElem?_set_ne (Ne.symm hj), List.getElem?_drop]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hsub : kittenSubOfSlab L ((scr.set (L.k6Base + 11) v).drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne (by decide)]; rfl
  have hdrop_k : ∀ k, 25 ≤ k →
      ((scr.drop L.k6Base).set 11 v).drop k = (scr.drop L.k6Base).drop k := fun k hk =>
    List.ext_getElem? fun j => by
      rw [List.getElem?_drop, List.getElem?_drop]; exact List.getElem?_set_ne
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 11 < 25)
          (Nat.le_trans hk (Nat.le_add_right k j))))
  have hge25 : 25 ≤ E.oLvl ∧ 25 ≤ E.oRsn ∧ 25 ≤ E.oFlags ∧ 25 ≤ E.oVals ∧ 25 ≤ E.oWHead ∧
      25 ≤ E.oWTail := by
    have h32 : ∀ a, 25 ≤ 32 + a := fun a => Nat.le_trans (by decide : 25 ≤ 32) (Nat.le_add_right 32
      a)
    have hadd : ∀ {x} (y : Nat), 25 ≤ x → 25 ≤ x + y := fun y hx =>
      Nat.le_trans hx (Nat.le_add_right _ y)
    exact ⟨(by decide : 25 ≤ 32), h32 _, h32 _, h32 _, hadd _ (h32 _),
      hadd _ (hadd _ (hadd _ (hadd _ (h32 _))))⟩
  unfold kittenStateOfScratch KittenState.ofSlab at hhwm ⊢
  rw [hsub, hdrop]
  change KittenHwmClean L hw (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v))
  have hmv : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).max_v =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).max_v := by
    unfold KittenState.ofSlabAt; dsimp only; rw [List.getElem?_set_ne (by decide)]
  have hlvl : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).lvlArr =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).lvlArr := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.1]
  have hrsn : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).rsn =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).rsn := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.1]
  have hfl : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).flags =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).flags := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.1]
  have hva : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).vals =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).vals := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.1]
  have hwh : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).whead =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).whead := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.2.1]
  have hwt : (KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v)).wtail =
      (KittenState.ofSlabAt E (scr.drop L.k6Base)).wtail := by
    unfold KittenState.ofSlabAt; rw [hdrop_k _ hge25.2.2.2.2.2]
  unfold KittenHwmClean at hhwm ⊢
  rw [hmv, hlvl, hrsn, hfl, hva, hwh, hwt]; exact hhwm
private theorem vars_merge_eq {h h' : FullHdr} {hp sub vs vs_sub R m} (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs_sub a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆
      (ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R)) m) : VarsMem hp h' vs_sub R m := by
  obtain ⟨hm', _, _⟩ := arrSet_merge_call (hp := hp) (vs := vs) (vs_sub := vs_sub) (R := R)
    hsub sweepVarsArrs_nodup hnd hcfg (by fperm hm)
  have hvs : (ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a) = vs_sub := ArrVals.ext
    fun a => by rw [ArrVals.get_ofFn]; by_cases hmem : a ∈ sub <;> simp [hmem, hout]
  rwa [hvs] at hm'
private theorem vars_watch_layout {F0 F_cur h vs} (hd : SweepDenseInvW F0 F_cur h vs) :
    WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
  have hw := hd.witness.watches; simp only [ModeWatchesInv, hd.dense_nz, ↓reduceIte] at hw; exact
    hw.layout
private theorem vars_set_arr {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    (a : ArrayFieldTag) {xs : List (Val a.elemTy)}
    (ha : a = .flags ∨ a = .repr ∨ a = .tarjan_reach ∨ a = .work_stk1 ∨ a = .work_stk2 ∨
      a = .wsort ∨ a = .scratch_buf)
    (hlen : xs.length = expectedArrLen h a) : VarsState F0 F_cur hp h₀ h (vs.set a xs) := by
  have hne : ∀ b ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark, .glue_used], b ≠ a := by
    intro b hb he; subst he
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
  have gs (c) (hc : c ∈ [ArrayFieldTag.values, .arena, .watch_vec, .watch_stk, .level, .reason,
      .trail, .trail_pos, .frame_trail, .lit_mark, .tarjan_mark, .glue_used]) :
      (vs.set a xs) c = vs c := @ArrVals.get_set_ne vs a c (hne c hc) xs
  have hdw' : SweepDenseInvW F0.1 F_cur h (vs.set a xs) := sweepDenseInvW_congr hst.dw rfl rfl rfl
    rfl hst.dw.cur_level_zero rfl hst.dw.witness.inconsistent_sound (gs .values (by simp))
    (gs .level (by simp)) (gs .reason (by simp)) (gs .trail (by simp)) (gs .trail_pos (by simp))
    (gs .frame_trail (by simp)) (gs .arena (by simp)) (gs .watch_vec (by simp))
    (gs .watch_stk (by simp)) fun l hl => by
      rw [show (vs.set a xs).lit_mark = vs.lit_mark from gs .lit_mark (by simp)]
      exact hst.dw.lit_marks_clear l hl
  refine ⟨hst.fr, hst.cv_eq, hst.fl_le, hst.khdr, hdw', arrLensOk_set hst.lens a xs hlen,
    by rw [show (vs.set a xs).tarjan_mark = vs.tarjan_mark from gs .tarjan_mark (by simp)]
       exact hst.tmk,
    by rw [show (vs.set a xs).arena = vs.arena from gs .arena (by simp)]; exact hst.refs,
    by rw [show (vs.set a xs).glue_used = vs.glue_used from gs .glue_used (by simp)]
       exact hst.slen⟩
private theorem vars_set_gu {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    {gu' : List (BitVec 32)} (hlen : gu'.length = 64)
    (hslen : (gu'[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1) :
    VarsState F0 F_cur hp h₀ h (vs.set .glue_used gu') := by
  have gs (c) (hc : c ≠ ArrayFieldTag.glue_used) : (vs.set .glue_used gu') c = vs c :=
    @ArrVals.get_set_ne vs .glue_used c hc gu'
  have hdw' : SweepDenseInvW F0.1 F_cur h (vs.set .glue_used gu') := sweepDenseInvW_congr hst.dw
    rfl rfl rfl rfl hst.dw.cur_level_zero rfl hst.dw.witness.inconsistent_sound
    (gs .values (by decide)) (gs .level (by decide)) (gs .reason (by decide))
    (gs .trail (by decide)) (gs .trail_pos (by decide)) (gs .frame_trail (by decide))
    (gs .arena (by decide)) (gs .watch_vec (by decide)) (gs .watch_stk (by decide)) fun l hl => by
      rw [show (vs.set .glue_used gu').lit_mark = vs.lit_mark from gs .lit_mark (by decide)]
      exact hst.dw.lit_marks_clear l hl
  refine ⟨hst.fr, hst.cv_eq, hst.fl_le, hst.khdr, hdw', arrLensOk_set hst.lens .glue_used gu' hlen,
    by rw [show (vs.set .glue_used gu').tarjan_mark = vs.tarjan_mark from
         gs .tarjan_mark (by decide)]
       exact hst.tmk,
    by rw [show (vs.set .glue_used gu').arena = vs.arena from gs .arena (by decide)]
       exact hst.refs,
    by rw [show (vs.set .glue_used gu').glue_used = gu' from
         @ArrVals.get_set_self vs .glue_used gu']; exact hslen⟩
private theorem vars_ext {hp h vs R m} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs)
    (atom : Mem 64 → Prop) (hat : arrAtom h a vs = atom) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ atom ⋆ ArrSet h (sweepVarsArrs.erase a) vs ⋆ R) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.extract (a := a) ha, hat] at hm; fperm hm
private theorem vars_carve {hp h vs R m} (sub : List ArrayFieldTag) (hsub : sub ⊆ sweepVarsArrs)
    (hnd : sub.Nodup) (hm : VarsMem hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (sweepVarsArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  dsimp only [VarsMem] at hm; rw [ArrSet.carve sub hsub sweepVarsArrs_nodup hnd] at hm; fperm hm
private theorem vars_arr_reasm {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs) (hne : a ∉ sweepVarsArrs.erase a)
    (xs : List (Val a.elemTy)) (atom : Mem 64 → Prop) (hat : arrAtom h a (vs.set a xs) = atom)
    (hm : (Eq (h.At hp) ⋆ (atom ⋆ (ArrSet h (sweepVarsArrs.erase a) vs ⋆ R))) m) :
    VarsMem hp h (vs.set a xs) R m := by
  rw [VarsMem, ArrSet.extract (a := a) ha, hat, ArrSet.set_of_not_mem hne xs]; fperm
private theorem vars_nlits_eq {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat = 2 * h.cur_vars.toNat := by
  have hlt : h.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hst.khdr.toBounds.dense.cur_vars_le hst.khdr.toBounds.dense.max_vars_lt
  rw [show (h.cur_vars <<< BitVec.signExtend 64 1#32 : BitVec 64) = h.cur_vars <<< 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt Nat.zero_lt_two) (by decide))
private theorem vars_slim_eq {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs) :
    ((h.cur_vars <<< BitVec.signExtend 64 2#32) + 64#64).toNat = 4 * h.cur_vars.toNat + 64 := by
  have hlt : h.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hst.khdr.toBounds.dense.cur_vars_le hst.khdr.toBounds.dense.max_vars_lt
  have h4 : 4 * h.cur_vars.toNat < 2 ^ 63 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt (by decide)) (by decide)
  have hsh : (h.cur_vars <<< BitVec.signExtend 64 2#32 : BitVec 64).toNat =
      4 * h.cur_vars.toNat := by
    rw [show (h.cur_vars <<< BitVec.signExtend 64 2#32 : BitVec 64) = h.cur_vars <<< 2 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans h4 (by decide))]
  rw [BitVec.toNat_add, hsh, show (64#64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right h4 64) (by decide))]
private theorem vars_k6_bounds {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    (hk : SweepKittenHdr h hp) (hlens : ArrLensOk h sweepVarsArrs vs) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    L.Valid ∧ L.mv32.toNat = L.maxV ∧
    L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ∧
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    1280 + 2 * L.mv32.toNat = L.k6Base ∧
    (11#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length ∧
    (24#64 : BitVec 64).toNat + (1280#32 + L.mv32 <<< 1).toNat < vs.scratch_buf.length ∧
    1280 + 2 * L.mv32.toNat + 11 < vs.scratch_buf.length ∧
    1280 + 2 * L.mv32.toNat + 24 < vs.scratch_buf.length := by
  intro L; have hL := sweep_layout_valid hk.scr_ge hk.toBounds.scratch_cap_lt
  have hmv_n := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hmv_le := (sweep_maxV_bounds hk.scr_ge).2.1
  obtain ⟨hk6, hk6'⟩ := classes_k6_base_toNat L hL hmv_le
  have hle32 := (classes_k6_scr_le h vs.scratch_buf.length 0 hk.scr_ge hk.toBounds.scratch_cap_lt
    (hlens .scratch_buf (by decide))).1
  have hmv_eq : L.mv32 = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 := by
    exact BitVec.eq_of_toNat_eq (by
      rw [hmv_n, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hmax : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl
      rw [hmax] at hmv_le ⊢
      have h64 : kittenMaxVars h.scratch_cap.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmv_le (by decide)
      have h32 : kittenMaxVars h.scratch_cap.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hmv_le (by decide)
      rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32])
  have hbase : 1280 + 2 * L.mv32.toNat = L.k6Base := by rw [hmv_n]; rfl
  have hklt : ∀ k : Nat, k < 32 → L.k6Base + k < vs.scratch_buf.length ∧
      k + L.k6Base < vs.scratch_buf.length := fun k hk =>
    have h1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk L.k6Base) hle32
    ⟨h1, Nat.add_comm k L.k6Base ▸ h1⟩
  exact ⟨hL, hmv_n, hmv_eq, hk6, hbase,
    hk6' ▸ (hklt 11 (by decide)).2, hk6' ▸ (hklt 24 (by decide)).2,
    hbase.symm ▸ (hklt 11 (by decide)).1, hbase.symm ▸ (hklt 24 (by decide)).1⟩

/-! ## 3. Callee WP Wrappers -/

private theorem vars_denseProp_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hDP : Γ.Has "kissat_dense_propagate" densePropagateSpec) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hm : VarsMem hp h vs R m) {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hk : ∀ ok h' vs' m', h'.cur_level = 0#64 → h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' →
      (ok = true ↔ h'.inconsistent = 0#64) → (ok = false → F0.1.Unsat) →
      (∀ a, a ∉ densePropArrs → vs' a = vs a) → VarsMem hp h' vs' R m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (Arg.var hp, ()) k)
      m := by
  have hm_c := vars_carve densePropArrs densePropArrs_sub_sweepVars densePropArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDP
  refine ⟨h, F0.1, F_cur, vs, ArrSet h (sweepVarsArrs.filter (· ∉ densePropArrs)) vs ⋆ R,
    hst.khdr.toBounds.dense, arrLensOk_subset densePropArrs_sub_sweepVars hst.lens,
    hst.dw.witness.toLevel0 hst.dw.cur_level_zero, hst.dw.arena_nodup, hst.dw.dense_nz, hm_c,
    fun ok h' vs_s m' hfr' hb' hlen' hl0' hnd' _ hok1 hok0 hm' => ?_⟩
  let vs' := ArrVals.ofFn fun a => if a ∈ densePropArrs then vs_s a else vs a
  obtain ⟨hm_m', h_in, h_out⟩ := arrSet_merge_call densePropArrs_sub_sweepVars sweepVarsArrs_nodup
    densePropArrs_nodup hfr'.hdr.cfg (vs_sub := vs_s) (R := R) (m := m') (by fperm)
  change VarsMem hp h' vs' R m' at hm_m'
  have hcfg : h.CfgEq h' := hfr'.hdr.cfg; have hcv : h'.cur_vars = h.cur_vars := hfr'.hdr.cur_vars
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hva : vs'.values = vs_s.values := h_in .values (by decide)
  have har : vs'.arena = vs_s.arena := h_in .arena (by decide)
  have hwv : vs'.watch_vec = vs_s.watch_vec := h_in .watch_vec (by decide)
  have hws : vs'.watch_stk = vs_s.watch_stk := h_in .watch_stk (by decide)
  have htr : vs'.trail = vs_s.trail := h_in .trail (by decide)
  have hlv : vs'.level = vs_s.level := h_in .level (by decide)
  have htp : vs'.trail_pos = vs_s.trail_pos := h_in .trail_pos (by decide)
  have hrs : vs'.reason = vs_s.reason := h_in .reason (by decide)
  exact hk ok h' vs' m' hl0'.cur_level_zero hcfg
    ⟨hst.fr.trans (sweepDenseFrame_of_denseProp hfr' hl0'.cur_level_zero), hcv.trans hst.cv_eq,
      hfr'.fuel ▸ hst.fl_le, sweepKittenHdr_of_frame hst.khdr
        (sweepHdrBounds_of_denseProp hst.khdr.toBounds hfr' hb') hcfg,
      sweepDenseInvW_of_denseProp { hl0' with
        arena := har ▸ hl0'.arena, watches := har ▸ hwv ▸ hws ▸ hl0'.watches
        trail_lits_lt := htr ▸ hl0'.trail_lits_lt, trail_vars_nodup := htr ▸ hl0'.trail_vars_nodup
        vals_domain := hva ▸ hl0'.vals_domain, vals_neg_iff := hva ▸ hl0'.vals_neg_iff
        trail_vals_true := hva ▸ htr ▸ hl0'.trail_vals_true
        vals_lvl_zero := hva ▸ hlv ▸ hl0'.vals_lvl_zero
        vals_level0_sound := hva ▸ hl0'.vals_level0_sound
        trail_pos_inv := htp ▸ htr ▸ hl0'.trail_pos_inv
        vals_level0_rsn_none := hva ▸ hrs ▸ hl0'.vals_level0_rsn_none
        srch_ok := har ▸ hl0'.srch_ok } (har ▸ hnd') (fun l hl => by
          rw [show vs'.lit_mark = vs.lit_mark from h_out .lit_mark (by decide)]
          exact hst.dw.lit_marks_clear l (hmv ▸ hl)) (hfr'.dense_mode ▸ hst.dw.dense_nz),
      arrLensOk_merge hcfg hst.lens (fun a ha => by
        rw [show vs' a = vs_s a from h_in a ha]; exact hlen' a ha) h_out,
      by rw [hcv, show vs'.tarjan_mark = vs.tarjan_mark from h_out .tarjan_mark (by decide)]
         exact hst.tmk,
      by rw [har]; exact hfr'.arena_refs.trans hst.refs,
      by rw [hmv, show vs'.glue_used = vs.glue_used from h_out .glue_used (by decide)]
         exact hst.slen⟩ hok1 (fun hf => (hok0 hf).1) h_out hm_m'
private theorem vars_count_occ_wp {Γ Q X F0 F_cur h vs hp R m}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) (hb : DenseHdrBounds h)
    (dw : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarsArrs vs)
    (lit : BitVec 32) (mo : BitVec 64) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ dp : BitVec 64, VarsMem hp h vs R m → wp Γ Q X (k (dp, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
      (Arg.var hp, Arg.var lit, Arg.var mo, ()) k) m := by
  have hm' := hm; dsimp only [VarsMem] at hm'
  rw [ArrSet.extract (a := .watch_vec) (by decide),
    ArrSet.extract (a := .watch_stk) (by decide)] at hm'
  dsimp only [arrAtom] at hm'; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOcc
  refine ⟨h, vs.watch_vec, vs.watch_stk, _, occCountOk_of_layout hb hlit
    (hlens .watch_vec (by decide)) (hlens .watch_stk (by decide)) (vars_watch_layout dw),
    by fperm hm', fun r => hk r hm⟩
private theorem vars_trc_gu_upd {F0 F_cur hp h₀ h vs} (hst : VarsState F0 F_cur hp h₀ h vs)
    (trc' gu' : List (BitVec 32)) (htrc : trc'.length = 2 * h.max_vars.toNat)
    (hgu : gu'.length = 64)
    (hgu_o : ∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) :
    let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
    VarsState F0 F_cur hp h₀ h vs' ∧ vs'.tarjan_reach = trc' ∧ vs'.glue_used = gu' ∧
    vs'.scratch_buf = vs.scratch_buf ∧ vs'.repr = vs.repr ∧ vs'.work_stk1 = vs.work_stk1 ∧
    vs'.work_stk2 = vs.work_stk2 ∧ (VarsHwm h vs → VarsHwm h vs') := by
  intro vs'
  have hst1 := vars_set_arr hst .tarjan_reach (Or.inr (Or.inr (Or.inl rfl))) htrc
  have h23 : gu'[swpGuSchedLen]? = vs.glue_used[swpGuSchedLen]? :=
    hgu_o swpGuSchedLen (by decide) (by decide) (by decide)
  have h33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
    hgu_o swpGuHwm (by decide) (by decide) (by decide)
  have hst2 := vars_set_gu hst1 hgu (by rw [h23]; exact hst.slen)
  have htrc_eq : vs'.tarjan_reach = trc' :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .tarjan_reach (by decide) gu').trans
      (@ArrVals.get_set_self vs .tarjan_reach trc')
  have hgu_eq : vs'.glue_used = gu' :=
    @ArrVals.get_set_self (vs.set .tarjan_reach trc') .glue_used gu'
  have hsb_eq : vs'.scratch_buf = vs.scratch_buf :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .scratch_buf (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .scratch_buf (by decide) trc')
  have hrp_eq : vs'.repr = vs.repr :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .repr (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .repr (by decide) trc')
  have hws1_eq : vs'.work_stk1 = vs.work_stk1 :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .work_stk1 (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .work_stk1 (by decide) trc')
  have hws2_eq : vs'.work_stk2 = vs.work_stk2 :=
    (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used .work_stk2 (by decide) gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach .work_stk2 (by decide) trc')
  refine ⟨hst2, htrc_eq, hgu_eq, hsb_eq, hrp_eq, hws1_eq, hws2_eq, fun hhwm => ?_⟩
  unfold VarsHwm at hhwm ⊢; rw [hgu_eq, hsb_eq, h33]; exact hhwm
private theorem vars_schedInner_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hSIn : Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach)
    (v : BitVec 32) (hm : VarsMem hp h vs R m) {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedOk h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach →
      vs'.repr = vs.repr → vs'.work_stk2 = vs.work_stk2 → VarsMem hp h vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_inner"
      (Arg.var hp, Arg.var v, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSIn
  refine ⟨h, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens,
    hsok, hm_c, fun trc' gu' m' htrc hgu hgu_o hsok' hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, hrp_eq, _, hws2_eq, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk vs' m' hst' (hhwm_f hhwm) (by rw [hgu_eq, htrc_eq]; exact hsok') hrp_eq hws2_eq hm_m
private theorem vars_schedOuter_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hSOut : Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (v : BitVec 32) (hnm : v.toNat < h.cur_vars.toNat → v.toNat ∉ nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach
        (if v.toNat < h.cur_vars.toNat then v.toNat :: nodes else nodes) →
      vs'.work_stk1 = vs.work_stk1 → VarsMem hp h vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_sweep_schedule_outer"
      (Arg.var hp, Arg.var v, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSOut
  refine ⟨h, vs, nodes, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens, hs, hnm, hm_c,
    fun trc' gu' m' htrc hgu hgu_o hs' hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, _, hws1_eq, _, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk vs' m' hst' (hhwm_f hhwm) (by rw [hgu_eq, htrc_eq]; exact hs') hws1_eq hm_m
private theorem vars_nextSched_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hSN : Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ r vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      vs'.repr = vs.repr →
      ((r = 0xFFFFFFFF#32 ∧ nodes = [] ∧
          SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach []) ∨
        (r.toNat < h.cur_vars.toNat ∧ ∃ nodes', nodes = nodes' ++ [r.toNat] ∧
          SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes')) →
      VarsMem hp h vs' R m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_sweep_next_scheduled"
      (Arg.var hp, ()) k) m := by
  have hm_c := vars_carve sweepScheduleArrs sweepScheduleArrs_sub_sweepVars
    sweepScheduleArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSN
  refine ⟨h, vs, nodes, ArrSet h (sweepVarsArrs.filter (· ∉ sweepScheduleArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepScheduleArrs_sub_sweepVars hst.lens, hs, hm_c,
    fun r trc' gu' m' htrc hgu hgu_o hpost hm' => ?_⟩
  let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
  have hout : ∀ a, a ∉ sweepScheduleArrs → vs' a = vs a := fun a ha => by
    have h1 : a ≠ .glue_used := fun he => ha (he ▸ by decide)
    have h2 : a ≠ .tarjan_reach := fun he => ha (he ▸ by decide)
    exact (@ArrVals.get_set_ne (vs.set .tarjan_reach trc') .glue_used a h1 gu').trans
      (@ArrVals.get_set_ne vs .tarjan_reach a h2 trc')
  have hm_m := vars_merge_eq sweepScheduleArrs_sub_sweepVars sweepScheduleArrs_nodup rfl hout hm'
  obtain ⟨hst', htrc_eq, hgu_eq, _, hrp_eq, _, _, hhwm_f⟩ :=
    vars_trc_gu_upd hst trc' gu' htrc hgu hgu_o
  exact hk r vs' m' hst' (hhwm_f hhwm) hrp_eq (by rw [hgu_eq, htrc_eq]; exact hpost) hm_m
private theorem vars_collectCands_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hC : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ nc vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes →
      nc.toNat ≤ h.cur_vars.toNat →
      (∀ i < nc.toNat, (vs'.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
      (∀ i < nc.toNat, ∀ j < nc.toNat, i ≠ j → vs'.work_stk1[i]? ≠ vs'.work_stk1[j]?) →
      (∀ i < nc.toNat, (vs'.work_stk1[i]?.getD 0#32).toNat ∉ nodes) →
      VarsMem hp h vs' R m' → wp Γ Q X (k (nc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_sweep_collect_candidates"
      (Arg.var hp, ()) k) m := by
  have hm_c := vars_carve sweepCollectCandsArrs sweepCollectCandsArrs_sub_sweepVars
    sweepCollectCandsArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hC
  refine ⟨h, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepCollectCandsArrs)) vs ⋆ R,
    hst.khdr.toBounds, arrLensOk_subset sweepCollectCandsArrs_sub_sweepVars hst.lens,
    vars_watch_layout hst.dw, hm_c,
    fun nc fl' wsrt' ws1' ws2' m' hfl hwsrt hws1 hws2 _ hnc hlt hnd hfresh hm' => ?_⟩
  let vs1 := vs.set .flags fl'
  let vs2 := vs1.set .wsort wsrt'
  let vs3 := vs2.set .work_stk1 ws1'
  let vs4 := vs3.set .work_stk2 ws2'
  have hget_ne (a : ArrayFieldTag) (h1 : a ≠ .flags) (h2 : a ≠ .wsort) (h3 : a ≠ .work_stk1)
      (h4 : a ≠ .work_stk2) : vs4 a = vs a :=
    (@ArrVals.get_set_ne vs3 .work_stk2 a h4 ws2').trans
      ((@ArrVals.get_set_ne vs2 .work_stk1 a h3 ws1').trans
        ((@ArrVals.get_set_ne vs1 .wsort a h2 wsrt').trans
          (@ArrVals.get_set_ne vs .flags a h1 fl')))
  have hout : ∀ a, a ∉ sweepCollectCandsArrs → vs4 a = vs a := fun a ha =>
    hget_ne a (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
      (fun h => ha (h ▸ by decide)) (fun h => ha (h ▸ by decide))
  have hm_m := vars_merge_eq sweepCollectCandsArrs_sub_sweepVars sweepCollectCandsArrs_nodup rfl
    hout hm'
  have hst1 := vars_set_arr hst .flags (Or.inl rfl) hfl
  have hst2 := vars_set_arr hst1 .wsort (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    hwsrt
  have hst3 := vars_set_arr hst2 .work_stk1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hws1
  have hst4 := vars_set_arr hst3 .work_stk2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hws2
  have hgu4 : vs4.glue_used = vs.glue_used :=
    hget_ne .glue_used (by decide) (by decide) (by decide) (by decide)
  have htr4 : vs4.tarjan_reach = vs.tarjan_reach :=
    hget_ne .tarjan_reach (by decide) (by decide) (by decide) (by decide)
  have hsb4 : vs4.scratch_buf = vs.scratch_buf :=
    hget_ne .scratch_buf (by decide) (by decide) (by decide) (by decide)
  have hws1_4 : vs4.work_stk1 = ws1' :=
    (@ArrVals.get_set_ne vs3 .work_stk2 .work_stk1 (by decide) ws2').trans
      (@ArrVals.get_set_self vs2 .work_stk1 ws1')
  have hhwm4 : VarsHwm h vs4 := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu4, hsb4]; exact hhwm
  have hs4 : SweepSchedList h.cur_vars.toNat vs4.glue_used vs4.tarjan_reach nodes := by
    rw [hgu4, htr4]; exact hs
  have hcv_lt : h.cur_vars.toNat < 2 ^ 31 :=
    vk_le_lt31 hst.khdr.toBounds.dense.cur_vars_le hst.khdr.toBounds.dense.max_vars_lt
  refine hk nc vs4 m' hst4 hhwm4 hs4 hnc (by rw [hws1_4]; exact hlt) (by rw [hws1_4]; exact hnd)
    (fun i hi => ?_) hm_m
  rw [hws1_4]; exact (sweepSchedList_not_mem_iff hcv_lt hs (hlt i hi)).mpr (hfresh i hi)
private theorem vars_sweepVar_wp {Γ Q X F0 F_cur hp h₀ h vs nodes R m}
    (hVar : Γ.Has "kissat_sweep_variable" sweepVarSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat) (rem_t : BitVec 64)
    (hm : VarsMem hp h vs R m) {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ r h' vs' m', h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' → VarsHwm h' vs' →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.1.Unsat) → VarsMem hp h' vs' R m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_variable"
      (Arg.var hp, Arg.var v, Arg.var rem_t, ()) k) m := by
  have hm_c := vars_carve sweepVarArrs sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVar
  refine ⟨h, F0.1, F_cur, vs, ArrSet h (sweepVarsArrs.filter (· ∉ sweepVarArrs)) vs ⋆ R,
    hst.khdr, hst.dw, arrLensOk_subset sweepVarArrs_sub_sweepVars
    hst.lens, hv, hst.tmk, hrp, hhwm, hm_c,
    fun r h' vs' m' hfr' hcv' hfl' hkh' hdw' hlen' hout' hrefs' htmk' hrp' hgu' hhwm' hr huns
      hm' => ?_⟩
  have hcfg : h.CfgEq h' := hfr'.hdr.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hm_m := vars_merge_eq sweepVarArrs_sub_sweepVars sweepVarArrs_nodup hcfg hout' hm'
  have htrc : vs'.tarjan_reach = vs.tarjan_reach := hout' .tarjan_reach (by decide)
  have hf6 : vs'.glue_used[swpGuFirst]? = vs.glue_used[swpGuFirst]? :=
    hgu' swpGuFirst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl7 : vs'.glue_used[swpGuLast]? = vs.glue_used[swpGuLast]? :=
    hgu' swpGuLast (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : vs'.glue_used[swpGuSchedLen]? = vs.glue_used[swpGuSchedLen]? :=
    hgu' swpGuSchedLen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst' : VarsState F0 F_cur hp h₀ h' vs' :=
    ⟨hst.fr.trans hfr', hcv'.trans hst.cv_eq, Nat.le_trans hfl' hst.fl_le, hkh', hdw',
      arrLensOk_merge hcfg hst.lens hlen' hout', htmk', hrefs'.trans hst.refs,
      by rw [h23, hmv]; exact hst.slen⟩
  have hs' : SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes := by
    rw [hcv', htrc]; exact sweepSchedList_gu_eq hs hf6 hl7
  exact hk r h' vs' m' hcfg hst' hhwm' hrp' hs' hr huns hm_m
private theorem vars_congFind_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hst : VarsState F0 F_cur hp h₀ h vs) (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (lit : BitVec 32) (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hm : VarsMem hp h vs R m)
    {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : ∀ rep vs' m', VarsState F0 F_cur hp h₀ h vs' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr →
      vs'.glue_used = vs.glue_used → vs'.tarjan_reach = vs.tarjan_reach →
      vs'.scratch_buf = vs.scratch_buf → vs'.work_stk2 = vs.work_stk2 →
      VarsMem hp h vs' R m' → wp Γ Q X (k (rep, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
      (Arg.var h.repr, Arg.var lit, ()) k) m := by
  have hm_rp := vars_ext .repr (by decide) (array _ _) rfl hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFind
  refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr,
    Eq (h.At hp) ⋆ ArrSet h (sweepVarsArrs.erase .repr) vs ⋆ R,
    hrp, hlit, by fperm hm_rp, fun rep rp' m' hlen' hrp' _ _ _ hm' => ?_⟩
  let vs' := vs.set .repr rp'
  have hst' := vars_set_arr hst .repr (Or.inr (Or.inl rfl)) (hlen'.trans hst.rp_len)
  have hm'' := vars_arr_reasm (hp := hp) (vs := vs) (R := R) .repr (by decide) (by decide) rp'
    (array (t := i32) h.repr rp') rfl (by fperm hm')
  exact hk rep vs' m' hst' (by rw [show vs'.repr = rp' from @ArrVals.get_set_self vs .repr rp']
                               exact hrp')
    (@ArrVals.get_set_ne vs .repr .glue_used (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .tarjan_reach (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .scratch_buf (by decide) rp')
    (@ArrVals.get_set_ne vs .repr .work_stk2 (by decide) rp') hm''
private theorem vars_clamp_wp {Γ Q X} (c0 : BitVec 32) {m : Mem 64}
    (k : Tup Val [i32] → Expr Val Cont [i64]) (hk : ∀ c, wp Γ Q X (k (c, ())) m) :
    wp Γ Q X (swVarsClampAst c0 k) m :=
  wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => m' = m)
    (fun _ c _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk c)
    (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
private theorem vars_clr_sweep32_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hst : VarsState F0 F_cur hp h₀ h vs) (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) (k : Expr Val Cont [i64])
    (hk : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → vs'.glue_used = vs.glue_used →
      vs'.tarjan_reach = vs.tarjan_reach → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → VarsMem hp h vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (swVarsClrSweep32Ast h.flags v k) m := by
  have hfl_len := hst.fl_len; have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hv_z : (BitVec.setWidth 64 v).toNat = v.toNat :=
    by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  have hv_bd : (BitVec.setWidth 64 v).toNat < vs.flags.length := hv_z ▸ vk_fl_bd hv hcv hfl_len
  have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm; clear hm
  dsimp only [swVarsClrSweep32Ast, swOff4, swLoad32]; sym => fsteps_nogrp; ftactic =>
    rename_i fl' hfl' _ hm'
    have hlen' : fl'.length = h.max_vars.toNat := by rw [hfl']; exact List.length_set.trans hfl_len
    exact hk (vs.set .flags fl') _ (vars_set_arr hst .flags (Or.inl rfl) hlen')
      (@ArrVals.get_set_ne vs .flags .glue_used (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .tarjan_reach (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .scratch_buf (by decide) fl')
      (@ArrVals.get_set_ne vs .flags .repr (by decide) fl')
      (vars_arr_reasm .flags (by decide) (by decide) fl' (array (t := i32) h.flags fl') rfl hm')
private theorem vars_active_unasgn_wp {Γ Q X F0 F_cur hp h₀ h vs R m}
    (hst : VarsState F0 F_cur hp h₀ h vs) (v : BitVec 32) (hv : v.toNat < h.cur_vars.toNat)
    (hm : VarsMem hp h vs R m) (ky kn : Expr Val Cont [i64])
    (hy : wp Γ Q X ky m) (hn : wp Γ Q X kn m) :
    wp Γ Q X (swVarsActiveUnasgnAst h.flags h.values v ky kn) m := by
  have hfl_len := hst.fl_len; have hva_len := hst.va_len
  have hcv := hst.khdr.toBounds.dense.cur_vars_le; have hmx := hst.khdr.toBounds.dense.max_vars_lt
  obtain ⟨h2v, _, _, hvz, h2v_lt⟩ := sweep_bv32_shl1_props hv hcv hmx
  have hv_fl : (BitVec.setWidth 64 v).toNat < vs.flags.length := hvz ▸ vk_fl_bd hv hcv hfl_len
  have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < vs.values.length :=
    h2v ▸ hva_len.symm ▸ Nat.lt_of_succ_lt h2v_lt
  have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
  dsimp only [swVarsActiveUnasgnAst, swVarsVal032Ast, swLoad32]
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hm_va := vars_ext .values (by decide) (array _ _) rfl hm
      sym =>
        fsteps_nogrp
        · ftactic => exact hy
        · ftactic => exact hn
    · ftactic => exact hn

/-! ## 4. Phase WP Proofs (Bottom-Up: Post -> EqSched -> MainLoop -> InitRepr -> Mark -> Collect ->
LoadSched -> InitSched) -/

private theorem vars_post_end_wp {Γ Q X F0 F_cur hp h₀ h vs swept_cnt R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    wp Γ Q X (swVarsPostEndAst h.glue_used h.cur_vars h.flags swept_cnt) m := by
  unfold swVarsPostEndAst
  have h_gu_set : ∀ {vs1 : ArrVals} {m1 : Mem 64} (hst1 : VarsState F0 F_cur hp h₀ h vs1)
      (idx : Nat) (hidx : idx < 64) (hne23 : idx ≠ swpGuSchedLen) (val : BitVec 32),
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used (vs1.glue_used.set idx val) ⋆
        ArrSet h (sweepVarsArrs.erase .glue_used) vs1 ⋆ swpSchedRegion h₀ ⋆ R) m1 →
      ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m1 := by
    intro vs1 m1 hst1 idx _ hne23 val hm1
    have hlen' : (vs1.glue_used.set idx val).length = 64 := List.length_set.trans hst1.gu_len
    have hsl' : ((vs1.glue_used.set idx val)[swpGuSchedLen]?.getD 0#32).toNat ≤
        h.max_vars.toNat + 1 := by
      rw [List.getElem?_set_ne hne23]; exact hst1.slen
    exact ⟨vs1.set .glue_used (vs1.glue_used.set idx val), vars_set_gu hst1 hlen' hsl',
      vars_arr_reasm (hp := hp) (vs := vs1) .glue_used (by decide) (by decide) _
        (array (t := i32) h.glue_used _) rfl (by fperm hm1)⟩
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => ∃ vs1, VarsState F0 F_cur hp h₀ h vs1 ∧
      VarsMem hp h vs1 (swpSchedRegion h₀ ⋆ R) m1) ?_ ?_
  · rintro _ ⟨_, inc_a⟩ m1 ⟨vs1, hst1, hm1⟩; rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧
      VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2) ?_ ?_
    · rintro _ m2 ⟨vs2, hst2, hm2⟩; rw [Blocks.get_here]
      have h32_bd := hst2.gu_lt (i := (32#64 : BitVec 64).toNat) (by decide)
      have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (fun x : BitVec 32 => x) (fun _ m3 => m3 = m2)
          (fun _ sw32 m3 hm3 => by
            subst hm3; rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic =>
              rename_i gu' hgu' _ hm'
              rw [hgu'] at hm'
              obtain ⟨vs3, hst3, hm3⟩ := h_gu_set hst2 32 (by decide) (by decide) sw32
                (by fperm hm')
              exact hst3.ret ctx.post ctx.geom 1#64 (Or.inl rfl) (fun h => by cases h) hm3)
          (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
    · intro _ hJend
      have h29_bd := hst1.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
      have hm1_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
          rename_i gu' hgu' _ hm'
          rw [hgu'] at hm'
          obtain ⟨vs2, hst2, hm2⟩ := h_gu_set hst1 29 (by decide) (by decide) 0#32
            (by fperm hm')
          refine wp_join0 (fun m3 => ∃ vs3, VarsState F0 F_cur hp h₀ h vs3 ∧
            VarsMem hp h vs3 (swpSchedRegion h₀ ⋆ R) m3)
            (fun _ m3 h3 => by rw [Blocks.get_here]; sym => (fstep; exact hJend m3 h3)) ?_
          intro _ hJg
          have h28_bd := hst2.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
          have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
          clear hm'
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i gu2 hgu2 _ hm2'
              rw [hgu2] at hm2'
              exact h_gu_set hst2 28 (by decide) (by decide)
                (vs2.glue_used[28]'h28_bd + 1#32) (by fperm hm2')
            · ftactic => exact ⟨vs2, hst2, hm2⟩
        · ftactic =>
          rename_i gu' hgu' _ hm'
          rw [hgu'] at hm'
          exact h_gu_set hst1 29 (by decide) (by decide) 1#32 (by fperm hm')
  · intro _ hJia
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
      (fun iv => h.cur_vars.toNat - iv.toNat)
      (fun iv mp => iv.toNat ≤ h.cur_vars.toNat ∧ mp = m)
      (fun _ hJl => by sym => (fstep; exact hJl 0#64 m ⟨Nat.zero_le _, rfl⟩)) ?_
    rintro Jl iv mp ⟨hiv_le, rfl⟩ hJl; rw [Blocks.get_here]; dsimp only
    have hfl_len := hst.fl_len; have hcv := hst.khdr.toBounds.dense.cur_vars_le
    have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiv_lt : iv.toNat < h.cur_vars.toNat := by assumption
        have hiv_fl : iv.toNat < vs.flags.length := vk_fl_bd hiv_lt hcv hfl_len
        have hiv1 : (iv + 1).toNat = iv.toNat + 1 := sweep_bv64_add1_of_lt hiv_lt
        have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
        sym =>
          fsteps_nogrp
          · ftactic => exact hJia (iv, 0#64 + 1#64) mp ⟨vs, hst, hm⟩
          · ftactic => rw [hiv1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hiv_lt
          · ftactic => exact ⟨hiv1 ▸ hiv_lt, rfl⟩
      · ftactic => exact hJia (iv, 0#64) mp ⟨vs, hst, hm⟩
private theorem vars_post_wp {Γ Q X F0 F_cur hp h₀ h vs nodes swept_cnt R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    wp Γ Q X (swVarsPostAst hp h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64)
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) swept_cnt) m := by
  unfold swVarsPostAst
  have h6_bd := hst.gu_lt (i := 6) (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hinc : h.inconsistent ≠ 0#64 := by assumption
      exact hst.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
        (fun _ => hst.dw.witness.ext_sound.2 (hst.dw.witness.inconsistent_sound hinc)) hm
    · ftactic =>
      have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm
      sym => fsteps_nogrp; ftactic =>
        clear hm_gu
        have hcfg0 := hst.fr.hdr.cfg
        have hcur_eq : vs.glue_used[6]'h6_bd = vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 := by
          unfold swpGuFirst; rw [List.getElem?_eq_getElem h6_bd]; rfl
        have hreg_h : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m := by
          rw [swpSchedRegion_cfgEq hcfg0]; fperm hm
        obtain ⟨sched0, hsch0_len, hm_sc0⟩ := swpSched_unpack hst.khdr.toBounds hreg_h
        obtain ⟨_, hmv_le_sc, _, _⟩ := swpSched_ub_eq hst.khdr.toBounds
        have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 :=
          vk_le_lt31 hst.khdr.toBounds.dense.cur_vars_le hst.khdr.toBounds.dense.max_vars_lt
        have htr_len := hst.tr_len; have hcv_le := hst.khdr.toBounds.dense.cur_vars_le
        have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
        refine wp_while_record_mem (ts := [i32, i32])
          (α := BitVec 32 × BitVec 32 × Nat × List (BitVec 32))
          (fun st => (st.1, st.2.1, ())) (fun st => nodes.length - st.2.2.1)
          (fun st mp => st.1.toNat ≤ h.max_vars.toNat + 1 ∧ VarsWalkCur nodes st.2.1 st.2.2.1 ∧
            st.2.2.2.length = swpSchedBytes h / 4 ∧
            VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
              st.2.2.2 ⋆ R) mp)
          (fun _ hJw => by
            sym =>
              fstep; exact hJw (0#32, vs.glue_used[6]'h6_bd, 0, sched0) m
                ⟨Nat.zero_le _, hcur_eq.symm ▸ vars_walk_init hs, hsch0_len,
                  by fperm hm_sc0⟩) ?_
        rintro Jw ⟨nsched, cur_s, k, sched⟩ mp ⟨hns_le, hwalk, hsch_len, hmp⟩ hJw
        rw [Blocks.get_here]; dsimp only at hns_le hwalk hsch_len hmp ⊢
        refine wp_join0 (fun m1 => ∃ sched', sched'.length = swpSchedBytes h / 4 ∧
          VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
            sched' ⋆ R) m1) ?_ ?_
        · rintro _ m1 ⟨sched', hsch'_len, hm1⟩; rw [Blocks.get_here]
          have hm1_reg : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m1 :=
            swpSched_pack hst.khdr.toBounds hsch'_len (by dsimp only [VarsMem] at hm1; fperm hm1)
          rw [swpSchedRegion_cfgEq hcfg0] at hm1_reg
          have hm1_v : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m1 := by
            unfold VarsMem; fperm hm1_reg
          have h23_bd := hst.gu_lt (i := (23#64 : BitVec 64).toNat) (by decide)
          have hm1_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm1_v
          sym => fsteps_nogrp; ftactic =>
            rename_i gu' hgu' _ hm'
            have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hst.gu_len
            have hsl' : (gu'[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
              rw [hgu']; unfold swpGuSchedLen
              rw [List.getElem?_set_self (by rw [hst.gu_len]; decide), Option.getD_some]
              exact hns_le
            have hst' := vars_set_gu hst hlen' hsl'
            have hm'' := vars_arr_reasm .glue_used (by decide) (by decide) gu'
              (array (t := i32) h.glue_used gu') rfl hm'
            exact vars_post_end_wp ctx hst' hm''
        · intro _ hJex
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hcur_ne : cur_s ≠ 0xFFFFFFFF#32 := by assumption
              obtain ⟨hk_lt, hcur_nat, hcur_lt, hwalk_nxt⟩ :=
                vars_walk_step hcv_lt31 hs hwalk hcur_ne
              have hns_z : (BitVec.setWidth 64 nsched).toNat = nsched.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans nsched.isLt (by decide))]
              have hns_le_mv : nsched.toNat ≤ h.max_vars.toNat := by
                have hle' : nsched.toNat % 2 ^ 64 ≤ h.max_vars.toNat := by assumption
                rwa [Nat.mod_eq_of_lt (Nat.lt_trans nsched.isLt (by decide))] at hle'
              have hns_bd : (BitVec.setWidth 64 nsched).toNat < sched.length :=
                hns_z ▸ hsch_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hns_le_mv) hmv_le_sc
              have hns1 : (nsched + 1).toNat = nsched.toNat + 1 :=
                vk_bv32_add1_mv1 hns_le_mv hst.khdr.toBounds.dense.max_vars_lt
              have hcur_z : (BitVec.setWidth 64 cur_s).toNat = cur_s.toNat := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cur_s.isLt (by decide))]
              have htr_idx' : h.cur_vars.toNat + cur_s.toNat < vs.tarjan_reach.length :=
                vk_tr_bd hcur_lt hcv_le htr_len
              have htr_idx : h.cur_vars.toNat + (BitVec.setWidth 64 cur_s).toNat <
                  vs.tarjan_reach.length := hcur_z ▸ htr_idx'
              have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmp
              sym => fsteps_nogrp; ftactic =>
                clear hmp_tr
                have hnxt_eq : vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx' =
                    vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]?.getD 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem htr_idx']; rfl
                refine wp_join_state1 (fun x : BitVec 32 => x)
                  (fun ns' m1 => ns'.toNat ≤ h.max_vars.toNat + 1 ∧ ∃ sched',
                    sched'.length = swpSchedBytes h / 4 ∧
                    VarsMem hp h vs (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
                      sched' ⋆ R) m1) ?_ ?_
                · rintro _ ns' m1 ⟨hns'_le, sched', hsch'_len, hm1⟩; rw [Blocks.get_here]
                  sym =>
                    fstep
                    exact hJw (ns', vs.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx',
                      k + 1, sched') m1
                      (by dsimp only; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hk_lt)
                      ⟨hns'_le, by dsimp only; rw [hnxt_eq]; exact hwalk_nxt, hsch'_len, hm1⟩
                · intro _ hJstep
                  refine vars_active_unasgn_wp hst cur_s hcur_lt hmp _ _ ?_ ?_
                  · sym => fsteps_nogrp; ftactic =>
                      rename_i sched' hsch' _ hm'
                      exact ⟨hns1 ▸ Nat.add_le_add_right hns_le_mv 1, sched',
                        by rw [hsch']; exact List.length_set.trans hsch_len,
                        by fperm hm'⟩
                  · sym => (fstep; exact hJstep _ _ ⟨hns_le, sched, hsch_len, hmp⟩)
            · ftactic => exact ⟨sched, hsch_len, hmp⟩
            · ftactic => exact ⟨sched, hsch_len, hmp⟩
private theorem vars_eq_sched_wp {Γ Q X F0 F_cur hp h₀ h vs neq R R' m} {J_next : Cont []}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach) (hm : VarsMem hp h vs R' m)
    (hJn : ∀ vs' m', VarsState F0 F_cur hp h₀ h vs' → VarsHwm h vs' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr →
      SweepSchedOk h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach →
      VarsMem hp h vs' R' m' → J_next () m') :
    wp Γ Q X (swVarsEqSchedAst hp h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< BitVec.signExtend 64 1#32) h.work_stk2 neq J_next) m := by
  unfold swVarsEqSchedAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hnl := vars_nlits_eq hst
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun st => (st.1, ()))
    (fun st => h.cur_vars.toNat - st.1.toNat)
    (fun st mp => st.1.toNat ≤ h.cur_vars.toNat ∧ VarsState F0 F_cur hp h₀ h st.2 ∧
      VarsHwm h st.2 ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) st.2.repr ∧
      SweepSchedOk h.cur_vars.toNat st.2.glue_used st.2.tarjan_reach ∧ VarsMem hp h st.2 R' mp)
    (fun _ hJe => by sym => (fstep; exact hJe (0#32, vs) m ⟨Nat.zero_le _, hst, hhwm, hrp, hsok,
      hm⟩)) ?_
  rintro Je ⟨ei, st⟩ mp ⟨hei_le, hst_i, hhwm_i, hrp_i, hsok_i, hmp⟩ hJe
  rw [Blocks.get_here]; dsimp only at hei_le hst_i hhwm_i hrp_i hsok_i hmp ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hei_z : (BitVec.setWidth 64 ei).toNat = ei.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ei.isLt (by decide))]
      have hei_lt : ei.toNat < h.cur_vars.toNat := by
        have h' : ei.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
        rwa [Nat.mod_eq_of_lt (Nat.lt_trans ei.isLt (by decide))] at h'
      have hei1 : (ei + 1#32).toNat = ei.toNat + 1 :=
        vk_bv32_add1_mv1 (Nat.le_trans (Nat.le_of_lt hei_lt) hcv)
          hst.khdr.toBounds.dense.max_vars_lt
      obtain ⟨h2ei, _, _, _, h2ei_lt⟩ :=
        sweep_bv32_shl1_props hei_lt hcv hst.khdr.toBounds.dense.max_vars_lt
      have hei_ws2 : (BitVec.setWidth 64 (ei <<< 1#32)).toNat < st.work_stk2.length :=
        h2ei ▸ hst_i.ws2_len.symm ▸ Nat.lt_of_succ_lt h2ei_lt
      have hmp_ws2 := vars_ext .work_stk2 (by decide) (array _ _) rfl hmp
      sym => fsteps_nogrp; ftactic =>
        clear hmp_ws2
        refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧ VarsHwm h st1 ∧
          CongReprInv F_cur (2 * h.cur_vars.toNat) st1.repr ∧
          SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧ VarsMem hp h st1 R' m1)
          (fun _ m1 ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩ => by
            rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic =>
              exact hJe (ei + 1#32, st1) m1
                (by dsimp only; rw [hei1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hei_lt)
                ⟨hei1 ▸ hei_lt, hst1, hhwm1, hrp1, hsok1, hm1⟩) ?_
        intro _ hJstep
        sym =>
          fsteps_nogrp
          · ftactic =>
            have h2ei_bd : 2 * ei.toNat < st.work_stk2.length :=
              hst_i.ws2_len.symm ▸ Nat.lt_of_succ_lt h2ei_lt
            have hlit_lt : (st.work_stk2[2 * ei.toNat]'h2ei_bd).toNat < 2 * h.cur_vars.toNat := by
              have h' : (st.work_stk2[2 * ei.toNat]'h2ei_bd).toNat % 2 ^ 64 <
                  (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat := by assumption
              rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnl] at h'
              exact h'
            refine vars_congFind_wp ctx.find hst_i hrp_i _ hlit_lt hmp fun rep st1 m1 hst1 hrp1
              hgu1 htr1 hsb1 _ hm1 => ?_
            have hhwm1 : VarsHwm h st1 := by
              dsimp only [VarsHwm] at hhwm_i ⊢; rw [hgu1, hsb1]; exact hhwm_i
            have hsok1 : SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach := by
              rw [hgu1, htr1]; exact hsok_i
            sym => fsteps_nogrp; ftactic =>
              refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧ VarsHwm h st2 ∧
                CongReprInv F_cur (2 * h.cur_vars.toNat) st2.repr ∧
                SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                VarsMem hp h st2 R' m2)
                (fun _ m2 h2 => by rw [Blocks.get_here]; sym => (fstep; exact hJstep m2 h2)) ?_
              intro _ hJr
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hrv_lt : (rep >>> 1#32).toNat < h.cur_vars.toNat := by
                    have h' : (rep >>> 1#32).toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
                    rwa [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at h'
                  obtain ⟨h2rv, _, _, hrvz, h2rv_lt⟩ :=
                    sweep_bv32_shl1_props hrv_lt hcv hst1.khdr.toBounds.dense.max_vars_lt
                  have hrv_fl : (BitVec.setWidth 64 (rep >>> 1#32)).toNat < st1.flags.length :=
                    hrvz ▸ vk_fl_bd hrv_lt hcv hst1.fl_len
                  have hrv_va : (BitVec.setWidth 64 ((rep >>> 1#32) <<< 1#32)).toNat <
                      st1.values.length := h2rv ▸ hst1.va_len.symm ▸ Nat.lt_of_succ_lt h2rv_lt
                  have hm1_fl := vars_ext .flags (by decide) (array _ _) rfl hm1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      clear hm1_fl
                      have hm1_va := vars_ext .values (by decide) (array _ _) rfl hm1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          clear hm1_va
                          refine vars_schedInner_wp ctx.sIn hst1 hhwm1 hsok1 (rep >>> 1#32) hm1
                            fun st2 m2 hst2 hhwm2 hsok2 hrp2 _ hm2 => by
                              sym =>
                                fstep
                                exact hJr m2 ⟨st2, hst2, hhwm2, hrp2 ▸ hrp1, hsok2, hm2⟩
                        · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
                    · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
                · ftactic => exact ⟨st1, hst1, hhwm1, hrp1, hsok1, hm1⟩
          · ftactic => exact ⟨st, hst_i, hhwm_i, hrp_i, hsok_i, hmp⟩
    · ftactic => exact hJn st mp hst_i hhwm_i hrp_i hsok_i hmp
    · ftactic => exact hJn st mp hst_i hhwm_i hrp_i hsok_i hmp
private theorem vars_main_body_wp {Γ Q X F0 F_cur hp h₀ h vs nodes rt0 tot_ticks swept_cnt R m}
    {v : BitVec 32} {J_loop : Cont [i64, i64]}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hv : v.toNat < h.cur_vars.toNat) (hsw_lt : swept_cnt.toNat < 4 * h.cur_vars.toNat + 64)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m)
    (hJl : ∀ tot' swc' h' vs' nodes' m', h.CfgEq h' → VarsState F0 F_cur hp h₀ h' vs' →
      VarsHwm h' vs' → CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      SweepSchedList h'.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes' →
      (swc' = swept_cnt ∧ nodes' = nodes ∨ swc'.toNat = swept_cnt.toNat + 1) →
      VarsMem hp h' vs' (swpSchedRegion h₀ ⋆ R) m' → J_loop (tot', swc', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMainBodyAst hp h.cur_vars h.flags h.values h.repr
      (h.cur_vars <<< BitVec.signExtend 64 1#32)
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64)
      h.work_stk2 rt0 tot_ticks swept_cnt v J_loop) m := by
  intro L; unfold swVarsMainBodyAst
  have hcv_le := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  obtain ⟨h2v, _, _, hvz, h2v_lt⟩ := sweep_bv32_shl1_props hv hcv_le
    hst.khdr.toBounds.dense.max_vars_lt
  refine vars_clr_sweep32_wp hst v hv hm _ fun vs1 m1 hst1 hgu1 htr1 hsb1 hrp1 hm1 => ?_
  have hhwm1 : VarsHwm h vs1 := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu1, hsb1]; exact hhwm
  have hrp1' : CongReprInv F_cur (2 * h.cur_vars.toNat) vs1.repr := hrp1 ▸ hrp
  have hs1 : SweepSchedList h.cur_vars.toNat vs1.glue_used vs1.tarjan_reach nodes := by
    rw [hgu1, htr1]; exact hs
  have hv_fl : (BitVec.setWidth 64 v).toNat < vs1.flags.length :=
    hvz ▸ vk_fl_bd hv hcv_le hst1.fl_len
  have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < vs1.values.length :=
    h2v ▸ hst1.va_len.symm ▸ Nat.lt_of_succ_lt h2v_lt
  have hm1_fl := vars_ext .flags (by decide) (array _ _) rfl hm1
  sym =>
    fsteps_nogrp
    · ftactic =>
      exact hJl tot_ticks swept_cnt h vs1 nodes m1 rfl hst1 hhwm1 hrp1' hs1
        (Or.inl ⟨rfl, rfl⟩) hm1
    · ftactic =>
      have hm1_va := vars_ext .values (by decide) (array _ _) rfl hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
          exact hJl tot_ticks swept_cnt h vs1 nodes m1 rfl hst1 hhwm1 hrp1' hs1
            (Or.inl ⟨rfl, rfl⟩) hm1
        · ftactic =>
          obtain ⟨hL, hmv_n, _, hk6_z, hk6_nat, h11_bd, _, h11_bd', _⟩ :=
            vars_k6_bounds hst1.khdr hst1.lens
          have hswc1 : (swept_cnt + 1#64).toNat = swept_cnt.toNat + 1 :=
            vk_bv64_add1_db hsw_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hcv_le) 64)
              hst.khdr.toBounds.dense.max_vars_lt
          have hm1_scr := vars_ext .scratch_buf (by decide) (array _ _) rfl hm1
          clear hm1_va hm1_fl hm1
          sym => fsteps_nogrp; ftactic =>
            rename_i m2' scr2 hscr2 _ hm2'
            have hscr2_len : scr2.length = h.scratch_cap.toNat := by
              rw [hscr2]; exact List.length_set.trans (hst1.lens .scratch_buf (by decide))
            let vs2 := vs1.set .scratch_buf scr2
            have hst2 := vars_set_arr hst1 .scratch_buf
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hscr2_len
            have hgu2 : vs2.glue_used = vs1.glue_used :=
              @ArrVals.get_set_ne vs1 .scratch_buf .glue_used (by decide) scr2
            have htr2 : vs2.tarjan_reach = vs1.tarjan_reach :=
              @ArrVals.get_set_ne vs1 .scratch_buf .tarjan_reach (by decide) scr2
            have hrp2 : vs2.repr = vs1.repr :=
              @ArrVals.get_set_ne vs1 .scratch_buf .repr (by decide) scr2
            have hsb2 : vs2.scratch_buf = scr2 := @ArrVals.get_set_self vs1 .scratch_buf scr2
            have hhwm2 : VarsHwm h vs2 := by
              dsimp only [VarsHwm] at hhwm1 ⊢; rw [hgu2, hsb2, hscr2, hk6_nat]
              exact kittenHwmClean_set_ticks hL (hk6_nat ▸ h11_bd') hhwm1 0#32
            have hs2 : SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes := by
              rw [hgu2, htr2]; exact hs1
            have hm2 := vars_arr_reasm .scratch_buf (by decide) (by decide) scr2
              (array (t := i32) h.scratch_buf scr2) rfl hm2'
            refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ mx => mx = m2') ?_
              (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
            rintro _ rem_t _ rfl; rw [Blocks.get_here]
            refine vars_sweepVar_wp ctx.var hst2 hhwm2 (hrp2 ▸ hrp1') hs2 v hv rem_t hm2
              fun rv h3 vs3 m3 hcfg3 hst3 hhwm3 hrp3 hs3 hrv3 huns3 hm3 => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                exact hst3.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
                  (fun _ => huns3 (by assumption)) hm3
              · ftactic =>
                refine wp_join0 (fun m4 => ∃ h4 vs4, h.CfgEq h4 ∧
                  VarsState F0 F_cur hp h₀ h4 vs4 ∧ VarsHwm h4 vs4 ∧
                  CongReprInv F_cur (2 * h4.cur_vars.toNat) vs4.repr ∧
                  SweepSchedList h4.cur_vars.toNat vs4.glue_used vs4.tarjan_reach nodes ∧
                  VarsMem hp h4 vs4 (swpSchedRegion h₀ ⋆ R) m4) ?_ ?_
                · rintro _ m4 ⟨h4, vs4, hcfg4, hst4, hhwm4, hrp4, hs4, hm4⟩; rw [Blocks.get_here]
                  have hsc4 : h4.scratch_cap = h.scratch_cap :=
                    congrArg FullHdrCfg.scratch_cap hcfg4
                  have hsb4_p : h4.scratch_buf = h.scratch_buf :=
                    congrArg FullHdrCfg.scratch_buf hcfg4
                  have hcv4 : h4.cur_vars = h.cur_vars := hst4.cv_eq.trans hst.cv_eq.symm
                  have hfl4_p : h4.flags = h.flags := congrArg FullHdrCfg.flags hcfg4
                  have hva4_p : h4.values = h.values := congrArg FullHdrCfg.values hcfg4
                  have hrp4_p : h4.repr = h.repr := congrArg FullHdrCfg.repr hcfg4
                  have hws4_p : h4.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg4
                  obtain ⟨_, hmv4_n, _, _, _, h11_4, h24_4, h11_4', h24_4'⟩ :=
                    vars_k6_bounds hst4.khdr hst4.lens
                  have h11_bd4 : 1280 + 2 * L.mv32.toNat + 11 < vs4.scratch_buf.length := by
                    dsimp only [L]; rw [← hsc4]; exact h11_4'
                  have h24_bd4 : 1280 + 2 * L.mv32.toNat + 24 < vs4.scratch_buf.length := by
                    dsimp only [L]; rw [← hsc4]; exact h24_4'
                  have hm4_scr := vars_ext .scratch_buf (by decide) (array _ _) rfl hm4
                  rw [hsb4_p] at hm4_scr
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join0 (fun m5 => ∃ vs5, VarsState F0 F_cur hp h₀ h4 vs5 ∧
                      VarsHwm h4 vs5 ∧ CongReprInv F_cur (2 * h4.cur_vars.toNat) vs5.repr ∧
                      SweepSchedOk h4.cur_vars.toNat vs5.glue_used vs5.tarjan_reach ∧
                      VarsMem hp h4 vs5 (swpSchedRegion h₀ ⋆ R) m5) ?_ ?_
                    · rintro _ m5 ⟨vs5, hst5, hhwm5, hrp5, ⟨nodes5, hs5⟩, hm5⟩
                      rw [Blocks.get_here]
                      sym =>
                        fstep
                        exact hJl _ (swept_cnt + 1#64) h4 vs5 nodes5 m5 hcfg4 hst5 hhwm5 hrp5 hs5
                          (Or.inr hswc1) hm5
                    · intro _ hJnext
                      clear hm4_scr
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hm4_scr2 := vars_ext .scratch_buf (by decide) (array _ _) rfl hm4
                          rw [hsb4_p] at hm4_scr2
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_expr_eq (by rw [hcv4, hfl4_p, hva4_p, hrp4_p, hws4_p])
                              (vars_eq_sched_wp ctx hst4 hhwm4 hrp4 ⟨nodes, hs4⟩ hm4
                                fun vs5 m5 hst5 hhwm5 hrp5 hsok5 hm5 =>
                                  hJnext m5 ⟨vs5, hst5, hhwm5, hrp5, hsok5, hm5⟩)
                        · ftactic => exact ⟨vs4, hst4, hhwm4, hrp4, ⟨nodes, hs4⟩, hm4⟩
                · intro _ hJdp
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      refine vars_denseProp_wp ctx.dp hst3 hm3 fun ok h4 vs4 m4 _ hcfg4 hst4 _
                        hok0 hout4 hm4 => ?_
                      have hsc4 : h4.scratch_cap = h3.scratch_cap :=
                        congrArg FullHdrCfg.scratch_cap hcfg4
                      have hcv4 : h4.cur_vars = h3.cur_vars := hst4.cv_eq.trans hst3.cv_eq.symm
                      have hgu4 : vs4.glue_used = vs3.glue_used := hout4 .glue_used (by decide)
                      have hsb4 : vs4.scratch_buf = vs3.scratch_buf :=
                        hout4 .scratch_buf (by decide)
                      have htr4 : vs4.tarjan_reach = vs3.tarjan_reach :=
                        hout4 .tarjan_reach (by decide)
                      have hrp4 : vs4.repr = vs3.repr := hout4 .repr (by decide)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          refine ⟨h4, vs4, hcfg4.trans hcfg3, hst4, ?_, ?_, ?_, hm4⟩
                          · rw [hsc4, hgu4, hsb4]; exact hhwm3
                          · rw [hcv4, hrp4]; exact hrp3
                          · rw [hcv4, hgu4, htr4]; exact hs3
                        · ftactic =>
                          exact hst4.ret ctx.post ctx.geom 20#64 (Or.inr rfl)
                            (fun _ => hok0 (by cases ok <;> first | rfl | contradiction |
                              exact absurd rfl (by assumption))) hm4
                    · ftactic => exact ⟨h3, vs3, hcfg3, hst3, hhwm3, hrp3, hs3, hm3⟩
private theorem vars_main_loop_wp {Γ Q X F0 F_cur hp h₀ h vs nodes rt0 R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hrp : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMainLoopAst hp h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      h.repr (h.cur_vars <<< BitVec.signExtend 64 1#32)
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64)
      h.work_stk2 rt0) m := by
  intro L; unfold swVarsMainLoopAst
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => ∃ h1 vs1 nodes1, h.CfgEq h1 ∧ VarsState F0 F_cur hp h₀ h1 vs1 ∧
      SweepSchedList h1.cur_vars.toNat vs1.glue_used vs1.tarjan_reach nodes1 ∧
      VarsMem hp h1 vs1 (swpSchedRegion h₀ ⋆ R) m1) ?_ ?_
  · rintro _ ⟨_, swc⟩ m1 ⟨h1, vs1, nodes1, hcfg1, hst1, hs1, hm1⟩; rw [Blocks.get_here]; dsimp only
    have hgu1 : h1.glue_used = h.glue_used := congrArg FullHdrCfg.glue_used hcfg1
    have hcv1 : h1.cur_vars = h.cur_vars := hst1.cv_eq.trans hst.cv_eq.symm
    have hfl1 : h1.flags = h.flags := congrArg FullHdrCfg.flags hcfg1
    have hva1 : h1.values = h.values := congrArg FullHdrCfg.values hcfg1
    have htr1 : h1.tarjan_reach = h.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hcfg1
    have har1 : h1.arena = h.arena := congrArg FullHdrCfg.arena hcfg1
    have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg1
    have hsb_eq : swpSchedBytes h1 = swpSchedBytes h := by unfold swpSchedBytes; rw [hmv1]
    exact wp_expr_eq (by rw [hgu1, hcv1, hfl1, hva1, htr1, har1, hsb_eq])
      (vars_post_wp ctx hst1 hs1 hm1)
  · intro _ hJp
    let lim := 4 * h.cur_vars.toNat + 64
    refine wp_while_record_mem (ts := [i64, i64])
      (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals × List Nat)
      (fun st => (st.1, st.2.1, ()))
      (fun st => (lim - st.2.1.toNat) * (h.cur_vars.toNat + 1) + st.2.2.2.2.length)
      (fun st mp => st.2.1.toNat ≤ lim ∧ h.CfgEq st.2.2.1 ∧
        VarsState F0 F_cur hp h₀ st.2.2.1 st.2.2.2.1 ∧ VarsHwm st.2.2.1 st.2.2.2.1 ∧
        CongReprInv F_cur (2 * st.2.2.1.cur_vars.toNat) st.2.2.2.1.repr ∧
        SweepSchedList st.2.2.1.cur_vars.toNat st.2.2.2.1.glue_used st.2.2.2.1.tarjan_reach
          st.2.2.2.2 ∧ VarsMem hp st.2.2.1 st.2.2.2.1 (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep
          exact hJl (0#64, 0#64, h, vs, nodes) m ⟨Nat.zero_le _, rfl, hst, hhwm, hrp, hs, hm⟩) ?_
    rintro Jl ⟨tot, swc, hi, vi, ni⟩ mp ⟨hswc_le, hcfgi, hsti, hhwmi, hrpi, hsi, hmpi⟩ hJl
    rw [Blocks.get_here]; dsimp only at hswc_le hcfgi hsti hhwmi hrpi hsi hmpi ⊢
    have hgui : hi.glue_used = h.glue_used := congrArg FullHdrCfg.glue_used hcfgi
    have hcvi : hi.cur_vars = h.cur_vars := hsti.cv_eq.trans hst.cv_eq.symm
    have hfli : hi.flags = h.flags := congrArg FullHdrCfg.flags hcfgi
    have hvai : hi.values = h.values := congrArg FullHdrCfg.values hcfgi
    have hrpi_p : hi.repr = h.repr := congrArg FullHdrCfg.repr hcfgi
    have hsbi_p : hi.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfgi
    have hsci_p : hi.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfgi
    have hws2i_p : hi.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfgi
    have h7_bd := hsti.gu_lt (i := (7#64 : BitVec 64).toNat) (by decide)
    have hmpi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpi
    rw [hgui] at hmpi_gu
    have hslim := vars_slim_eq hsti
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hswc_lt : swc.toNat < lim := by
          have h' : swc.toNat < ((h.cur_vars <<< BitVec.signExtend 64 2#32) + 64#64).toNat := by
            assumption
          rw [← hcvi, hslim, hcvi] at h'; exact h'
        clear hmpi_gu
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine vars_nextSched_wp ctx.sNext hsti hhwmi hsi hmpi
              fun v vi1 m1 hst1 hhwm1 hrp1 hpost1 hm1 => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hv_ff : v = 0xFFFFFFFF#32 := by assumption
                rcases hpost1 with ⟨_, _, hs1⟩ | ⟨hv_lt, _⟩
                · exact hJp (tot, swc) m1 ⟨hi, vi1, [], hcfgi, hst1, hs1, hm1⟩
                · have hcv1 := hst1.khdr.toBounds.dense.cur_vars_le
                  have hmx1 := hst1.khdr.toBounds.dense.max_vars_lt
                  rw [hv_ff] at hv_lt; exact absurd (Nat.lt_of_lt_of_le hv_lt hcv1)
                    (Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_trans hmx1 (by decide))))
              · ftactic =>
                have hv_ne : v ≠ 0xFFFFFFFF#32 := by assumption
                rcases hpost1 with ⟨hv_ff, _, _⟩ | ⟨hv_lt, nodes', hni_eq, hs1⟩
                · exact absurd hv_ff hv_ne
                · have hlen_lt : nodes'.length < ni.length := by rw [hni_eq]; simp
                  refine wp_expr_eq (by dsimp only [L]; rw [hcvi, hfli, hvai, hrpi_p, hsbi_p,
                      hsci_p, hws2i_p])
                    (vars_main_body_wp ctx hst1 hhwm1 (hrp1 ▸ hrpi) hs1 hv_lt
                      (by rw [hcvi]; exact hswc_lt)
                      hm1 fun tot' swc' h' vs' nodes'2 m' hcfg' hst' hhwm' hrp' hs' hmeas
                        hm' => ?_)
                  have hcv' : h'.cur_vars = h.cur_vars := hst'.cv_eq.trans hst.cv_eq.symm
                  have hmeas_lt : (lim - swc'.toNat) * (h.cur_vars.toNat + 1) + nodes'2.length <
                      (lim - swc.toNat) * (h.cur_vars.toNat + 1) + ni.length ∧
                        swc'.toNat ≤ lim := by
                    rcases hmeas with ⟨rfl, rfl⟩ | hinc
                    · exact ⟨Nat.add_lt_add_left hlen_lt _, hswc_le⟩
                    · have hlen_le : nodes'2.length ≤ h.cur_vars.toNat := by
                        rw [← hcv']; exact sweepSchedList_len_le hs'
                      have hmul : (lim - (swc.toNat + 1)) * (h.cur_vars.toNat + 1) +
                          (h.cur_vars.toNat + 1) = (lim - swc.toNat) * (h.cur_vars.toNat + 1) := by
                        have hsub : lim - swc.toNat = (lim - (swc.toNat + 1)) + 1 := by
                          rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hswc_lt)]
                        rw [hsub, Nat.add_mul, Nat.one_mul]
                      exact ⟨by
                        rw [hinc, ← hmul]; exact Nat.lt_of_lt_of_le
                          (Nat.add_lt_add_left (Nat.lt_succ_of_le hlen_le) _)
                          (Nat.le_add_right _ _),
                        hinc ▸ hswc_lt⟩
                  exact hJl (tot', swc', h', vs', nodes'2) m' hmeas_lt.1
                    ⟨hmeas_lt.2, FullHdr.CfgEq.trans hcfgi hcfg', hst', hhwm', hrp', hs', hm'⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
          · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
      · ftactic => exact hJp (tot, swc) mp ⟨hi, vi, ni, hcfgi, hsti, hsi, hmpi⟩
private theorem vars_init_repr_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsInitReprAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsInitReprAst
  have hnl := vars_nlits_eq hst; have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
      (fun st => (st.1, ()))
      (fun st => 2 * h.cur_vars.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ 2 * h.cur_vars.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
        (∀ j < st.1.toNat, st.2[j]?.getD 0#32 = BitVec.ofNat 32 j) ∧
        VarsMem hp h (vs.set .repr st.2) (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep; exact hJl (0#64, vs.repr) m ⟨Nat.zero_le _, hst.rp_len,
            fun _ hj => absurd hj (Nat.not_lt_zero _), by
              dsimp only; rw [show vs.set .repr vs.repr = vs from sweep_arrVals_set_self vs .repr]
              exact hm⟩) ?_
    rintro Jl ⟨ri, rp⟩ mp ⟨hri_le, hrp_len, hid, hmp⟩ hJl
    rw [Blocks.get_here]; dsimp only at hri_le hrp_len hid hmp ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hri_lt : ri.toNat < 2 * h.cur_vars.toNat := by
          have h' : ri.toNat < (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat := by assumption
          rwa [hnl] at h'
        have hri_bd : ri.toNat < rp.length := vk_2mv_bd hri_lt hcv hrp_len
        have h2cv_32 : 2 * h.cur_vars.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
            (Nat.lt_of_le_of_lt hcv hst.khdr.toBounds.dense.max_vars_lt) Nat.zero_lt_two)
            (by decide)
        have hri1 : (ri + 1#64).toNat = ri.toNat + 1 := vk_bv64_add1_db hri_lt
            (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
              (Nat.le_trans (Nat.mul_le_mul_left 4 hcv) (Nat.le_add_right _ 64)))
            hst.khdr.toBounds.dense.max_vars_lt
        have hmp_rp := vars_ext .repr (by decide) (array _ _) rfl hmp
        rw [show (vs.set .repr rp).repr = rp from @ArrVals.get_set_self vs .repr rp] at hmp_rp
        sym => fsteps_nogrp; ftactic =>
          rename_i m' rp' hrp' _ hm'
          have hrp'_len : rp'.length = 2 * h.max_vars.toNat := by
            rw [hrp']; exact List.length_set.trans hrp_len
          have hmp' : VarsMem hp h (vs.set .repr rp') (swpSchedRegion h₀ ⋆ R) m' := by
            have h1 := vars_arr_reasm (vs := vs.set .repr rp) .repr (by decide) (by decide) rp'
              (array (t := i32) h.repr rp') rfl hm'
            rwa [sweep_arrVals_set_set vs .repr rp rp'] at h1
          exact hJl (ri + 1#64, rp') m'
            (by dsimp only; rw [hri1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hri_lt)
            ⟨hri1 ▸ hri_lt, hrp'_len, fun j hj => by
              dsimp only at hj; rw [hri1] at hj; rw [hrp']
              by_cases hjr : j = ri.toNat
              · subst hjr; rw [List.getElem?_set_self hri_bd, Option.getD_some]
                exact BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (Nat.lt_trans hri_lt h2cv_32)])
              · rw [List.getElem?_set_ne (Ne.symm hjr)]
                exact hid j (sweep_lt_of_lt_succ_ne hj hjr), hmp'⟩
      · ftactic =>
        have hri_eq : ri.toNat = 2 * h.cur_vars.toNat := by
          have h' : ¬ (ri.toNat < (h.cur_vars <<< BitVec.signExtend 64 1#32).toNat) := by assumption
          rw [hnl] at h'; exact Nat.le_antisymm hri_le (Nat.not_lt.mp h')
        let vs' := vs.set .repr rp
        have hst' := vars_set_arr hst .repr (Or.inr (Or.inl rfl)) hrp_len
        have hgu' : vs'.glue_used = vs.glue_used :=
          @ArrVals.get_set_ne vs .repr .glue_used (by decide) rp
        have htr' : vs'.tarjan_reach = vs.tarjan_reach :=
          @ArrVals.get_set_ne vs .repr .tarjan_reach (by decide) rp
        have hsb' : vs'.scratch_buf = vs.scratch_buf :=
          @ArrVals.get_set_ne vs .repr .scratch_buf (by decide) rp
        have hhwm' : VarsHwm h vs' := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu', hsb']; exact hhwm
        have hs' : SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach nodes := by
          rw [hgu', htr']; exact hs
        have hrp_inv : CongReprInv F_cur (2 * h.cur_vars.toNat) vs'.repr := by
          rw [show vs'.repr = rp from @ArrVals.get_set_self vs .repr rp]
          exact congReprInv_init_id F_cur (2 * h.cur_vars.toNat) rp
            (hrp_len ▸ Nat.mul_le_mul_left 2 hcv)
            (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
              (Nat.lt_of_le_of_lt hcv hst.khdr.toBounds.dense.max_vars_lt) Nat.zero_lt_two)
              (by decide))
            (fun j hj => hid j (hri_eq.symm ▸ hj))
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ mx => mx = mp) ?_
            (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
          rintro _ rt0 _ rfl; rw [Blocks.get_here]
          exact vars_main_loop_wp ctx hst' hhwm' hrp_inv hs' hmp
private theorem vars_mark_inc_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsMarkIncAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsMarkIncAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv_lt31 : h.cur_vars.toNat < 2 ^ 31 := vk_le_lt31 hcv hst.khdr.toBounds.dense.max_vars_lt
  have htr_len := hst.tr_len
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64) (fun x => (x.1, x.2, ()))
    (fun _ m1 => m1 = m) ?_ ?_
  · rintro _ ⟨inc_c, _⟩ _ rfl; rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsHwm h vs2 ∧
      SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes ∧
      VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2)
      (fun _ m2 ⟨vs2, hst2, hhwm2, hs2, hm2⟩ => by
        rw [Blocks.get_here]; exact vars_init_repr_wp ctx hst2 hhwm2 hs2 hm2) ?_
    intro _ hJafter
    sym =>
      fsteps_nogrp
      · ftactic =>
        refine wp_join0 (fun m2 => ∃ vs2, VarsState F0 F_cur hp h₀ h vs2 ∧ VarsHwm h vs2 ∧
          SweepSchedList h.cur_vars.toNat vs2.glue_used vs2.tarjan_reach nodes ∧
          VarsMem hp h vs2 (swpSchedRegion h₀ ⋆ R) m2) ?_ ?_
        · rintro _ m2 ⟨vs2, hst2, hhwm2, hs2, hm2⟩; rw [Blocks.get_here]
          have h6_bd := hst2.gu_lt (i := 6) (by decide)
          have hm2_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm2
          sym => fsteps_nogrp; ftactic =>
            clear hm2_gu
            have hcur_eq : vs2.glue_used[6]'h6_bd =
                vs2.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 := by
              unfold swpGuFirst; rw [List.getElem?_eq_getElem h6_bd]; rfl
            refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × Nat × ArrVals)
              (fun st => (st.1, ())) (fun st => nodes.length - st.2.1)
              (fun st mp => VarsWalkCur nodes st.1 st.2.1 ∧ VarsState F0 F_cur hp h₀ h st.2.2 ∧
                VarsHwm h st.2.2 ∧
                SweepSchedList h.cur_vars.toNat st.2.2.glue_used st.2.2.tarjan_reach nodes ∧
                VarsMem hp h st.2.2 (swpSchedRegion h₀ ⋆ R) mp)
              (fun _ hJw => by
                sym =>
                  fstep; exact hJw (vs2.glue_used[6]'h6_bd, 0, vs2) m2
                    ⟨hcur_eq.symm ▸ vars_walk_init hs2, hst2, hhwm2, hs2, hm2⟩) ?_
            rintro Jw ⟨cur_s, k, vsk⟩ mp ⟨hwalk, hstk, hhwmk, hsk, hmpk⟩ hJw
            rw [Blocks.get_here]; dsimp only at hwalk hstk hhwmk hsk hmpk ⊢
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hcur_ne : cur_s ≠ 0xFFFFFFFF#32 := by assumption
                obtain ⟨hk_lt, hcur_nat, hcur_lt, hwalk_nxt⟩ :=
                  vars_walk_step hcv_lt31 hsk hwalk hcur_ne
                have hcur_z : (BitVec.setWidth 64 cur_s).toNat = cur_s.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cur_s.isLt (by decide))]
                have htr_idx' : h.cur_vars.toNat + cur_s.toNat < vsk.tarjan_reach.length :=
                  vk_tr_bd hcur_lt hcv hstk.tr_len
                have htr_idx : h.cur_vars.toNat + (BitVec.setWidth 64 cur_s).toNat <
                    vsk.tarjan_reach.length := hcur_z ▸ htr_idx'
                have hfl_idx : (BitVec.setWidth 64 cur_s).toNat < vsk.flags.length :=
                  hcur_z ▸ vk_fl_bd hcur_lt hcv hstk.fl_len
                have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmpk
                sym => fsteps_nogrp; ftactic =>
                  clear hmp_tr
                  have hnxt_eq : vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx' =
                      vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]?.getD 0xFFFFFFFF#32 := by
                    rw [List.getElem?_eq_getElem htr_idx']; rfl
                  have hmp_fl := vars_ext .flags (by decide) (array _ _) rfl hmpk
                  sym => fsteps_nogrp; ftactic =>
                    rename_i fl' hfl' _ hm'
                    have hfl'_len : fl'.length = h.max_vars.toNat := by
                      rw [hfl']; exact List.length_set.trans hstk.fl_len
                    let vsk' := vsk.set .flags fl'
                    have hstk' := vars_set_arr hstk .flags (Or.inl rfl) hfl'_len
                    have hguk : vsk'.glue_used = vsk.glue_used :=
                      @ArrVals.get_set_ne vsk .flags .glue_used (by decide) fl'
                    have htrk : vsk'.tarjan_reach = vsk.tarjan_reach :=
                      @ArrVals.get_set_ne vsk .flags .tarjan_reach (by decide) fl'
                    have hsbk : vsk'.scratch_buf = vsk.scratch_buf :=
                      @ArrVals.get_set_ne vsk .flags .scratch_buf (by decide) fl'
                    have hhwmk' : VarsHwm h vsk' := by
                      dsimp only [VarsHwm] at hhwmk ⊢; rw [hguk, hsbk]; exact hhwmk
                    have hsk' : SweepSchedList h.cur_vars.toNat vsk'.glue_used vsk'.tarjan_reach
                        nodes := by rw [hguk, htrk]; exact hsk
                    have hmpk' := vars_arr_reasm .flags (by decide) (by decide) fl'
                      (array (t := i32) h.flags fl') rfl hm'
                    exact hJw (vsk.tarjan_reach[h.cur_vars.toNat + cur_s.toNat]'htr_idx',
                      k + 1, vsk') _
                      (by dsimp only; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hk_lt)
                      ⟨by dsimp only; rw [hnxt_eq]; exact hwalk_nxt, hstk', hhwmk', hsk', hmpk'⟩
              · ftactic =>
                have h29_bd := hstk.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
                have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpk
                sym => fsteps_nogrp; ftactic =>
                  rename_i gu' hgu' _ hm'
                  have hlen' : gu'.length = 64 := by
                    rw [hgu']; exact List.length_set.trans hstk.gu_len
                  have hst' := vars_set_gu hstk hlen' (by
                    rw [hgu', List.getElem?_set_ne (by decide)]; exact hstk.slen)
                  have hgu_s : (vsk.set .glue_used gu').glue_used = gu' :=
                    @ArrVals.get_set_self vsk .glue_used gu'
                  have htr_s : (vsk.set .glue_used gu').tarjan_reach = vsk.tarjan_reach :=
                    @ArrVals.get_set_ne vsk .glue_used .tarjan_reach (by decide) gu'
                  have hsb_s : (vsk.set .glue_used gu').scratch_buf = vsk.scratch_buf :=
                    @ArrVals.get_set_ne vsk .glue_used .scratch_buf (by decide) gu'
                  refine ⟨vsk.set .glue_used gu', hst', ?_, ?_,
                    vars_arr_reasm .glue_used (by decide) (by decide) gu'
                      (array (t := i32) h.glue_used gu') rfl hm'⟩
                  · rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]; exact hhwmk
                  · rw [hgu_s, htr_s]
                    exact sweepSchedList_gu_eq hsk (by rw [hgu', List.getElem?_set_ne (by decide)])
                      (by rw [hgu', List.getElem?_set_ne (by decide)])
        · intro _ hJmark
          have h29_bd := hst.gu_lt (i := (29#64 : BitVec 64).toNat) (by decide)
          have h28_bd := hst.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
          have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i gu' hgu' _ hm'
              have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hst.gu_len
              have hst' := vars_set_gu hst hlen' (by
                rw [hgu', List.getElem?_set_ne (by decide)]; exact hst.slen)
              have hgu_s : (vs.set .glue_used gu').glue_used = gu' :=
                @ArrVals.get_set_self vs .glue_used gu'
              have htr_s : (vs.set .glue_used gu').tarjan_reach = vs.tarjan_reach :=
                @ArrVals.get_set_ne vs .glue_used .tarjan_reach (by decide) gu'
              have hsb_s : (vs.set .glue_used gu').scratch_buf = vs.scratch_buf :=
                @ArrVals.get_set_ne vs .glue_used .scratch_buf (by decide) gu'
              refine ⟨vs.set .glue_used gu', hst', ?_, ?_,
                vars_arr_reasm .glue_used (by decide) (by decide) gu'
                  (array (t := i32) h.glue_used gu') rfl hm'⟩
              · rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]; exact hhwm
              · rw [hgu_s, htr_s]
                exact sweepSchedList_gu_eq hs (by rw [hgu', List.getElem?_set_ne (by decide)])
                  (by rw [hgu', List.getElem?_set_ne (by decide)])
            · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
            · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
      · ftactic => exact ⟨vs, hst, hhwm, hs, hm⟩
  · intro _ hJinc
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
      (fun iv => h.cur_vars.toNat - iv.toNat)
      (fun iv mp => iv.toNat ≤ h.cur_vars.toNat ∧ mp = m)
      (fun _ hJl => by sym => (fstep; exact hJl 0#64 m ⟨Nat.zero_le _, rfl⟩)) ?_
    rintro Jl iv mp ⟨hiv_le, rfl⟩ hJl; rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiv_lt : iv.toNat < h.cur_vars.toNat := by assumption
        have hiv_fl : iv.toNat < vs.flags.length := vk_fl_bd hiv_lt hcv hst.fl_len
        have hiv1 : (iv + 1).toNat = iv.toNat + 1 := sweep_bv64_add1_of_lt hiv_lt
        have hm_fl := vars_ext .flags (by decide) (array _ _) rfl hm
        sym =>
          fsteps_nogrp
          · ftactic => exact hJinc (0#64 + 1#64, iv) mp rfl
          · ftactic => rw [hiv1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hiv_lt
          · ftactic => exact ⟨hiv1 ▸ hiv_lt, rfl⟩
      · ftactic => exact hJinc (0#64, iv) mp rfl
private theorem vars_collect_wp {Γ Q X F0 F_cur hp h₀ h vs nodes tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hs : SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsCollectAst hp tlim h.glue_used h.cur_vars h.flags h.values
      (h.tarjan_reach + h.cur_vars * 4#64) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
      L.mv32) m := by
  intro L; unfold swVarsCollectAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  refine vars_collectCands_wp ctx.cands hst hhwm hs hm
    fun nc vs1 m1 hst1 hhwm1 hs1 hnc hlt hnd hfresh hm1 => ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals × List Nat)
      (fun st => (st.1, ()))
      (fun st => nc.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ nc.toNat ∧ VarsState F0 F_cur hp h₀ h st.2.1 ∧ VarsHwm h st.2.1 ∧
        st.2.1.work_stk1 = vs1.work_stk1 ∧
        SweepSchedList h.cur_vars.toNat st.2.1.glue_used st.2.1.tarjan_reach st.2.2 ∧
        (∀ j, st.1.toNat ≤ j → j < nc.toNat → (vs1.work_stk1[j]?.getD 0#32).toNat ∉ st.2.2) ∧
        VarsMem hp h st.2.1 (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep; exact hJl (0#32, vs1, nodes) m1 ⟨Nat.zero_le _, hst1, hhwm1, rfl, hs1,
            fun j _ hj => hfresh j hj, hm1⟩) ?_
    rintro Jl ⟨si, vsi, ni⟩ mp ⟨hsi_le, hsti, hhwmi, hws1i, hsi, hfri, hmpi⟩ hJl
    rw [Blocks.get_here]; dsimp only at hsi_le hsti hhwmi hws1i hsi hfri hmpi ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hsi_lt : si.toNat < nc.toNat := by assumption
        have hsi_z : (BitVec.setWidth 64 si).toNat = si.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans si.isLt (by decide))]
        have hsi_cv : si.toNat < h.cur_vars.toNat := Nat.lt_of_lt_of_le hsi_lt hnc
        have hsi_bd' : si.toNat < vsi.work_stk1.length := vk_1_2mv_bd hsi_cv hcv hsti.ws1_len
        have hsi_bd : (BitVec.setWidth 64 si).toNat < vsi.work_stk1.length := hsi_z ▸ hsi_bd'
        have hsi1 : (si + 1#32).toNat = si.toNat + 1 := sweep_bv32_add1_of_lt hsi_lt
        have hmp_ws1 := vars_ext .work_stk1 (by decide) (array _ _) rfl hmpi
        sym => fsteps_nogrp; ftactic =>
          clear hmp_ws1
          have hv_eq : vsi.work_stk1[si.toNat]'hsi_bd' = vs1.work_stk1[si.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (vk_1_2mv_bd hsi_cv hcv hst1.ws1_len), Option.getD_some]
            simp only [hws1i]
          have hv_lt : (vs1.work_stk1[si.toNat]?.getD 0#32).toNat < h.cur_vars.toNat := hlt _ hsi_lt
          refine vars_schedOuter_wp ctx.sOut hsti hhwmi hsi _
            (fun _ => by rw [hv_eq]; exact hfri si.toNat (Nat.le_refl _) hsi_lt) hmpi
            fun vsi1 m2 hsti1 hhwmi1 hsi_s hws1_1 hm2 => ?_
          sym => fsteps_nogrp; ftactic =>
            simp only [hv_eq, hv_lt, ↓reduceIte] at hsi_s
            refine hJl (si + 1#32, vsi1, (vs1.work_stk1[si.toNat]?.getD 0#32).toNat :: ni) m2
              (by dsimp only; rw [hsi1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hsi_lt)
              ⟨hsi1 ▸ hsi_lt, hsti1, hhwmi1, hws1_1.trans hws1i, hsi_s, fun j hj1 hj2 => ?_,
                hm2⟩
            dsimp only at hj1; rw [hsi1] at hj1
            simp only [List.mem_cons, not_or]
            refine ⟨?_, hfri j (Nat.le_of_succ_le hj1) hj2⟩
            intro heq
            have h1 : j < vs1.work_stk1.length := vk_1_2mv_bd (Nat.lt_of_lt_of_le hj2 hnc) hcv
              hst1.ws1_len
            have h2 : si.toNat < vs1.work_stk1.length := vk_1_2mv_bd hsi_cv hcv hst1.ws1_len
            have hneq := hnd j hj2 si.toNat hsi_lt (Nat.ne_of_gt hj1)
            rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq hneq
            exact hneq (congrArg some (BitVec.eq_of_toNat_eq heq))
      · ftactic => exact vars_mark_inc_wp ctx hsti hhwmi hsi hmpi
private theorem vars_load_sched_wp {Γ Q X F0 F_cur hp h₀ h vs mo tlim slen R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hsok : SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach)
    (hslen : slen.toNat ≤ h.max_vars.toNat + 1) (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsLoadSchedAst hp tlim h.glue_used h.cur_vars h.flags h.values mo
      h.tarjan_reach (h.tarjan_reach + h.cur_vars * 4#64)
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) L.mv32 slen) m := by
  intro L; unfold swVarsLoadSchedAst
  have hcfg0 := hst.fr.hdr.cfg
  have hreg_h : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ R)) m := by
    dsimp only [VarsMem] at hm
    rw [swpSchedRegion_cfgEq hcfg0]; fperm hm
  obtain ⟨sched, hsch_len, hm_sc⟩ := swpSched_unpack hst.khdr.toBounds hreg_h
  obtain ⟨_, hmv_le_sc, _, _⟩ := swpSched_ub_eq hst.khdr.toBounds
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hm_rs : VarsMem hp h vs
      (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m := by
    unfold VarsMem; fperm hm_sc
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun st => (st.1, ()))
    (fun st => slen.toNat - st.1.toNat)
    (fun st mp => st.1.toNat ≤ slen.toNat ∧ VarsState F0 F_cur hp h₀ h st.2 ∧ VarsHwm h st.2 ∧
      SweepSchedOk h.cur_vars.toNat st.2.glue_used st.2.tarjan_reach ∧
      VarsMem hp h st.2 (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
        sched ⋆ R) mp)
    (fun _ hJl => by sym => (fstep; exact hJl (0#32, vs) m ⟨Nat.zero_le _, hst, hhwm, hsok,
      hm_rs⟩)) ?_
  rintro Jl ⟨si, st⟩ mp ⟨hsi_le, hsti, hhwmi, hsoki, hmpi⟩ hJl
  rw [Blocks.get_here]; dsimp only at hsi_le hsti hhwmi hsoki hmpi ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hsi_lt : si.toNat < slen.toNat := by assumption
      have hsi_z : (BitVec.setWidth 64 si).toNat = si.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans si.isLt (by decide))]
      have hsi_bd' : si.toNat < sched.length :=
        hsch_len.symm ▸ Nat.lt_of_lt_of_le hsi_lt (Nat.le_trans hslen hmv_le_sc)
      have hsi_bd : (BitVec.setWidth 64 si).toNat < sched.length := hsi_z ▸ hsi_bd'
      have hsi1 : (si + 1#32).toNat = si.toNat + 1 := sweep_bv32_add1_of_lt hsi_lt
      sym => fsteps_nogrp; ftactic =>
        let v := sched[si.toNat]'hsi_bd'
        refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧ VarsHwm h st1 ∧
          SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧
          VarsMem hp h st1 (array (t := i32) (h.arena - BitVec.ofNat 64 (swpSchedBytes h))
            sched ⋆ R) m1)
          (fun _ m1 ⟨st1, hst1, hhwm1, hsok1, hm1⟩ => by
            rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic =>
              exact hJl (si + 1#32, st1) m1
                (by dsimp only; rw [hsi1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hsi_lt)
                ⟨hsi1 ▸ hsi_lt, hst1, hhwm1, hsok1, hm1⟩) ?_
        intro _ hJc
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hv_z : (BitVec.setWidth 64 v).toNat = v.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
            have hv_lt : v.toNat < h.cur_vars.toNat := by
              have h' : v.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
              rwa [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))] at h'
            obtain ⟨h2v_z, h2v, h2v1, _, h2v_lt⟩ :=
              sweep_bv32_shl1_props hv_lt hcv hsti.khdr.toBounds.dense.max_vars_lt
            have hv_fl : (BitVec.setWidth 64 v).toNat < st.flags.length :=
              hv_z ▸ vk_fl_bd hv_lt hcv hsti.fl_len
            have hv_va : (BitVec.setWidth 64 (v <<< 1#32)).toNat < st.values.length :=
              h2v_z ▸ hsti.va_len.symm ▸ Nat.lt_of_succ_lt h2v_lt
            have hmpi_fl := vars_ext .flags (by decide) (array _ _) rfl hmpi
            sym =>
              fsteps_nogrp
              · ftactic =>
                clear hmpi_fl
                have hmpi_va := vars_ext .values (by decide) (array _ _) rfl hmpi
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    clear hmpi_va
                    refine wp_join0 (fun m1 => ∃ st1, VarsState F0 F_cur hp h₀ h st1 ∧
                      VarsHwm h st1 ∧
                      SweepSchedOk h.cur_vars.toNat st1.glue_used st1.tarjan_reach ∧
                      VarsMem hp h st1 (array (t := i32)
                        (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) sched ⋆ R) m1)
                      (fun _ m1 h1 => by rw [Blocks.get_here]; sym => (fstep; exact hJc m1 h1)) ?_
                    intro _ hJsk
                    have hv_tr1 : (BitVec.setWidth 64 v).toNat < st.tarjan_reach.length :=
                      hv_z ▸ vk_1_2mv_bd hv_lt hcv hsti.tr_len
                    have hv_tr2 : h.cur_vars.toNat + (BitVec.setWidth 64 v).toNat <
                        st.tarjan_reach.length := hv_z ▸ vk_tr_bd hv_lt hcv hsti.tr_len
                    have h6_bd := hsti.gu_lt (i := (6#64 : BitVec 64).toNat) (by decide)
                    have hmpi_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmpi
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        clear hmpi_tr
                        have hmpi_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmpi
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            clear hmpi_gu
                            refine vars_count_occ_wp ctx.occ hsti.khdr.toBounds.dense hsti.dw
                              hsti.lens (v <<< 1#32) mo
                              (h2v ▸ Nat.mul_lt_mul_of_pos_left hv_lt Nat.zero_lt_two)
                              hmpi fun dp hmp1 => by
                                sym => fsteps_nogrp; ftactic =>
                                  refine vars_count_occ_wp ctx.occ hsti.khdr.toBounds.dense hsti.dw
                                    hsti.lens ((v <<< 1#32) ||| 1#32) mo
                                    (h2v1 ▸ sweep_2mul_lt_of_lt hv_lt 1 (by decide)) hmp1
                                    fun dn hmp2 => ?_
                                  refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧
                                    VarsHwm h st2 ∧
                                    SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                                    VarsMem hp h st2
                                      (array (t := i32) (h.arena - BitVec.ofNat 64
                                        (swpSchedBytes h)) sched ⋆ R) m2)
                                    (fun _ m2 h2 => by
                                      rw [Blocks.get_here]; sym => (fstep; exact hJsk m2 h2)) ?_
                                  intro _ hJd
                                  refine wp_join0 (fun m2 => ∃ st2, VarsState F0 F_cur hp h₀ h st2 ∧
                                    VarsHwm h st2 ∧
                                    SweepSchedOk h.cur_vars.toNat st2.glue_used st2.tarjan_reach ∧
                                    VarsMem hp h st2
                                      (array (t := i32) (h.arena - BitVec.ofNat 64
                                        (swpSchedBytes h)) sched ⋆ R) m2) ?_ ?_
                                  · rintro _ m2 ⟨st2, hst2, hhwm2, hsok2, hm2⟩; rw [Blocks.get_here]
                                    refine vars_clr_sweep32_wp hst2 v hv_lt hm2 _
                                      fun st3 m3 hst3 hgu3 htr3 hsb3 _ hm3 => by
                                        sym =>
                                          fstep; exact hJd m3 ⟨st3, hst3,
                                            by rw [hgu3, hsb3]; exact hhwm2,
                                            by rw [hgu3, htr3]; exact hsok2, hm3⟩
                                  · intro _ hJcl
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        refine vars_schedInner_wp ctx.sIn hsti hhwmi hsoki v hmp2
                                          fun st2 m2 hst2 hhwm2 hsok2 _ _ hm2 => by
                                            sym => (fstep; exact hJd m2 ⟨st2, hst2, hhwm2, hsok2,
                                              hm2⟩)
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmp2⟩
                          · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                      · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
                  · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
              · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
          · ftactic => exact ⟨st, hsti, hhwmi, hsoki, hmpi⟩
    · ftactic =>
      have hm_reg : (swpSchedRegion h ⋆ (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs st ⋆ R)) mp :=
        swpSched_pack hsti.khdr.toBounds hsch_len (by fperm hmpi)
      rw [swpSchedRegion_cfgEq hcfg0] at hm_reg
      have hmp_v : VarsMem hp h st (swpSchedRegion h₀ ⋆ R) mp := by unfold VarsMem; fperm hm_reg
      have h23_bd := hsti.gu_lt (i := (23#64 : BitVec 64).toNat) (by decide)
      have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmp_v
      sym => fsteps_nogrp; ftactic =>
        rename_i gu' hgu' _ hm'
        have hlen' : gu'.length = 64 := by rw [hgu']; exact List.length_set.trans hsti.gu_len
        have hst' := vars_set_gu hsti hlen' (by
          rw [hgu']; unfold swpGuSchedLen
          rw [List.getElem?_set_self (by rw [hsti.gu_len]; decide), Option.getD_some]
          exact Nat.zero_le _)
        have hgu_s : (st.set .glue_used gu').glue_used = gu' :=
          @ArrVals.get_set_self st .glue_used gu'
        have htr_s : (st.set .glue_used gu').tarjan_reach = st.tarjan_reach :=
          @ArrVals.get_set_ne st .glue_used .tarjan_reach (by decide) gu'
        have hsb_s : (st.set .glue_used gu').scratch_buf = st.scratch_buf :=
          @ArrVals.get_set_ne st .glue_used .scratch_buf (by decide) gu'
        have hhwm' : VarsHwm h (st.set .glue_used gu') := by
          dsimp only [VarsHwm] at hhwmi ⊢; rw [hgu_s, hsb_s, hgu', List.getElem?_set_ne (by decide)]
          exact hhwmi
        obtain ⟨nodes, hs⟩ := hsoki
        have hs' : SweepSchedList h.cur_vars.toNat (st.set .glue_used gu').glue_used
            (st.set .glue_used gu').tarjan_reach nodes := by
          rw [hgu_s, htr_s]
          exact sweepSchedList_gu_eq hs (by rw [hgu', List.getElem?_set_ne (by decide)])
            (by rw [hgu', List.getElem?_set_ne (by decide)])
        have hm'' := vars_arr_reasm .glue_used (by decide) (by decide) gu'
          (array (t := i32) h.glue_used gu') rfl hm'
        exact vars_collect_wp ctx hst' hhwm' hs' hm''

set_option framecalc.foldPk false in
private theorem vars_init_sched_wp {Γ Q X F0 F_cur hp h₀ h vs mo tlim R m}
    (ctx : VarsCtx Γ F0 h₀ hp R Q) (hst : VarsState F0 F_cur hp h₀ h vs) (hhwm : VarsHwm h vs)
    (hf : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hl : vs.glue_used[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hm : VarsMem hp h vs (swpSchedRegion h₀ ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarsInitSchedAst hp tlim h.glue_used h.cur_vars h.flags h.values mo L.mv32) m := by
  intro L; unfold swVarsInitSchedAst
  have hcv := hst.khdr.toBounds.dense.cur_vars_le
  have hmx := hst.khdr.toBounds.dense.max_vars_lt; unfold dimacsBound at hmx
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
      (fun st => (st.1, ()))
      (fun st => h.cur_vars.toNat - st.1.toNat)
      (fun st mp => st.1.toNat ≤ h.cur_vars.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
        (∀ u < st.1.toNat, st.2[u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          st.2[h.cur_vars.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
        VarsMem hp h (vs.set .tarjan_reach st.2) (swpSchedRegion h₀ ⋆ R) mp)
      (fun _ hJl => by
        sym =>
          fstep; exact hJl (0#64, vs.tarjan_reach) m ⟨Nat.zero_le _, hst.tr_len,
            fun _ hu => absurd hu (Nat.not_lt_zero _), by
              dsimp only
              rw [show vs.set .tarjan_reach vs.tarjan_reach = vs from
                sweep_arrVals_set_self vs .tarjan_reach]
              exact hm⟩) ?_
    rintro Jl ⟨vi, trc⟩ mp ⟨hvi_le, htrc_len, hinit, hmp⟩ hJl
    rw [Blocks.get_here]; dsimp only at hvi_le htrc_len hinit hmp ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hvi_lt : vi.toNat < h.cur_vars.toNat := by assumption
        have hvi1 : (vi + 1#64).toNat = vi.toNat + 1 := sweep_bv64_add1_of_lt hvi_lt
        have hbd1 : vi.toNat < trc.length := vk_1_2mv_bd hvi_lt hcv htrc_len
        have hbd2 : vi.toNat + h.cur_vars.toNat < (trc.set vi.toNat 0xFFFFFFFF#32).length := by
          rw [List.length_set, Nat.add_comm]; exact vk_tr_bd hvi_lt hcv htrc_len
        have hmp_tr := vars_ext .tarjan_reach (by decide) (array _ _) rfl hmp
        rw [show (vs.set .tarjan_reach trc).tarjan_reach = trc from
          @ArrVals.get_set_self vs .tarjan_reach trc] at hmp_tr
        sym => fsteps_nogrp; ftactic =>
          rename_i m1' trc1 htrc1 _ _ m2' trc2 htrc2 _ hm'
          have htrc2_len : trc2.length = 2 * h.max_vars.toNat := by
            rw [htrc2, htrc1]; exact List.length_set.trans (List.length_set.trans htrc_len)
          have hmp' : VarsMem hp h (vs.set .tarjan_reach trc2) (swpSchedRegion h₀ ⋆ R) m2' := by
            have h1 := vars_arr_reasm (vs := vs.set .tarjan_reach trc) .tarjan_reach (by decide)
              (by decide) trc2 (array (t := i32) h.tarjan_reach trc2) rfl hm'
            rwa [sweep_arrVals_set_set vs .tarjan_reach trc trc2] at h1
          refine hJl (vi + 1#64, trc2) m2'
            (by dsimp only; rw [hvi1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hvi_lt)
            ⟨hvi1 ▸ hvi_lt, htrc2_len, fun u hu => ?_, hmp'⟩
          dsimp only at hu; rw [hvi1] at hu; rw [htrc2, htrc1]
          have hcv_pos : 0 < h.cur_vars.toNat := Nat.zero_lt_of_lt hvi_lt
          by_cases huv : u = vi.toNat
          · subst huv
            exact ⟨by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right hcv_pos)),
                        List.getElem?_set_self hbd1, Option.getD_some],
                   by rw [Nat.add_comm h.cur_vars.toNat vi.toNat,
                        List.getElem?_set_self hbd2, Option.getD_some]⟩
          · have hu_lt : u < vi.toNat := sweep_lt_of_lt_succ_ne hu huv
            exact ⟨by rw [List.getElem?_set_ne
                        (Nat.ne_of_gt (Nat.lt_trans hu_lt (Nat.lt_add_of_pos_right hcv_pos))),
                        List.getElem?_set_ne (Ne.symm huv)]
                      exact (hinit u hu_lt).1,
                   by rw [List.getElem?_set_ne (fun heq => huv (Nat.add_left_cancel
                        (Nat.add_comm vi.toNat h.cur_vars.toNat ▸ heq)).symm),
                        List.getElem?_set_ne
                          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hvi_lt (Nat.le_add_right _ u)))]
                      exact (hinit u hu_lt).2⟩
      · ftactic =>
        have hvi_eq : vi.toNat = h.cur_vars.toNat := by
          have h' : ¬ (vi.toNat < h.cur_vars.toNat) := by assumption
          exact Nat.le_antisymm hvi_le (Nat.not_lt.mp h')
        let vs' := vs.set .tarjan_reach trc
        have hst' := vars_set_arr hst .tarjan_reach (Or.inr (Or.inr (Or.inl rfl))) htrc_len
        have hgu' : vs'.glue_used = vs.glue_used :=
          @ArrVals.get_set_ne vs .tarjan_reach .glue_used (by decide) trc
        have hsb' : vs'.scratch_buf = vs.scratch_buf :=
          @ArrVals.get_set_ne vs .tarjan_reach .scratch_buf (by decide) trc
        have htr' : vs'.tarjan_reach = trc := @ArrVals.get_set_self vs .tarjan_reach trc
        have hhwm' : VarsHwm h vs' := by dsimp only [VarsHwm] at hhwm ⊢; rw [hgu', hsb']; exact hhwm
        have hs' : SweepSchedList h.cur_vars.toNat vs'.glue_used vs'.tarjan_reach [] := by
          rw [hgu', htr']
          exact sweepSchedList_empty hf hl (fun u hu => (hinit u (hvi_eq.symm ▸ hu)).1)
            (fun u hu => (hinit u (hvi_eq.symm ▸ hu)).2)
        have h23_bd := hst'.gu_lt (i := 23) (by decide)
        obtain ⟨hub, _, _, _⟩ := swpSched_ub_eq hst'.khdr.toBounds
        sym => fsteps_nogrp; ftactic =>
          have hmp_gu := vars_ext .glue_used (by decide) (array _ _) rfl hmp
          sym => fsteps_nogrp; ftactic =>
            clear hmp_gu
            have hsl_le : (vs'.glue_used[23]'h23_bd).toNat ≤ h.max_vars.toNat + 1 := by
              have h1 := hst'.slen; unfold swpGuSchedLen at h1
              rwa [List.getElem?_eq_getElem h23_bd, Option.getD_some] at h1
            have hub' : (((h.max_vars + 1) <<< (2 : Nat)) + 7) &&& ~~~7 =
                BitVec.ofNat 64 (swpSchedBytes h) := hub
            exact wp_expr_eq (by dsimp only; rw [hub']; rfl)
              (vars_load_sched_wp (mo := mo) (tlim := tlim) ctx hst' hhwm' ⟨[], hs'⟩ hsl_le hmp)

/-! ## 5. Top-Level `kissat_sweep_variables_wp` -/

set_option framecalc.foldPk false in
/-- FrameCalc `Func.wp` soundness proof for `kissat_sweep_variables`. -/
public theorem kissat_sweep_variables_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hSIn : Γ.Has "kissat_sweep_schedule_inner" sweepScheduleInnerSpec)
    (hSOut : Γ.Has "kissat_sweep_schedule_outer" sweepScheduleOuterSpec)
    (hSNext : Γ.Has "kissat_sweep_next_scheduled" sweepNextScheduledSpec)
    (hCands : Γ.Has "kissat_sweep_collect_candidates" sweepCollectCandsSpec)
    (hVar : Γ.Has "kissat_sweep_variable" sweepVarSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ args m Q X, sweepVarsSpec args m Q X → Func.wp Γ kissat_sweep_variables_body args m Q X := by
  rintro ⟨hp, budget, tlim, ⟨⟩⟩ m Q X
    ⟨h₀, F0, vs₀, R, hg₀, ⟨F_cur, hdw₀⟩, hlen₀, htmk₀, hslen₀, hm₀, hQ⟩
  let P0 : VarsF0 := (F0, arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
  let ctx : VarsCtx Γ P0 h₀ hp R Q :=
    ⟨hDenseProp, hOcc, hSIn, hSOut, hSNext, hCands, hVar, hFind, hQ, hg₀⟩
  unfold Func.wp; rw [swVarsTopAst_rfl]; unfold swVarsTopAst
  have hgu_len : vs₀.glue_used.length = 64 := hlen₀ .glue_used (by decide)
  have hm₀' : VarsMem hp h₀ vs₀ (swpSchedRegion h₀ ⋆ R) m := by
    dsimp only [VarsMem, FullHdr.At] at hm₀ ⊢; fperm hm₀
  have hm_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₀'
  clear hm₀'
  have h0_lt : (BitVec.signExtend 64 0#32).toNat < vs₀.glue_used.length := by rw [hgu_len]; decide
  have h1_lt : (BitVec.signExtend 64 1#32).toNat <
      (vs₀.glue_used.set 0 0#32).length := by rw [List.length_set, hgu_len]; decide
  have h2_lt : (BitVec.signExtend 64 2#32).toNat <
      ((vs₀.glue_used.set 0 0#32).set 1 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h3_lt : (BitVec.signExtend 64 3#32).toNat <
      (((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h4_lt : (BitVec.signExtend 64 4#32).toNat <
      ((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h33_lt : (BitVec.signExtend 64 33#32).toNat <
      (((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).length := by
    simp only [List.length_set, hgu_len]; decide
  have h32_lt : (BitVec.setWidth 64 32#32).toNat <
      ((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).length := by simp only [List.length_set, hgu_len]; decide
  have h6_lt : (BitVec.setWidth 64 6#32).toNat <
      (((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).set 32 0#32).length := by simp only [List.length_set, hgu_len]; decide
  have h7_lt : (BitVec.setWidth 64 7#32).toNat <
      ((((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set 4 0#32).set
        33 4294967295#32).set 32 0#32).set 6 4294967295#32).length := by
    simp only [List.length_set, hgu_len]; decide
  clear hm₀
  sym => fsteps_nogrp; ftactic =>
    rename_i g0 hg0 _ _ _ g1 hg1 _ _ _ g2 hg2 _ _ _ g3 hg3 _ _ _ g4 hg4 _ _ _ g5 hg5 _ _ _ g6 hg6
      _ _ _ g7 hg7 _ _ _ gu' hgu' _ hm'
    have hgu_eq : gu' = ((((((((vs₀.glue_used.set 0 0#32).set 1 0#32).set 2 0#32).set 3 0#32).set
        4 0#32).set 33 4294967295#32).set 32 0#32).set 6 4294967295#32).set 7 4294967295#32 := by
      rw [hgu', hg7, hg6, hg5, hg4, hg3, hg2, hg1, hg0]
    have hgu_len' : gu'.length = 64 := by rw [hgu_eq]; simp only [List.length_set, hgu_len]
    have h23_eq : gu'[swpGuSchedLen]? = vs₀.glue_used[swpGuSchedLen]? := by
      rw [hgu_eq]; unfold swpGuSchedLen; flist
    have h33_eq : gu'[swpGuHwm]?.getD 0#32 = 0xFFFFFFFF#32 := by rw [hgu_eq]; unfold swpGuHwm; flist
    have h6_eq : gu'[swpGuFirst]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      rw [hgu_eq]; unfold swpGuFirst; flist
    have h7_eq : gu'[swpGuLast]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
      rw [hgu_eq]; unfold swpGuLast; flist
    let vs1 := vs₀.set .glue_used gu'
    have hdw1 : SweepDenseInvW F0 F_cur h₀ vs1 := sweepDenseInvW_congr hdw₀ rfl rfl rfl rfl
      hdw₀.cur_level_zero rfl hdw₀.witness.inconsistent_sound
      (@ArrVals.get_set_ne vs₀ .glue_used .values (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .level (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .reason (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .trail (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .trail_pos (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .frame_trail (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .arena (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .watch_vec (by decide) gu')
      (@ArrVals.get_set_ne vs₀ .glue_used .watch_stk (by decide) gu') fun l hl => by
        rw [show vs1.lit_mark = vs₀.lit_mark from
          @ArrVals.get_set_ne vs₀ .glue_used .lit_mark (by decide) gu']
        exact hdw₀.lit_marks_clear l hl
    have hlen1 := arrLensOk_set hlen₀ .glue_used gu' hgu_len'
    have hm1' : VarsMem hp h₀ vs1 (swpSchedRegion h₀ ⋆ R) _ :=
      vars_arr_reasm .glue_used (by decide) (by decide) gu' (array (t := i32) h₀.glue_used gu') rfl
        hm'
    have htmk1 : SweepTmkZero h₀.cur_vars.toNat vs1.tarjan_mark := htmk₀
    have href1 : arenaClauseRefs vs1.arena h₀.arena_len.toNat =
        arenaClauseRefs vs₀.arena h₀.arena_len.toNat := rfl
    have hslen1 : (vs1.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h₀.max_vars.toNat + 1 := by
      rw [show vs1.glue_used = gu' from @ArrVals.get_set_self vs₀ .glue_used gu', h23_eq]
      exact hslen₀
    clear hm_gu
    have hret1 : Q (1#64, ()) _ := hQ 1#64 h₀ vs1 _ (SweepDenseFrame.refl hdw1.cur_level_zero)
      rfl (Nat.le_refl _) hg₀ ⟨F_cur, hdw1⟩ hlen1 href1 htmk1 hslen1 (Or.inl rfl)
      (fun h => by cases h) (by dsimp only [VarsMem, FullHdr.At] at hm1' ⊢; fperm hm1')
    refine wp_call_of_spec _ _ (hMaxV (h₀.scratch_cap, ()) _ _ X ?_)
    dsimp only [kittenMaxVarsSpec]
    sym =>
      fsteps_nogrp
      · ftactic => exact hret1
      · ftactic => exact hret1
      · ftactic => exact hret1
      · ftactic =>
        have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 ≠ 0#32 :=
          by assumption
        have hscr_ge : kittenMinScr ≤ h₀.scratch_cap.toNat :=
          Classical.byContradiction fun hlt => by
            have h0 : kittenMaxVars h₀.scratch_cap.toNat = 0 := by
              simp only [kittenMaxVars, Nat.lt_of_not_le hlt, ↓reduceIte]
            exact hmv_nz (by rw [h0]; rfl)
        have hkh₀ : SweepKittenHdr h₀ hp := ⟨hg₀, hscr_ge⟩
        have hst₀ : VarsState P0 F_cur hp h₀ h₀ vs1 := ⟨SweepDenseFrame.refl hdw1.cur_level_zero,
          rfl, Nat.le_refl _, hkh₀, hdw1, hlen1, htmk1, href1, hslen1⟩
        have hmv_eq := (vars_k6_bounds hkh₀ hlen1).2.2.1
        refine vars_denseProp_wp ctx.dp hst₀ hm1' fun ok h₁ vs₂ m₂ _ hcfg₁ hst₁ _ hok0 hout₁
          hm₂ => ?_
        have h28_bd := hst₁.gu_lt (i := (28#64 : BitVec 64).toNat) (by decide)
        have hgu_eq₁ : h₀.glue_used = h₁.glue_used := (congrArg FullHdrCfg.glue_used hcfg₁).symm
        have hgu_vs2 : vs₂.glue_used = gu' :=
          (hout₁ .glue_used (by decide)).trans (@ArrVals.get_set_self vs₀ .glue_used gu')
        have hhwm₁ : VarsHwm h₁ vs₂ := Or.inl (by rw [hgu_vs2]; exact h33_eq)
        have hmv_eq₁ : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 =
            (kittenLayoutOfCap h₁.scratch_cap.toNat).mv32 := by
          rw [← hmv_eq, show h₁.scratch_cap = h₀.scratch_cap from
            congrArg FullHdrCfg.scratch_cap hcfg₁]
        sym =>
          fsteps_nogrp
          · ftactic => exact hst₁.ret hQ hg₀ 1#64 (Or.inl rfl) (fun h => by cases h) hm₂
          · ftactic =>
            rw [hgu_eq₁]; have hm₂_gu := vars_ext .glue_used (by decide) (array _ _) rfl hm₂
            sym => fsteps_nogrp; ftactic =>
              refine vars_clamp_wp _ _ fun comp => by
                sym => fsteps_nogrp; ftactic =>
                  exact wp_expr_eq (by rw [hmv_eq₁])
                    (vars_init_sched_wp ctx hst₁ hhwm₁ (by rw [hgu_vs2]; exact h6_eq)
                      (by rw [hgu_vs2]; exact h7_eq) hm₂)
          · ftactic =>
            exact hst₁.ret hQ hg₀ 20#64 (Or.inr rfl) (fun _ => hok0 (by
              cases ok <;> first | rfl | contradiction | exact absurd rfl (by assumption))) hm₂

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
