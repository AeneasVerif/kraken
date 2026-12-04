/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduce_literal
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduction
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# Reduction Loop Helpers (`Proofs.Transitive.ReductionHelpers`)

Helper memory predicates, context lifting, and loop/step WP lemmas (`tr_red_post_wp`,
`tr_red_step2_wp`, `tr_red_step1_wp`, `tr_red_loop2_wp`) for `kissat_transitive_reduction`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

/-! ## 1. Memory Predicates, Context Lifting & Pure Helpers -/

/-- Memory footprint for `kissat_transitive_reduction` (`FullHdr`, M6 `ext`, `transReductionArrs`,
context frame `R_ctx`, and caller frame `R`). -/
@[expose] public def RedMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R_ctx R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R

public theorem redMem_eq_sort (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    RedMem hp h ext vs R_ctx R =
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        (ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs ⋆
          array64 (hp - 2304#64) ext ⋆ R_ctx ⋆ R)) := by
  unfold RedMem
  rw [arrSet_transRed_split_sort]
  simp only [FullHdr.At, sep_assoc]
  ac_rfl

public theorem redMem_congr_ws1 (hp : BitVec 64) {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {ws1' : List (BitVec 32)} {R_ctx R : Mem 64 → Prop} :
    RedMem hp h ext (vs.set .work_stk1 ws1') R_ctx R =
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        (ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs ⋆
          array64 (hp - 2304#64) ext ⋆ R_ctx ⋆ R)) := by
  rw [redMem_eq_sort]
  have h1 : (vs.set .work_stk1 ws1').work_stk1 = ws1' := rfl
  have h2 : (vs.set .work_stk1 ws1').score = vs.score := rfl
  have h3 : (vs.set .work_stk1 ws1').q_stamp = vs.q_stamp := rfl
  have h4 : ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) (vs.set .work_stk1 ws1') =
      ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs :=
    ArrSet.set_of_not_mem (h := h) (as := transReductionArrs.filter (· ∉ transSortArrs))
      (vs := vs) (a := .work_stk1) (by decide) ws1'
  rw [h1, h2, h3, h4]

/-- Lift `TransRedCtxOk Ctx` into a `TransLitCtxOk` predicate that fixes `.arena` and
`.work_stk1` across a single `kissat_transitive_reduce_literal` call. -/
@[expose] public def liftTransLitCtxAt
    (Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) (vs_ref : ArrVals) :
    BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop :=
  fun hp h vs_lit R_lit =>
    ∃ (vs_full : ArrVals) (R_red : Mem 64 → Prop),
      (∀ a ∈ transLitArrs, vs_full a = vs_lit a) ∧
      vs_full.arena = vs_ref.arena ∧
      vs_full.work_stk1 = vs_ref.work_stk1 ∧
      ArrLensOk h transRedExtraArrs vs_full ∧
      Ctx hp h vs_full R_red ∧
      R_lit = (ArrSet h transRedExtraArrs vs_full ⋆ R_red)

private theorem liftTransLitCtxAt_set
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    {vs_ref : ArrVals} (a : ArrayFieldTag) (ha_in : a ∈ transLitArrs)
    (ha_not : a ∉ transRedExtraArrs)
    (hset : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {xs : List (Val a.elemTy)}
        {R_ctx : Mem 64 → Prop},
      xs.length = (vs a).length → Ctx hp h vs R_ctx → Ctx hp h (vs.set a xs) R_ctx) :
    ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {xs : List (Val a.elemTy)}
        {R_lit : Mem 64 → Prop},
      xs.length = (vs a).length → liftTransLitCtxAt Ctx vs_ref hp h vs R_lit →
      liftTransLitCtxAt Ctx vs_ref hp h (vs.set a xs) R_lit := by
  rintro hp h vs xs R_lit hxs ⟨vs_f, R_r, hagr, har, hws1, hlens, hcx, rfl⟩
  have hxs_f : xs.length = (vs_f a).length := by
    change xs.length = (vs_f.get a).length
    change xs.length = (vs.get a).length at hxs
    rw [hxs, hagr a ha_in]
  have hne_ar : ArrayFieldTag.arena ≠ a := fun e => ha_not (e ▸ by decide)
  have hne_ws : ArrayFieldTag.work_stk1 ≠ a := fun e => ha_not (e ▸ by decide)
  refine ⟨vs_f.set a xs, R_r, fun b hb => ?_, ?_, ?_, ?_, hset hxs_f hcx, ?_⟩
  · by_cases hba : b = a
    · subst hba; rw [ArrVals.get_set_self, ArrVals.get_set_self]
    · rw [ArrVals.get_set_ne vs_f hba, ArrVals.get_set_ne vs hba]
      exact hagr b hb
  · change (vs_f.set a xs).get .arena = vs_ref.arena
    rw [ArrVals.get_set_ne vs_f hne_ar xs]; exact har
  · change (vs_f.set a xs).get .work_stk1 = vs_ref.work_stk1
    rw [ArrVals.get_set_ne vs_f hne_ws xs]; exact hws1
  · intro b hb
    have hne : b ≠ a := fun heq => ha_not (heq ▸ hb)
    change ((vs_f.set a xs) b).length = expectedArrLen h b
    rw [ArrVals.get_set_ne vs_f hne xs]
    exact hlens b hb
  · rw [ArrSet.set_of_not_mem (h := h) (as := transRedExtraArrs) (vs := vs_f) (a := a)
      ha_not xs]

public theorem liftTransLitCtxAt_ok
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (hCtx : TransRedCtxOk Ctx) (vs_ref : ArrVals) :
    TransLitCtxOk (liftTransLitCtxAt Ctx vs_ref) := by
  refine
    { hdr_step := ?_
      set_flags := liftTransLitCtxAt_set .flags (by decide) (by decide)
        (fun h1 h2 => hCtx.set_flags h1 h2)
      set_trail := liftTransLitCtxAt_set .trail (by decide) (by decide)
        (fun h1 h2 => hCtx.set_trail h1 h2)
      set_watch_vec := liftTransLitCtxAt_set .watch_vec (by decide) (by decide)
        (fun h1 h2 => hCtx.set_watch_vec h1 h2)
      set_watch_stk := liftTransLitCtxAt_set .watch_stk (by decide) (by decide)
        (fun h1 h2 => hCtx.set_watch_stk h1 h2) }
  rintro hp h h' vs R_lit hstep ⟨vs_f, R_r, hagr, har, hws1, hlens, hcx, rfl⟩
  have hc : h.CfgEq h' := transLitHdrStep_cfgEq hstep
  refine ⟨vs_f, R_r, hagr, har, hws1, arrLensOk_congr_hdr hc hlens,
    hCtx.hdr_step (transRedHdrStep_of_transLit hstep) hcx, ?_⟩
  rw [ArrSet.congr_hdr hc]

private theorem arrLensOk_merge_lit_extra {h : FullHdr} {vs_lit vs_full : ArrVals}
    (hl_lit : ArrLensOk h transLitArrs vs_lit)
    (hl_ex : ArrLensOk h transRedExtraArrs vs_full)
    (hagr : ∀ a ∈ transLitArrs, vs_full a = vs_lit a) :
    ArrLensOk h transReductionArrs vs_full := by
  intro a ha
  have hm : a ∈ transLitArrs ∨ a ∈ transRedExtraArrs := by
    have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
    rw [this, List.mem_append] at ha
    exact ha
  rcases hm with hal | hae
  · rw [hagr a hal]; exact hl_lit a hal
  · exact hl_ex a hae

private theorem coreWitnessInv_of_lit_agree {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs_lit vs_full : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs_lit)
    (hagr : ∀ a ∈ transLitArrs, vs_full a = vs_lit a)
    (har : vs_full.arena = vs_lit.arena) :
    CoreWitnessInv F0 F_cur h vs_full :=
  coreWitnessInv_congr_arrs hw
    (hagr .values (by decide)) (hagr .level (by decide)) (hagr .reason (by decide))
    (hagr .trail (by decide)) (hagr .trail_pos (by decide)) (hagr .frame_trail (by decide))
    (hagr .watch_vec (by decide)) har (hagr .watch_stk (by decide))

public theorem denseM6CapBounds_of_cfgEq {h h' : FullHdr} (hb : DenseM6CapBounds h)
    (hc : h.CfgEq h') : DenseM6CapBounds h' := by
  have hd : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hs : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  exact { delayed_cap_lt := by rw [hd]; exact hb.delayed_cap_lt
          scratch_cap_lt := by rw [hs]; exact hb.scratch_cap_lt }

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRel e1 e2) (h23 : M6ExtW2aRel e2 e3) : M6ExtW2aRel e1 e3 := fun h1 =>
  let ⟨hi2, hw12⟩ := h12 h1
  let ⟨hi3, hw23⟩ := h23 hi2
  ⟨hi3, fun k hk1 hk8 => (hw23 k hk1 hk8).trans (hw12 k hk1 hk8)⟩

/-- Header frame maintained across the reduction loop (`probing` may differ from `h0.probing`). -/
public structure TransRedLoopFrame (h h' : FullHdr) : Prop where
  hdr : DenseHdrFrame h h'
  arena_len : h'.arena_len = h.arena_len
  dense_mode : h'.dense_mode = 0#64
  cur_level_zero : h'.cur_level = 0#64
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat

public theorem transRedLoopFrame_trans {h₁ h₂ h₃ : FullHdr}
    (h12 : TransRedLoopFrame h₁ h₂) (h23 : TransRedLoopFrame h₂ h₃) :
    TransRedLoopFrame h₁ h₃ :=
  ⟨h12.hdr.trans h23.hdr, h23.arena_len.trans h12.arena_len, h23.dense_mode,
    h23.cur_level_zero, Nat.le_trans h23.fuel_le h12.fuel_le⟩

public theorem transRedLoopFrame_of_transReductionFrame {h h' : FullHdr}
    (hf : TransReductionFrame h h') : TransRedLoopFrame h h' :=
  ⟨hf.hdr, hf.arena_len, hf.dense_mode, hf.cur_level_zero, hf.fuel_le⟩

private theorem transRedLoopFrame_of_transLitFrame {h h' : FullHdr}
    (hf : TransLitFrame h h') : TransRedLoopFrame h h' :=
  transRedLoopFrame_of_transReductionFrame (TransReductionFrame.of_transLitFrame hf)

public theorem transRedLoopFrame_hdrStep {h : FullHdr} {as' : BitVec 64}
    (hdm : h.dense_mode = 0#64) (hl0 : h.cur_level = 0#64) :
    TransRedLoopFrame h (h.set_ant_sz as') :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hdm, hl0, Nat.le_refl _⟩

public theorem transRedHdrStep_probing (h : FullHdr) (pr' : BitVec 64) :
    TransRedHdrStep h (h.set_probing pr') := by
  rw [TransRedHdrStep]; cases h; rfl

public theorem transRedHdrStep_ant_sz (h : FullHdr) (as' : BitVec 64) :
    TransRedHdrStep h (h.set_ant_sz as') := by
  rw [TransRedHdrStep]; cases h; rfl

/-! ## 2. Post-Loop Defrag & Probing Restore (`trRedPostExpr`) -/

public abbrev trRedPostExpr (V : Ty → Type) (L : List Ty → Type)
    (hp ld_1 : V i64) (p_17 : Tup V [i64, i64]) : Expr V L [i64] :=
  Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p_18 : Tup V []) =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 520, ()) }
      fun p =>
    Expr.store (Arg.var ld_1) (Arg.var p.fst) (Expr.ret (Arg.var p_17.fst, ()))) Blocks.nil)
  fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 464, ()) }
    fun p_18 => Expr.load i64 (Arg.var p_18.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 2, ()) }
    fun p_19 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 40, ()) }
    fun p_20 => Expr.load i64 (Arg.var p_20.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
      args := (Arg.var p_19.fst, Arg.var ld, ()) } fun p_21 =>
  Expr.jnz (Arg.var p_21.fst)
    (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ()) fun _p =>
      Expr.jump Js.fst ())
    (Expr.jump Js.fst ())

public theorem tr_red_post_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    {strict : Bool} {hp saved_prob res : BitVec 64} {F0 : CNF Nat}
    {F_cur0 F_cur : List (List Nat)}
    {h0 h_ex : FullHdr} {ext0 ext_ex : List (BitVec 64)} {vs0 vs_ex : ArrVals}
    {pi : BitVec 64} {R_ctx_ex R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_ex : Mem 64}
    (hsaved : saved_prob = h0.probing)
    (hm6 : M6Geom hp ext_ex) (hrel : ExtRel ext0 ext_ex)
    (hbase : TransRedLoopBase h0 h_ex) (hb : DenseHdrBounds h_ex)
    (hl : ArrLensOk h_ex transReductionArrs vs_ex)
    (hw : CoreWitnessInv F0 F_cur h_ex vs_ex) (hwat : DenseWatchLargeOk h_ex vs_ex)
    (hstr : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_ex ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_ex.arena)
    (hres : res = 1#64 ∨ res = 20#64) (hu : res = 20#64 → F0.Unsat)
    (hcx : Ctx hp h_ex vs_ex R_ctx_ex) (hm : RedMem hp h_ex ext_ex vs_ex R_ctx_ex R m_ex)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F_cur' : List (List Nat)) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → h'.probing = h0.probing →
      (strict = true → TransReductionFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena ∧ F_cur' = F_cur0) →
      DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → Q (r, ()) m') :
    wp Γ Q X (trRedPostExpr Val Cont hp saved_prob (res, pi, ())) m_ex := by
  dsimp only [trRedPostExpr]
  refine wp_join0 (fun m_df => ∃ h_df vs_df F_cur_df R_ctx_df,
    TransRedLoopBase h0 h_df ∧ DenseHdrBounds h_df ∧
    ArrLensOk h_df transReductionArrs vs_df ∧ CoreWitnessInv F0 F_cur_df h_df vs_df ∧
    DenseWatchLargeOk h_df vs_df ∧
    (strict = true → F_cur_df = F_cur0 ∧ TransRedLoopFrame h0 h_df ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_df.arena) ∧
    Ctx hp h_df vs_df R_ctx_df ∧ RedMem hp h_df ext_ex vs_df R_ctx_df R m_df) ?_ ?_
  · rintro _ m_df ⟨h_df, vs_df, F_cur_df, R_ctx_df, hbase_d, hb_d, hl_d, hw_d, hwat_d, hstr_d,
      hcx_d, hm_d⟩
    rw [Blocks.get_here]
    dsimp only [RedMem] at hm_d
    sym =>
      fsteps
      ftactic =>
        rename_i m_out hm_out
        let h_out := h_df.set_probing saved_prob
        have hstep_o : TransRedHdrStep h_df h_out := transRedHdrStep_probing h_df saved_prob
        have hbase_o : TransRedLoopBase h0 h_out :=
          { cfg := hbase_d.cfg.trans (transRedHdrStep_cfgEq hstep_o)
            cur_vars := hbase_d.cur_vars
            dense_mode := hbase_d.dense_mode
            cur_level_zero := hbase_d.cur_level_zero
            fuel_le := hbase_d.fuel_le }
        have hpr_o : h_out.probing = h0.probing := hsaved
        have hstr_o : strict = true → TransReductionFrame h0 h_out ∧
            ArenaPermEq h0.arena_len.toNat vs0.arena vs_df.arena ∧ F_cur_df = F_cur0 := by
          intro hst
          obtain ⟨hf_d, hfr_d, hperm_d⟩ := hstr_d hst
          refine ⟨{ hdr := hfr_d.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    arena_len := hfr_d.arena_len
                    probing := hsaved
                    dense_mode := hfr_d.dense_mode
                    cur_level_zero := hfr_d.cur_level_zero
                    fuel_le := hfr_d.fuel_le }, hperm_d, hf_d⟩
        have hb_o : DenseHdrBounds h_out := denseHdrBounds_of_transRedHdrStep hstep_o hb_d
        have hl_o : ArrLensOk h_out transReductionArrs vs_df :=
          arrLensOk_congr_hdr (transRedHdrStep_cfgEq hstep_o) hl_d
        have hw_o : CoreWitnessInv F0 F_cur_df h_out vs_df :=
          coreWitnessInv_congr_hdr hw_d rfl rfl rfl rfl rfl rfl fun h => h
        have hwat_o : DenseWatchLargeOk h_out vs_df :=
          Proofs.Dense.denseWatchLargeOk_congr hwat_d rfl rfl rfl rfl rfl rfl rfl
        have hcx_o : Ctx hp h_out vs_df R_ctx_df := hCtx.hdr_step hstep_o hcx_d
        have h_rest_o : ArrSet h_out transReductionArrs vs_df =
            ArrSet h_df transReductionArrs vs_df := ArrSet.congr_hdr (by cases h_df; rfl)
        exact hQ res h_out ext_ex vs_df F_cur_df R_ctx_df m_out hm6 hrel hbase_o hpr_o hstr_o
          hb_o hl_o hw_o hwat_o hres hu hcx_o (by
            dsimp only [RedMem]; rw [h_rest_o]; dsimp only [h_out]
            simp only [FullHdr.At] at hm_out ⊢
            simp only [sep_assoc] at hm_out ⊢; exact hm_out)
  · intro Jdf hJdf
    dsimp only [RedMem] at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm_df : (Eq (h_ex.At hp) ⋆ ArrSet h_ex transReductionArrs vs_ex ⋆ R_ctx_ex ⋆
              (array64 (hp - 2304#64) ext_ex ⋆ R)) m_ex := by
            framecalc
          apply wp_call_of_spec
          refine hDefrag (hp, ()) m_ex _ _ ⟨h_ex, F0, F_cur, vs_ex, R_ctx_ex,
            array64 (hp - 2304#64) ext_ex ⋆ R, hb, hl, hw, hwat, hbase.cur_level_zero,
            hbase.dense_mode, hcx, hm_df,
            fun h_df vs_df R_ctx_df m_df htf h_ar hb_df hl_df hw_df hwat_df hcx_df hm_df' => ?_⟩
          refine hJdf m_df ⟨h_df, vs_df, F_cur, R_ctx_df,
            hbase.trans (TransRedLoopBase.of_transReductionFrame htf), hb_df, hl_df, hw_df,
            hwat_df, fun hst => ?_, hcx_df, by dsimp only [RedMem]; framecalc⟩
          obtain ⟨hf_e, hfr_e, hperm_e⟩ := hstr hst
          exact ⟨hf_e, transRedLoopFrame_trans hfr_e (transRedLoopFrame_of_transReductionFrame htf),
            h_ar ▸ hperm_e⟩
      · ftactic =>
          exact ⟨h_ex, vs_ex, F_cur, R_ctx_ex, hbase, hb, hl, hw, hwat, hstr, hcx, hm⟩

/-! ## 3. Second-Literal & Clear-`FL_TRANS` Reduction Step (`trRedStep2Expr`) -/

public abbrev trRedStep2Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64]) (L_cont : L [i64])
    (hp : V i64) (stop_early : V .bool) (ld_3 : V i64)
    (ld : V i32) (p_17 : Tup V [i64]) : Expr V L [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
    fun p_51 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_51.fst, Arg.imm 1, ()) }
    fun p_52 =>
  Expr.call (as := [i64, i32, .bool]) (bs := [.bool]) "kissat_transitive_reduce_literal"
    (Arg.var hp, Arg.var p_52.fst, Arg.var stop_early, ()) fun p_53 =>
  Expr.jnz (Arg.var p_53.fst) (
    Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ()) fun p_54 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
        args := (Arg.var p_54.fst, Arg.imm 1, ()) } fun p_55 =>
    Expr.jnz (Arg.var p_55.fst) (Expr.jump L_brk (Arg.imm 20, Arg.var p_17.fst, ())) (
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
        args := (Arg.var p_54.fst, Arg.imm 2, ()) } fun p_56 =>
    Expr.jnz (Arg.var p_56.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())) (
    Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p : Tup V []) =>
      Expr.jump L_cont (Arg.imm 1, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
      fun p_57 => Expr.load i64 (Arg.var p_57.fst) fun ld_11 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
        args := (Arg.var ld_11, Arg.imm 0, ()) } fun p_58 =>
    Expr.jnz (Arg.var p_58.fst) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
        fun p_59 => Expr.load i64 (Arg.var p_59.fst) fun ld_12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var ld_12, Arg.imm 0, ()) } fun p_60 =>
      Expr.jnz (Arg.var p_60.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 168, ()) }
          fun p => Expr.load i64 (Arg.var p.fst) fun ld_13 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
            args := (Arg.var ld_13, Arg.imm 0, ()) } fun p =>
        Expr.jnz (Arg.var p.fst) (
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld_3, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
            fun p_61 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64
              args := (Arg.var p_61.fst, Arg.imm 4, ()) } fun p_62 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld_3, Arg.var p_62.fst, ()) } fun p_63 =>
          Expr.load i32 (Arg.var p_63.fst) fun ld =>
          Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm (t := i32) 512, ()) }
            fun p_64 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.and i32
              args := (Arg.var ld, Arg.var p_64.fst, ()) } fun p_65 =>
          Expr.store (Arg.var p_65.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
          (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ()))))
  (Expr.jump L_brk (Arg.imm 20, Arg.var p_17.fst, ()))

private theorem tr_nodup_of_str {strict useNodup : Bool} {h0 h_l : FullHdr}
    {vs0 vs_f : ArrVals} {F_cur_l F_cur0 : List (List Nat)}
    (hnd0 : useNodup = true → strict = true ∧ ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hstr_0l : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_l ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_f.arena) :
    useNodup = true → ArenaVarsNodup h_l.arena_len.toNat vs_f.arena := by
  intro hu
  obtain ⟨hst, hnd⟩ := hnd0 hu
  obtain ⟨_, hfr_l, hperm_l⟩ := hstr_0l hst
  exact hfr_l.arena_len ▸ arenaPermEq_arenaVarsNodup hperm_l hnd

private theorem tr_call_prop_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    {useNodup : Bool}
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur_l : List (List Nat)}
    {h_l : FullHdr} {ext_k : List (BitVec 64)} {vs_f : ArrVals}
    {R_f R : Mem 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost} {m_l : Mem 64}
    (hm6 : M6Geom hp ext_k) (hb_l : DenseHdrBounds h_l) (hcap_l : DenseM6CapBounds h_l)
    (hl_f : ArrLensOk h_l transReductionArrs vs_f) (hw_f : CoreWitnessInv F0 F_cur_l h_l vs_f)
    (hwat_f : DenseWatchLargeOk h_l vs_f)
    (hnd_f : useNodup = true → ArenaVarsNodup h_l.arena_len.toNat vs_f.arena)
    (hcl0 : h_l.cur_level = 0#64) (hdm : h_l.dense_mode = 0#64) (hcx_f : Ctx hp h_l vs_f R_f)
    (hm_f : RedMem hp h_l ext_k vs_f R_f R m_l) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r1 : BitVec 64) (h_p : FullHdr) (ext1 : List (BitVec 64)) (vs_p : ArrVals)
        (R_p : Mem 64 → Prop) (m_p : Mem 64),
      M6Geom hp ext1 → ExtRel ext_k ext1 → TransReductionFrame h_l h_p → DenseHdrBounds h_p →
      ArrLensOk h_p transReductionArrs vs_p → CoreWitnessInv F0 F_cur_l h_p vs_p →
      DenseWatchLargeOk h_p vs_p → ArenaPermEq h_l.arena_len.toNat vs_f.arena vs_p.arena →
      vs_p.work_stk1 = vs_f.work_stk1 → (r1 = 0#64 ∨ r1 = 1#64 ∨ r1 = 2#64) →
      (r1 = 1#64 → F0.Unsat) → Ctx hp h_p vs_p R_p →
      (Eq (h_p.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h_p transReductionArrs vs_p ⋆ R_p ⋆ R) m_p →
      wp Γ Q X (k (r1, ())) m_p) :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_search_propagate" [i64] [i64]
      (Arg.var hp, ()) k) m_l := by
  dsimp only [RedMem] at hm_f
  cases useNodup
  · exact wp_call_of_spec _ _ (hProp (hp, ()) m_l _ _ ⟨h_l, F0, F_cur_l, ext_k, vs_f, R_f, R,
      hm6, hb_l, hcap_l, hl_f, hw_f, hwat_f, hcl0, hdm, hcx_f, hm_f, hk⟩)
  · exact wp_call_of_spec _ _ (hProp (hp, ()) m_l _ _ ⟨h_l, F0, F_cur_l, ext_k, vs_f, R_f, R,
      hm6, hb_l, hcap_l, hl_f, hw_f, hwat_f, hnd_f rfl, hcl0, hdm, hcx_f, hm_f, hk⟩)

private theorem tr_red_step2_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    {strict useNodup : Bool}
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {stop_early : Bool} {pv : BitVec 32} {pi : BitVec 64}
    {F0 : CNF Nat} {F_cur0 F_cur : List (List Nat)}
    {h0 h_k : FullHdr} {ext0 ext_k : List (BitVec 64)} {vs0 vs_k : ArrVals} {pn : Nat}
    {L_brk : Cont [i64, i64]} {L_cont : Cont [i64]}
    {R_ctx_k R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_k : Mem 64}
    (hm6 : M6Geom hp ext_k) (hrel : ExtRel ext0 ext_k)
    (hbase : TransRedLoopBase h0 h_k) (hb : DenseHdrBounds h_k) (hcap : DenseM6CapBounds h_k)
    (hl : ArrLensOk h_k transReductionArrs vs_k)
    (hw : CoreWitnessInv F0 F_cur h_k vs_k) (hwat : DenseWatchLargeOk h_k vs_k)
    (hstr : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena)
    (hnd0 : useNodup = true → strict = true ∧ ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hws1 : ∀ idx < pn, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat)
    (hpv_lt : pv.toNat < h_k.cur_vars.toNat) (_hflg_eq : h_k.flags = h0.flags)
    (hcx : Ctx hp h_k vs_k R_ctx_k) (hm : RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    (hBrk : ∀ res ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi, ()) m')
    (hCont : ∀ ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (∀ idx < pn, (vs'.work_stk1[idx]?.getD 0#32).toNat < h'.cur_vars.toNat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_cont (1#64, ()) m') :
    wp Γ Q X (trRedStep2Expr Val Cont L_brk L_cont hp stop_early h0.flags pv (pi, ())) m_k := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hb.cur_vars_le
  have hlit_bounds := tr_bv32_shl1_lt hpv_lt (by omega)
  dsimp only [trRedStep2Expr]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      have hm_lit : (Eq (h_k.At hp) ⋆ ArrSet h_k transLitArrs vs_k ⋆
          (ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k) ⋆
          (array64 (hp - 2304#64) ext_k ⋆ R)) m_k := by
        dsimp only [RedMem] at hm; rw [arrSet_transReduction_eq_lit_extra] at hm; framecalc
      refine hLit vs_k (hp, (pv <<< (1 : Nat)) ||| 1#32, stop_early, ()) m_k _ _
        ⟨h_k, F0, F_cur, vs_k, ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k,
          array64 (hp - 2304#64) ext_k ⋆ R, hb,
          fun a ha => hl a (by
            have hsub : ∀ x ∈ transLitArrs, x ∈ transReductionArrs := by decide
            exact hsub a ha),
          hw, hwat, hbase.cur_level_zero, hbase.dense_mode, hlit_bounds.2.2.2, rfl,
          ⟨vs_k, R_ctx_k, fun _ _ => rfl, fun _ h => Option.some.inj h, rfl,
            fun a ha => hl a (by
              have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
              rw [this, List.mem_append]; exact Or.inr ha), hcx, rfl⟩,
          hm_lit,
          fun ok h_l vs_l vs_ar_l F_cur_l R_l m_l hbase_l hl_str hb_l hl_l hw_l hwat_l hu_l
            hcx_l hm_l => ?_⟩
      rcases hcx_l with ⟨vs_f, R_f, hagr_f, har_out_l, hws1_f, hl_ex_f, hcx_f, rfl⟩
      have har_eq : vs_f.arena = vs_ar_l := har_out_l vs_ar_l rfl
      have hl_f := arrLensOk_merge_lit_extra hl_l hl_ex_f hagr_f
      have hne_lit_ar : ArrayFieldTag.arena ∉ transLitArrs := by decide
      have hw_f : CoreWitnessInv F0 F_cur_l h_l vs_f :=
        coreWitnessInv_of_lit_agree hw_l
          (fun a ha => (hagr_f a ha).trans
            (ArrVals.get_set_ne (a := .arena) (b := a) vs_l
              (fun (e : a = .arena) => hne_lit_ar (e ▸ ha)) vs_ar_l).symm) har_eq
      have hwat_f : DenseWatchLargeOk h_l vs_f :=
        Proofs.Dense.denseWatchLargeOk_congr hwat_l rfl rfl rfl rfl har_eq
          ((hagr_f .watch_vec (by decide)).trans
            (ArrVals.get_set_ne (a := .arena) (b := .watch_vec) vs_l (by decide) vs_ar_l).symm)
          ((hagr_f .watch_stk (by decide)).trans
            (ArrVals.get_set_ne (a := .arena) (b := .watch_stk) vs_l (by decide) vs_ar_l).symm)
      have hbase_0l : TransRedLoopBase h0 h_l := hbase.trans hbase_l
      have hstr_0l : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_l ∧
          ArenaPermEq h0.arena_len.toNat vs0.arena vs_f.arena := by
        intro hst
        obtain ⟨hf_k, hfr_k, hperm_k⟩ := hstr hst
        obtain ⟨htf_l, har_l, hf_l⟩ := hl_str hst
        refine ⟨hf_l.trans hf_k,
          transRedLoopFrame_trans hfr_k (transRedLoopFrame_of_transLitFrame htf_l), ?_⟩
        rw [har_eq, har_l]; exact hperm_k
      have hcap_l := denseM6CapBounds_of_cfgEq hcap hbase_l.cfg
      have hws1_l : ∀ idx < pn, (vs_f.work_stk1[idx]?.getD 0#32).toNat < h_l.cur_vars.toNat := by
        rw [hws1_f, hbase_l.cur_vars]; exact hws1
      have hm_f : RedMem hp h_l ext_k vs_f R_f R m_l := by
        dsimp only [RedMem]
        rw [arrSet_transReduction_eq_lit_extra, ArrSet.congr_vals hagr_f]
        have heq_m :
            (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_k ⋆
              (ArrSet h_l transLitArrs vs_l ⋆ ArrSet h_l transRedExtraArrs vs_f) ⋆ R_f ⋆ R) =
            (Eq (h_l.At hp) ⋆ ArrSet h_l transLitArrs vs_l ⋆
              (ArrSet h_l transRedExtraArrs vs_f ⋆ R_f) ⋆ (array64 (hp - 2304#64) ext_k ⋆ R)) := by
          ac_rfl
        rw [heq_m]
        exact hm_l
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine tr_call_prop_wp hProp hm6 hb_l hcap_l hl_f hw_f hwat_f
              (tr_nodup_of_str hnd0 hstr_0l) hbase_0l.cur_level_zero hbase_0l.dense_mode
              hcx_f hm_f _ fun r2 h_p ext2 vs_p R_p m_p hm6_p hrel_p htf_p hb_p hl_p hw_p
                hwat_p hperm_p hws1_p hr_p hu_p hcx_p hm_p => ?_
            have hbase_0p : TransRedLoopBase h0 h_p :=
              hbase_0l.trans (TransRedLoopBase.of_transReductionFrame htf_p)
            have hstr_0p : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_p ∧
                ArenaPermEq h0.arena_len.toNat vs0.arena vs_p.arena := by
              intro hst
              obtain ⟨hf_l, hfr_l, hperm_l⟩ := hstr_0l hst
              refine ⟨hf_l,
                transRedLoopFrame_trans hfr_l (transRedLoopFrame_of_transReductionFrame htf_p), ?_⟩
              have haleq : h0.arena_len.toNat = h_l.arena_len.toNat := by rw [hfr_l.arena_len]
              rw [haleq] at hperm_l ⊢
              exact arenaPermEq_trans hperm_l hperm_p
            have hcap_p := denseM6CapBounds_of_cfgEq hcap_l htf_p.hdr.cfg
            have hrel_0p := hExtTrans hrel hrel_p
            have hws1_0p : ∀ idx < pn,
                (vs_p.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat := by
              rw [hws1_p, htf_p.hdr.cur_vars]; exact hws1_l
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hr1 : r2 = 1#64 := by assumption
                  exact hBrk 20#64 ext2 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p hl_p
                    hw_p hwat_p hstr_0p (Or.inr rfl) (fun _ => hu_p hr1) hcx_p hm_p
              · ftactic =>
                  exact hBrk 1#64 ext2 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p hl_p
                    hw_p hwat_p hstr_0p (Or.inl rfl) (fun h => by cases h) hcx_p hm_p
              · ftactic =>
                  refine wp_join0 (fun m_j => ∃ vs_j R_ctx_j,
                    ArrLensOk h_p transReductionArrs vs_j ∧
                    CoreWitnessInv F0 F_cur_l h_p vs_j ∧ DenseWatchLargeOk h_p vs_j ∧
                    (strict = true → ArenaPermEq h0.arena_len.toNat vs0.arena vs_j.arena) ∧
                    (∀ idx < pn, (vs_j.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat) ∧
                    Ctx hp h_p vs_j R_ctx_j ∧ RedMem hp h_p ext2 vs_j R_ctx_j R m_j) ?_ ?_
                  · rintro _ m_j ⟨vs_j, R_ctx_j, hl_j, hw_j, hwat_j, hperm_j, hws1_j, hcx_j, hm_j⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        refine hCont ext2 h_p vs_j F_cur_l R_ctx_j m_j hm6_p hrel_0p hbase_0p hb_p
                          hcap_p hl_j hw_j hwat_j (fun hst => ?_) hws1_j hcx_j hm_j
                        obtain ⟨hf_p, hfr_p, _⟩ := hstr_0p hst
                        exact ⟨hf_p, hfr_p, hperm_j hst⟩
                  · intro Jfin hJfin
                    have h_p_mv := hb_p.max_vars_lt; unfold dimacsBound at h_p_mv
                    have h_p_cv := hb_p.cur_vars_le
                    have hpv_p : pv.toNat < h_p.cur_vars.toNat := by
                      rw [hbase_0p.cur_vars, ← hbase.cur_vars]; exact hpv_lt
                    have hpv_flen : pv.toNat < vs_p.flags.length := by
                      change pv.toNat < (vs_p.get .flags).length
                      rw [hl_p .flags (by decide)]; simp [expectedArrLen]; omega
                    have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
                    have hpv_idx : (BitVec.setWidth 64 pv * 4#64).toNat / 4 = pv.toNat := by
                      bv_omega
                    have hflg_p : h_p.flags = h0.flags := congrArg FullHdrCfg.flags hbase_0p.cfg
                    have hm_p_save : RedMem hp h_p ext2 vs_p R_p R m_p := hm_p
                    rw [ArrSet.carve [.flags] (by decide) transReductionArrs_nodup
                      (by decide)] at hm_p
                    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm_p
                    rw [hflg_p] at hm_p
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_f pk_f hpk_f _ hm_f'
                          let vs_f' := vs_p.set .flags pk_f
                          have hpk_len : pk_f.length = vs_p.flags.length := by
                            rw [hpk_f, List.length_set]
                          have hl_f' : ArrLensOk h_p transReductionArrs vs_f' :=
                            arrLensOk_set hl_p hpk_len
                          have hw_f' : CoreWitnessInv F0 F_cur_l h_p vs_f' :=
                            coreWitnessInv_congr_arrs hw_p rfl rfl rfl rfl rfl rfl rfl rfl rfl
                          have hwat_f' : DenseWatchLargeOk h_p vs_f' :=
                            Proofs.Dense.denseWatchLargeOk_congr hwat_p rfl rfl rfl rfl rfl rfl rfl
                          have hcx_f' : Ctx hp h_p vs_f' R_p := hCtx.set_flags hpk_len hcx_p
                          have hws1_f' : ∀ idx < pn,
                              (vs_f'.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat :=
                            hws1_0p
                          have hrest_f' :
                              ArrSet h_p (transReductionArrs.filter (· ∉ [.flags])) vs_f' =
                              ArrSet h_p (transReductionArrs.filter (· ∉ [.flags])) vs_p :=
                            ArrSet.set_of_not_mem (h := h_p)
                              (as := transReductionArrs.filter (· ∉ [.flags]))
                              (vs := vs_p) (a := .flags) (by decide) pk_f
                          exact ⟨vs_f', R_p, hl_f', hw_f', hwat_f', fun hst => (hstr_0p hst).2.2,
                            hws1_f', hcx_f', by
                            dsimp only [RedMem]
                            rw [ArrSet.carve [.flags] (by decide)
                              transReductionArrs_nodup (by decide)]
                            simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                            rw [hflg_p, hrest_f']
                            dsimp only [vs_f', ArrVals.set]
                            framecalc⟩
                      · ftactic =>
                          exact ⟨vs_p, R_p, hl_p, hw_p, hwat_p, fun hst => (hstr_0p hst).2.2,
                            hws1_0p, hcx_p, hm_p_save⟩
                      · ftactic =>
                          exact ⟨vs_p, R_p, hl_p, hw_p, hwat_p, fun hst => (hstr_0p hst).2.2,
                            hws1_0p, hcx_p, hm_p_save⟩
                      · ftactic =>
                          exact ⟨vs_p, R_p, hl_p, hw_p, hwat_p, fun hst => (hstr_0p hst).2.2,
                            hws1_0p, hcx_p, hm_p_save⟩
        · ftactic =>
            have hok : ok = false := by
              cases ok; rfl; exfalso; simp_all only [Bool.true_eq_false]
            exact hBrk 20#64 ext_k h_l vs_f F_cur_l R_f m_l hm6 hrel hbase_0l hb_l hl_f hw_f
              hwat_f hstr_0l (Or.inr rfl) (fun _ => hu_l hok) hcx_f hm_f

/-! ## 4. First-Literal Reduction Step (`trRedStep1Expr`) -/

public abbrev trRedStep1Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64]) (L_cont : L [i64]) (L_clr : L [])
    (hp : V i64) (stop_early : V .bool) (ld_3 ld_4 : V i64)
    (ld : V i32) (p_17 : Tup V [i64]) : Expr V L [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_27 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_27.fst, Arg.imm 4, ()) }
    fun p_28 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p_28.fst, ()) }
    fun p_29 =>
  Expr.load i32 (Arg.var p_29.fst) fun ld_6 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_6, Arg.imm 1, ()) } fun p_30 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl
      args := (Arg.var p_30.fst, Arg.imm 0, ()) } fun p_31 =>
  Expr.jnz (Arg.var p_31.fst) (
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_32 =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm (t := i32) 1, ()) }
      fun p_33 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.shl i64
        args := (Arg.var p_32.fst, Arg.var p_33.fst, ()) } fun p_34 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_34.fst, ()) }
      fun p_35 =>
    Expr.load i8 (Arg.var p_35.fst) fun ld_7 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm (t := i32) 0, ()) }
      fun p_36 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_7, ()) } fun p_37 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_36.fst, ()) } fun p_38 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
        args := (Arg.var p_37.fst, Arg.var p_38.fst, ()) } fun p_39 =>
    Expr.jnz (Arg.var p_39.fst) (
      Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
        fun p_40 =>
      Expr.call (as := [i64, i32, .bool]) (bs := [.bool]) "kissat_transitive_reduce_literal"
        (Arg.var hp, Arg.var p_40.fst, Arg.var stop_early, ()) fun p_41 =>
      Expr.jnz (Arg.var p_41.fst) (
        Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ())
          fun p_42 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var p_42.fst, Arg.imm 1, ()) } fun p_43 =>
        Expr.jnz (Arg.var p_43.fst) (Expr.jump L_brk (Arg.imm 20, Arg.var p_17.fst, ())) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var p_42.fst, Arg.imm 2, ()) } fun p_44 =>
        Expr.jnz (Arg.var p_44.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
          fun p_45 => Expr.load i64 (Arg.var p_45.fst) fun ld_8 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var ld_8, Arg.imm 0, ()) } fun p_46 =>
        Expr.jnz (Arg.var p_46.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
          fun p_47 => Expr.load i64 (Arg.var p_47.fst) fun ld_9 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl
            args := (Arg.var ld_9, Arg.imm 0, ()) } fun p_48 =>
        Expr.jnz (Arg.var p_48.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 168, ()) }
          fun p_49 => Expr.load i64 (Arg.var p_49.fst) fun ld_10 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var ld_10, Arg.imm 0, ()) } fun p_50 =>
        Expr.jnz (Arg.var p_50.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())) (
        trRedStep2Expr V L L_brk L_cont hp stop_early ld_3 ld p_17))))))
      (Expr.jump L_brk (Arg.imm 20, Arg.var p_17.fst, ())))
    (Expr.jump L_clr ()))
  (Expr.jump L_clr ())

private theorem tr_red_step1_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    {strict useNodup : Bool}
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {stop_early : Bool} {pv : BitVec 32} {pi : BitVec 64}
    {F0 : CNF Nat} {F_cur0 F_cur : List (List Nat)}
    {h0 h_k : FullHdr} {ext0 ext_k : List (BitVec 64)} {vs0 vs_k : ArrVals} {pn : Nat}
    {L_brk : Cont [i64, i64]} {L_cont : Cont [i64]} {L_clr : Cont []}
    {R_ctx_k R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_k : Mem 64}
    (hm6 : M6Geom hp ext_k) (hrel : ExtRel ext0 ext_k)
    (hbase : TransRedLoopBase h0 h_k) (hb : DenseHdrBounds h_k) (hcap : DenseM6CapBounds h_k)
    (hl : ArrLensOk h_k transReductionArrs vs_k)
    (hw : CoreWitnessInv F0 F_cur h_k vs_k) (hwat : DenseWatchLargeOk h_k vs_k)
    (hstr : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena)
    (hnd0 : useNodup = true → strict = true ∧ ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hws1 : ∀ idx < pn, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat)
    (hpv_lt : pv.toNat < h_k.cur_vars.toNat)
    (hflg_eq : h_k.flags = h0.flags) (hval_eq : h_k.values = h0.values)
    (hcx : Ctx hp h_k vs_k R_ctx_k) (hm : RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    (hClr : L_clr () m_k)
    (hBrk : ∀ res ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi, ()) m')
    (hCont : ∀ ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (∀ idx < pn, (vs'.work_stk1[idx]?.getD 0#32).toNat < h'.cur_vars.toNat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_cont (1#64, ()) m') :
    wp Γ Q X (trRedStep1Expr Val Cont L_brk L_cont L_clr hp stop_early h0.flags h0.values pv
      (pi, ())) m_k := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hb.cur_vars_le
  have hlit_bounds := tr_bv32_shl1_lt hpv_lt (by omega)
  have hpv_flen : pv.toNat < vs_k.flags.length := by
    change pv.toNat < (vs_k.get .flags).length
    rw [hl .flags (by decide)]; simp [expectedArrLen]; omega
  have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
  have hpv_idx : (BitVec.setWidth 64 pv * 4#64).toNat / 4 = pv.toNat := by bv_omega
  have hpv_shl : (BitVec.setWidth 64 pv <<< (BitVec.signExtend 64 1#32).toNat).toNat =
      2 * pv.toNat := by
    have hs1 : (BitVec.signExtend 64 1#32).toNat = 1 := rfl
    rw [hs1, tr_bv64_shl1 (by rw [hpv_bv]; omega), hpv_bv]
  have hpv_vlen : 2 * pv.toNat < vs_k.values.length := by
    change 2 * pv.toNat < (vs_k.get .values).length
    rw [hl .values (by decide)]; simp [expectedArrLen]; omega
  have hm_split : (Eq (h_k.toBytes.At hp) ⋆ array (t := i8) h0.values vs_k.values ⋆
      array (t := i32) h0.flags vs_k.flags ⋆
      ArrSet h_k (transReductionArrs.filter (· ∉ [.values, .flags])) vs_k ⋆
      array64 (hp - 2304#64) ext_k ⋆ R_ctx_k ⋆ R) m_k := by
    dsimp only [RedMem] at hm
    rw [ArrSet.carve [.values, .flags] (by decide) transReductionArrs_nodup (by decide)] at hm
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
    rw [hflg_eq, hval_eq] at hm
    framecalc
  dsimp only [trRedStep1Expr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        have hm_lit : (Eq (h_k.At hp) ⋆ ArrSet h_k transLitArrs vs_k ⋆
            (ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k) ⋆
            (array64 (hp - 2304#64) ext_k ⋆ R)) m_k := by
          dsimp only [RedMem] at hm; rw [arrSet_transReduction_eq_lit_extra] at hm; framecalc
        refine hLit vs_k (hp, pv <<< (1 : Nat), stop_early, ()) m_k _ _
          ⟨h_k, F0, F_cur, vs_k, ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k,
            array64 (hp - 2304#64) ext_k ⋆ R, hb,
            fun a ha => hl a (by
              have hsub : ∀ x ∈ transLitArrs, x ∈ transReductionArrs := by decide
              exact hsub a ha),
            hw, hwat, hbase.cur_level_zero, hbase.dense_mode, hlit_bounds.2.2.1, rfl,
            ⟨vs_k, R_ctx_k, fun _ _ => rfl, fun _ h => Option.some.inj h, rfl,
              fun a ha => hl a (by
                have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
                rw [this, List.mem_append]; exact Or.inr ha), hcx, rfl⟩,
            hm_lit,
            fun ok h_l vs_l vs_ar_l F_cur_l R_l m_l hbase_l hl_str hb_l hl_l hw_l hwat_l hu_l
              hcx_l hm_l => ?_⟩
        rcases hcx_l with ⟨vs_f, R_f, hagr_f, har_out_l, hws1_f, hl_ex_f, hcx_f, rfl⟩
        have har_eq : vs_f.arena = vs_ar_l := har_out_l vs_ar_l rfl
        have hl_f := arrLensOk_merge_lit_extra hl_l hl_ex_f hagr_f
        have hne_lit_ar : ArrayFieldTag.arena ∉ transLitArrs := by decide
        have hw_f : CoreWitnessInv F0 F_cur_l h_l vs_f :=
          coreWitnessInv_of_lit_agree hw_l
            (fun a ha => (hagr_f a ha).trans
              (ArrVals.get_set_ne (a := .arena) (b := a) vs_l
                (fun (e : a = .arena) => hne_lit_ar (e ▸ ha)) vs_ar_l).symm) har_eq
        have hwat_f : DenseWatchLargeOk h_l vs_f :=
          Proofs.Dense.denseWatchLargeOk_congr hwat_l rfl rfl rfl rfl har_eq
            ((hagr_f .watch_vec (by decide)).trans
              (ArrVals.get_set_ne (a := .arena) (b := .watch_vec) vs_l (by decide) vs_ar_l).symm)
            ((hagr_f .watch_stk (by decide)).trans
              (ArrVals.get_set_ne (a := .arena) (b := .watch_stk) vs_l (by decide) vs_ar_l).symm)
        have hbase_0l : TransRedLoopBase h0 h_l := hbase.trans hbase_l
        have hstr_0l : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_l ∧
            ArenaPermEq h0.arena_len.toNat vs0.arena vs_f.arena := by
          intro hst
          obtain ⟨hf_k, hfr_k, hperm_k⟩ := hstr hst
          obtain ⟨htf_l, har_l, hf_l⟩ := hl_str hst
          refine ⟨hf_l.trans hf_k,
            transRedLoopFrame_trans hfr_k (transRedLoopFrame_of_transLitFrame htf_l), ?_⟩
          rw [har_eq, har_l]; exact hperm_k
        have hcap_l := denseM6CapBounds_of_cfgEq hcap hbase_l.cfg
        have hws1_l : ∀ idx < pn, (vs_f.work_stk1[idx]?.getD 0#32).toNat < h_l.cur_vars.toNat := by
          rw [hws1_f, hbase_l.cur_vars]; exact hws1
        have hm_f : RedMem hp h_l ext_k vs_f R_f R m_l := by
          dsimp only [RedMem]
          rw [arrSet_transReduction_eq_lit_extra, ArrSet.congr_vals hagr_f]
          have heq_m :
              (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_k ⋆
                (ArrSet h_l transLitArrs vs_l ⋆ ArrSet h_l transRedExtraArrs vs_f) ⋆ R_f ⋆ R) =
              (Eq (h_l.At hp) ⋆ ArrSet h_l transLitArrs vs_l ⋆
                (ArrSet h_l transRedExtraArrs vs_f ⋆ R_f) ⋆
                  (array64 (hp - 2304#64) ext_k ⋆ R)) := by
            ac_rfl
          rw [heq_m]
          exact hm_l
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine tr_call_prop_wp hProp hm6 hb_l hcap_l hl_f hw_f hwat_f
                (tr_nodup_of_str hnd0 hstr_0l) hbase_0l.cur_level_zero hbase_0l.dense_mode
                hcx_f hm_f _ fun r1 h_p ext1 vs_p R_p m_p hm6_p hrel_p htf_p hb_p hl_p hw_p
                  hwat_p hperm_p hws1_p hr_p hu_p hcx_p hm_p => ?_
              have hbase_0p : TransRedLoopBase h0 h_p :=
                hbase_0l.trans (TransRedLoopBase.of_transReductionFrame htf_p)
              have hstr_0p : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_p ∧
                  ArenaPermEq h0.arena_len.toNat vs0.arena vs_p.arena := by
                intro hst
                obtain ⟨hf_l, hfr_l, hperm_l⟩ := hstr_0l hst
                refine ⟨hf_l,
                  transRedLoopFrame_trans hfr_l (transRedLoopFrame_of_transReductionFrame htf_p),
                  ?_⟩
                have haleq : h0.arena_len.toNat = h_l.arena_len.toNat := by rw [hfr_l.arena_len]
                rw [haleq] at hperm_l ⊢
                exact arenaPermEq_trans hperm_l hperm_p
              have hcap_p := denseM6CapBounds_of_cfgEq hcap_l htf_p.hdr.cfg
              have hrel_0p := hExtTrans hrel hrel_p
              have hws1_0p : ∀ idx < pn,
                  (vs_p.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat := by
                rw [hws1_p, htf_p.hdr.cur_vars]; exact hws1_l
              have hpv_p : pv.toNat < h_p.cur_vars.toNat := by
                rw [hbase_0p.cur_vars, ← hbase.cur_vars]; exact hpv_lt
              have hflg_p : h_p.flags = h0.flags := congrArg FullHdrCfg.flags hbase_0p.cfg
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr1 : r1 = 1#64 := by assumption
                    exact hBrk 20#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hl_p hw_p hwat_p hstr_0p (Or.inr rfl) (fun _ => hu_p hr1) hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hl_p hw_p hwat_p hstr_0p (Or.inl rfl) (fun h => by cases h) hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hl_p hw_p hwat_p hstr_0p (Or.inl rfl) (fun h => by cases h) hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hl_p hw_p hwat_p hstr_0p (Or.inl rfl) (fun h => by cases h) hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hl_p hw_p hwat_p hstr_0p (Or.inl rfl) (fun h => by cases h) hcx_p hm_p
                · ftactic =>
                    exact tr_red_step2_wp (ExtRel := ExtRel) hExtTrans hCtx hLit hProp hm6_p
                      hrel_0p hbase_0p hb_p hcap_p hl_p hw_p hwat_p hstr_0p hnd0 hws1_0p hpv_p
                      hflg_p
                      hcx_p hm_p hBrk hCont
          · ftactic =>
              have hok : ok = false := by
                cases ok; rfl; exfalso; simp_all only [Bool.true_eq_false]
              exact hBrk 20#64 ext_k h_l vs_f F_cur_l R_f m_l hm6 hrel hbase_0l hb_l hl_f hw_f
                hwat_f hstr_0l (Or.inr rfl) (fun _ => hu_l hok) hcx_f hm_f

/-! ## 5. Main Reduction Loop (`trRedLoop2Expr`) -/

public abbrev trRedLoop2Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64])
    (hp : V i64) (stop_early : V .bool) (ld_3 ld_4 ld_5 : V i64) (p_13 : Tup V [i64, i64]) :
    Expr V L [i64] :=
  Expr.group (fun (Js_1 : Tup L [[i64]]) => Blocks.cons (fun (p_17 : Tup V [i64]) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl
        args := (Arg.var p_17.fst, Arg.var p_13.fst, ()) } fun p_18 =>
    Expr.jnz (Arg.var p_18.fst) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
        fun p_19 => Expr.load i64 (Arg.var p_19.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p_20 =>
      Expr.jnz (Arg.var p_20.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
          fun p_21 => Expr.load i64 (Arg.var p_21.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var ld, Arg.imm 0, ()) } fun p_22 =>
        Expr.jnz (Arg.var p_22.fst) (
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 168, ()) }
            fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_24 =>
          Expr.jnz (Arg.var p_24.fst) (
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64
                args := (Arg.var p_17.fst, Arg.imm 4, ()) }
              fun p_25 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var ld_5, Arg.var p_25.fst, ()) } fun p_26 =>
            Expr.load i32 (Arg.var p_26.fst) fun ld =>
            Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (_p : Tup V [i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64
                  args := (Arg.var p_17.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js_1.fst (Arg.var p.fst, ())) Blocks.nil)
            fun Js_2 =>
            Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p : Tup V []) =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64
                  args := (Arg.var p.fst, Arg.imm 4, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64
                  args := (Arg.var ld_3, Arg.var p.fst, ()) } fun p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p_27 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64
                  args := (Arg.var p_27.fst, Arg.imm 4, ()) } fun p_28 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64
                  args := (Arg.var ld_3, Arg.var p_28.fst, ()) } fun p_29 =>
              Expr.load i32 (Arg.var p_29.fst) fun ld =>
              Expr.let_
                { sig := [i32], code := OpCode.not i32, args := (Arg.imm (t := i32) 512, ()) }
                fun p_30 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32
                  args := (Arg.var ld, Arg.var p_30.fst, ()) } fun p_31 =>
              Expr.store (Arg.var p_31.fst) (Arg.var p.fst) (Expr.jump Js_2.fst (Arg.imm 1, ())))
              Blocks.nil)
            fun Js_3 => trRedStep1Expr V L L_brk Js_2.fst Js_3.fst hp stop_early ld_3 ld_4 ld p_17)
            (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())))
          (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())))
        (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ())))
      (Expr.jump L_brk (Arg.imm 1, Arg.var p_17.fst, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem tr_red_loop2_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    {strict useNodup : Bool}
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {stop_early : Bool} {pn_bv : BitVec 64}
    {F0 : CNF Nat} {F_cur0 F_cur : List (List Nat)}
    {h0 h_s : FullHdr} {ext0 : List (BitVec 64)} {vs0 vs_s : ArrVals} {pn_v : Nat}
    {L_brk : Cont [i64, i64]}
    {R_ctx_s R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_s : Mem 64}
    (hpn_eq : pn_bv.toNat = pn_v) (hpn_le : pn_v ≤ h0.cur_vars.toNat)
    (hm6 : M6Geom hp ext0)
    (hbase_s : TransRedLoopBase h0 h_s) (hb_s : DenseHdrBounds h_s)
    (hcap_s : DenseM6CapBounds h_s)
    (hl_s : ArrLensOk h_s transReductionArrs vs_s)
    (hw_s : CoreWitnessInv F0 F_cur h_s vs_s) (hwat_s : DenseWatchLargeOk h_s vs_s)
    (hstr_s : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_s ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_s.arena)
    (hnd0 : useNodup = true → strict = true ∧ ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hws1_s : ∀ idx < pn_v, (vs_s.work_stk1[idx]?.getD 0#32).toNat < h_s.cur_vars.toNat)
    (hcx_s : Ctx hp h_s vs_s R_ctx_s) (hm_s : RedMem hp h_s ext0 vs_s R_ctx_s R m_s)
    (hBrk : ∀ res pi_b ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi_b, ()) m') :
    wp Γ Q X (trRedLoop2Expr Val Cont L_brk hp stop_early h0.flags h0.values h0.work_stk1
      (pn_bv, 0#64, ())) m_s := by
  dsimp only [trRedLoop2Expr]
  refine wp_while_state
    (α := BitVec 64 × FullHdr × List (BitVec 64) × ArrVals × List (List Nat) ×
      (Mem 64 → Prop))
    (fun (pi_b, _, _, _, _, _) => (pi_b, ()))
    (fun (pi_b, _, _, _, _, _) => pn_v - pi_b.toNat)
    (fun (pi_b, h_k, ext_k, vs_k, F_cur_k, R_ctx_k) m_k =>
      pi_b.toNat ≤ pn_v ∧
      M6Geom hp ext_k ∧ ExtRel ext0 ext_k ∧
      TransRedLoopBase h0 h_k ∧ DenseHdrBounds h_k ∧ DenseM6CapBounds h_k ∧
      ArrLensOk h_k transReductionArrs vs_k ∧
      CoreWitnessInv F0 F_cur_k h_k vs_k ∧ DenseWatchLargeOk h_k vs_k ∧
      (strict = true → F_cur_k = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena) ∧
      (∀ idx < pn_v, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat) ∧
      Ctx hp h_k vs_k R_ctx_k ∧ RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    ?_ ?_
  · intro Jlp hJlp
    sym =>
      fsteps
      ftactic =>
        exact hJlp (0#64, h_s, ext0, vs_s, F_cur, R_ctx_s) m_s
          ⟨Nat.zero_le _, hm6, hExtRefl ext0, hbase_s, hb_s, hcap_s, hl_s, hw_s, hwat_s,
            hstr_s, hws1_s, hcx_s, hm_s⟩
  · rintro Jlp ⟨pi_b, h_k, ext_k, vs_k, F_cur_k, R_ctx_k⟩ m_k
      ⟨hpi_le, hm6_k, hrel_k, hbase_k, hb_k, hcap_k, hl_k, hw_k, hwat_k, hstr_k, hws1_k, hcx_k,
        hm_k⟩
      ih
    rw [Blocks.get_here]
    have hmv := hb_k.max_vars_lt; unfold dimacsBound at hmv
    have hcv := hb_k.cur_vars_le
    have hflg_k : h_k.flags = h0.flags := congrArg FullHdrCfg.flags hbase_k.cfg
    have hval_k : h_k.values = h0.values := congrArg FullHdrCfg.values hbase_k.cfg
    have hws1_hdr : h_k.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hbase_k.cfg
    have hm_read : RedMem hp h_k ext_k vs_k R_ctx_k R m_k := hm_k
    dsimp only [RedMem] at hm_k
    rw [ArrSet.carve [.work_stk1] (by decide) transReductionArrs_nodup (by decide)] at hm_k
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm_k
    rw [hws1_hdr] at hm_k
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpi_lt : pi_b.toNat < pn_v := by
            have h1 : pi_b.toNat < pn_bv.toNat := by assumption
            omega
          have hpi_wlen : pi_b.toNat < vs_k.work_stk1.length := by
            change pi_b.toNat < (vs_k.get .work_stk1).length
            rw [hl_k .work_stk1 (by decide)]; simp [expectedArrLen]
            have : h_k.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat hbase_k.cur_vars
            omega
          have hpi_idx : (pi_b * 4#64).toNat / 4 = pi_b.toNat := by
            have : h_k.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat hbase_k.cur_vars
            bv_omega
          have hpi1_bv : (pi_b + 1#64).toNat = pi_b.toNat + 1 := by
            have : h_k.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat hbase_k.cur_vars
            bv_omega
          let pv := vs_k.work_stk1[pi_b.toNat]'hpi_wlen
          have hpv_lt : pv.toNat < h_k.cur_vars.toNat := by
            have := hws1_k pi_b.toNat hpi_lt
            simpa only [List.getElem?_eq_getElem hpi_wlen, Option.getD_some] using this
          dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (t := i64)
                (α := List (BitVec 64) × FullHdr × ArrVals × List (List Nat) × (Mem 64 → Prop))
                (fun _ => 1#64)
                (fun (ext', h', vs', F_cur', R_ctx') m' =>
                  M6Geom hp ext' ∧ ExtRel ext0 ext' ∧
                  TransRedLoopBase h0 h' ∧ DenseHdrBounds h' ∧ DenseM6CapBounds h' ∧
                  ArrLensOk h' transReductionArrs vs' ∧
                  CoreWitnessInv F0 F_cur' h' vs' ∧ DenseWatchLargeOk h' vs' ∧
                  (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
                    ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) ∧
                  (∀ idx < pn_v, (vs'.work_stk1[idx]?.getD 0#32).toNat < h'.cur_vars.toNat) ∧
                  Ctx hp h' vs' R_ctx' ∧ RedMem hp h' ext' vs' R_ctx' R m') ?_ ?_
              · rintro _ ⟨ext', h', vs', F_cur', R_ctx'⟩ m'
                  ⟨hm6', hrel', hbase', hb', hcap', hl', hw', hwat', hstr', hws1', hcx', hm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps
                  ftactic =>
                    exact ih (pi_b + 1#64, h', ext', vs', F_cur', R_ctx') m'
                      (by dsimp only; rw [hpi1_bv]; omega)
                      ⟨by rw [hpi1_bv]; exact hpi_lt, hm6', hrel', hbase', hb',
                        hcap', hl', hw', hwat', hstr', hws1', hcx', hm'⟩
              · intro Jcont hJcont
                refine wp_join0 (fun m_c => ∃ vs_c R_ctx_c,
                  ArrLensOk h_k transReductionArrs vs_c ∧
                  CoreWitnessInv F0 F_cur_k h_k vs_c ∧ DenseWatchLargeOk h_k vs_c ∧
                  (strict = true → ArenaPermEq h0.arena_len.toNat vs0.arena vs_c.arena) ∧
                  (∀ idx < pn_v, (vs_c.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat) ∧
                  Ctx hp h_k vs_c R_ctx_c ∧ RedMem hp h_k ext_k vs_c R_ctx_c R m_c) ?_ ?_
                · rintro _ m_c ⟨vs_c, R_ctx_c, hl_c, hw_c, hwat_c, hperm_c, hws1_c, hcx_c, hm_c⟩
                  rw [Blocks.get_here]
                  have hpv_flen : pv.toNat < vs_c.flags.length := by
                    change pv.toNat < (vs_c.get .flags).length
                    rw [hl_c .flags (by decide)]; simp [expectedArrLen]; omega
                  have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
                  have hpv_idx : (BitVec.setWidth 64 pv * 4#64).toNat / 4 = pv.toNat := by bv_omega
                  dsimp only [RedMem] at hm_c
                  rw [ArrSet.carve [.flags] (by decide) transReductionArrs_nodup
                    (by decide)] at hm_c
                  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm_c
                  rw [hflg_k] at hm_c
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i m_f pk_f hpk_f _ hm_f'
                      let vs_f' := vs_c.set .flags pk_f
                      have hpk_len : pk_f.length = vs_c.flags.length := by
                        rw [hpk_f, List.length_set]
                      have hl_f' : ArrLensOk h_k transReductionArrs vs_f' :=
                        arrLensOk_set hl_c hpk_len
                      have hw_f' : CoreWitnessInv F0 F_cur_k h_k vs_f' :=
                        coreWitnessInv_congr_arrs hw_c rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      have hwat_f' : DenseWatchLargeOk h_k vs_f' :=
                        Proofs.Dense.denseWatchLargeOk_congr hwat_c rfl rfl rfl rfl rfl rfl rfl
                      have hcx_f' : Ctx hp h_k vs_f' R_ctx_c := hCtx.set_flags hpk_len hcx_c
                      have hws1_f' : ∀ idx < pn_v,
                          (vs_f'.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat := hws1_c
                      have hrest_f' :
                          ArrSet h_k (transReductionArrs.filter (· ∉ [.flags])) vs_f' =
                          ArrSet h_k (transReductionArrs.filter (· ∉ [.flags])) vs_c :=
                        ArrSet.set_of_not_mem (h := h_k)
                          (as := transReductionArrs.filter (· ∉ [.flags]))
                          (vs := vs_c) (a := .flags) (by decide) pk_f
                      refine hJcont (ext_k, h_k, vs_f', F_cur_k, R_ctx_c) m_f
                        ⟨hm6_k, hrel_k, hbase_k, hb_k, hcap_k, hl_f', hw_f', hwat_f', ?_, hws1_f',
                          hcx_f', by
                          dsimp only [RedMem]
                          rw [ArrSet.carve [.flags] (by decide) transReductionArrs_nodup
                            (by decide)]
                          simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                          rw [hflg_k, hrest_f']
                          dsimp only [vs_f', ArrVals.set]
                          framecalc⟩
                      intro hst
                      obtain ⟨hf_k, hfr_k, _⟩ := hstr_k hst
                      exact ⟨hf_k, hfr_k, hperm_c hst⟩
                · intro Jclr hJclr
                  simp only [hpi_idx]
                  exact tr_red_step1_wp (ExtRel := ExtRel) hExtTrans hCtx hLit hProp hm6_k hrel_k
                    hbase_k hb_k hcap_k hl_k hw_k hwat_k hstr_k hnd0 hws1_k hpv_lt hflg_k hval_k
                    hcx_k hm_read
                    (hJclr m_k ⟨vs_k, R_ctx_k, hl_k, hw_k, hwat_k, fun hst => (hstr_k hst).2.2,
                      hws1_k, hcx_k, hm_read⟩)
                    (fun res ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' hl' hw' hwat'
                      hstr' hr' hu' hcx' hm' =>
                      hBrk res pi_b ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' hl' hw'
                        hwat' hstr' hr' hu' hcx' hm')
                    (fun ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' hcap' hl' hw' hwat'
                      hstr' hws1' hcx' hm' =>
                      hJcont (ext', h', vs', F_cur', R_ctx') m'
                        ⟨hm6', hrel', hbase', hb', hcap', hl', hw', hwat', hstr', hws1', hcx',
                          hm'⟩)
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hstr_k (Or.inl rfl) (fun h => by cases h) hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hstr_k (Or.inl rfl) (fun h => by cases h) hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hstr_k (Or.inl rfl) (fun h => by cases h) hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hstr_k (Or.inl rfl) (fun h => by cases h) hcx_k hm_read

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
