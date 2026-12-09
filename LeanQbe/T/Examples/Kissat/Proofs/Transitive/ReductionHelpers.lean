/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduce_literal
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduction
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.flags vs.flags ⋆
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
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.flags vs.flags ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        (ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs ⋆
          array64 (hp - 2304#64) ext ⋆ R_ctx ⋆ R)) := by
  rw [redMem_eq_sort]
  have h1 : (vs.set .work_stk1 ws1').work_stk1 = ws1' := rfl
  have h2 : (vs.set .work_stk1 ws1').work_stk2 = vs.work_stk2 := rfl
  have h3 : (vs.set .work_stk1 ws1').flags = vs.flags := rfl
  have h4 : (vs.set .work_stk1 ws1').score = vs.score := rfl
  have h5 : (vs.set .work_stk1 ws1').q_stamp = vs.q_stamp := rfl
  have h6 : ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) (vs.set .work_stk1 ws1') =
      ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs :=
    ArrSet.set_of_not_mem (h := h) (as := transReductionArrs.filter (· ∉ transSortArrs))
      (vs := vs) (a := .work_stk1) (by decide) ws1'
  rw [h1, h2, h3, h4, h5, h6]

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
      vs_full.glue_used[23]? = vs_ref.glue_used[23]? ∧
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
  rintro hp h vs xs R_lit hxs ⟨vs_f, R_r, hagr, har, hws1, hgu, hlens, hcx, rfl⟩
  have hxs_f : xs.length = (vs_f a).length := by
    change xs.length = (vs_f.get a).length
    change xs.length = (vs.get a).length at hxs
    rw [hxs, hagr a ha_in]
  have hne_ar : ArrayFieldTag.arena ≠ a := fun e => ha_not (e ▸ by decide)
  have hne_ws : ArrayFieldTag.work_stk1 ≠ a := fun e => ha_not (e ▸ by decide)
  have hne_gu : ArrayFieldTag.glue_used ≠ a := fun e => ha_not (e ▸ by decide)
  refine ⟨vs_f.set a xs, R_r, fun b hb => ?_, ?_, ?_, ?_, ?_, hset hxs_f hcx, ?_⟩
  · by_cases hba : b = a
    · subst hba; rw [ArrVals.get_set_self, ArrVals.get_set_self]
    · rw [ArrVals.get_set_ne vs_f hba, ArrVals.get_set_ne vs hba]
      exact hagr b hb
  · change (vs_f.set a xs).get .arena = vs_ref.arena
    rw [ArrVals.get_set_ne vs_f hne_ar xs]; exact har
  · change (vs_f.set a xs).get .work_stk1 = vs_ref.work_stk1
    rw [ArrVals.get_set_ne vs_f hne_ws xs]; exact hws1
  · have hgu_eq : (vs_f.set a xs).glue_used = vs_f.glue_used :=
      ArrVals.get_set_ne vs_f hne_gu xs
    rw [hgu_eq]; exact hgu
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
  rintro hp h h' vs R_lit hstep ⟨vs_f, R_r, hagr, har, hws1, hgu, hlens, hcx, rfl⟩
  have hc : h.CfgEq h' := transLitHdrStep_cfgEq hstep
  refine ⟨vs_f, R_r, hagr, har, hws1, hgu, arrLensOk_congr_hdr hc hlens,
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

/-! ## 2. Post-Loop Defrag, Trail Flush & Probing Restore (`trRedPostExpr`) -/

public abbrev trRedPostExpr (V : Ty → Type) (L : List Ty → Type)
    (hp ld_1 : V i64) (p_18 : Tup V [i64, i64]) : Expr V L [i64] :=
  Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p_19 : Tup V []) =>
    Expr.group (fun (_Js1 : Tup L [[i64]]) => Blocks.cons (fun (p_20 : Tup V [i64]) =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 520, ()) }
        fun p =>
      Expr.store (Arg.var ld_1) (Arg.var p.fst) (Expr.ret (Arg.var p_20.fst, ()))) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
        args := (Arg.var p_18.fst, Arg.imm 1, ()) } fun p_20 =>
    Expr.jnz (Arg.var p_20.fst) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1024, ()) }
        fun p_21 => Expr.load i64 (Arg.var p_21.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p_22 =>
      Expr.jnz (Arg.var p_22.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
          fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var ld, Arg.imm 0, ()) } fun p_24 =>
        Expr.jnz (Arg.var p_24.fst) (
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 160, ()) }
            fun p_25 => Expr.load i64 (Arg.var p_25.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_26 =>
          Expr.jnz (Arg.var p_26.fst) (
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var hp, Arg.imm 512, ()) }
              fun p_27 => Expr.load i64 (Arg.var p_27.fst) fun ld =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
                args := (Arg.var ld, Arg.imm 0, ()) } fun p_28 =>
            Expr.jnz (Arg.var p_28.fst) (
              Expr.group (fun (_Js_1 : Tup L [[i64]]) => Blocks.cons (fun (p : Tup V [i64]) =>
                Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
              Expr.call (as := [i64]) (bs := [i64]) "kissat_flush_trail" (Arg.var hp, ())
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
                  args := (Arg.var p.fst, Arg.imm 20, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.jump Js.fst (Arg.imm 20, ()))
                (Expr.jump Js.fst (Arg.var p_18.fst, ())))
              (Expr.jump Js.fst (Arg.var p_18.fst, ())))
            (Expr.jump Js.fst (Arg.var p_18.fst, ())))
          (Expr.jump Js.fst (Arg.var p_18.fst, ())))
        (Expr.jump Js.fst (Arg.var p_18.fst, ())))
      (Expr.jump Js.fst (Arg.var p_18.fst, ()))) Blocks.nil)
  fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 464, ()) }
    fun p_19 => Expr.load i64 (Arg.var p_19.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 2, ()) }
    fun p_20 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 40, ()) }
    fun p_21 => Expr.load i64 (Arg.var p_21.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
      args := (Arg.var p_20.fst, Arg.var ld, ()) } fun p_22 =>
  Expr.jnz (Arg.var p_22.fst)
    (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ()) fun _p =>
      Expr.jump Js.fst ())
    (Expr.jump Js.fst ())

public theorem tr_red_post_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    {strict : Bool} {hp saved_prob res : BitVec 64} {F0 : CNF Nat}
    {F_cur0 F_cur : List (List Nat)}
    {h0 h_ex : FullHdr} {ext0 ext_ex : List (BitVec 64)} {vs0 vs_ex : ArrVals}
    {pi : BitVec 64} {R_ctx_ex R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_ex : Mem 64}
    (hsaved : saved_prob = h0.probing)
    (hm6 : M6Geom hp ext_ex) (hrel : ExtRel ext0 ext_ex)
    (hbase : TransRedLoopBase h0 h_ex) (hb : DenseHdrBounds h_ex) (hcap : DenseM6CapBounds h_ex)
    (hl : ArrLensOk h_ex transReductionArrs vs_ex)
    (hw : CoreWitnessInv F0 F_cur h_ex vs_ex)
      (hwat : h_ex.oom = 0#64 → DenseWatchLargeOk h_ex vs_ex)
    (hnd_ex : ArenaVarsNodup h_ex.arena_len.toNat vs_ex.arena)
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
      CoreWitnessInv F0 F_cur' h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs_ex.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → Q (r, ()) m') :
    wp Γ Q X (trRedPostExpr Val Cont hp saved_prob (res, pi, ())) m_ex := by
  dsimp only [trRedPostExpr]
  refine wp_join0 (fun m_df => ∃ h_df vs_df F_cur_df R_ctx_df,
    TransRedLoopBase h0 h_df ∧ DenseHdrBounds h_df ∧ DenseM6CapBounds h_df ∧
    ArrLensOk h_df transReductionArrs vs_df ∧ CoreWitnessInv F0 F_cur_df h_df vs_df ∧
    (h_df.oom = 0#64 → DenseWatchLargeOk h_df vs_df) ∧
      ArenaVarsNodup h_df.arena_len.toNat vs_df.arena ∧
    (strict = true → F_cur_df = F_cur0 ∧ TransRedLoopFrame h0 h_df ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_df.arena) ∧
    vs_df.glue_used[23]? = vs_ex.glue_used[23]? ∧
    Ctx hp h_df vs_df R_ctx_df ∧ RedMem hp h_df ext_ex vs_df R_ctx_df R m_df) ?_ ?_
  · rintro _ m_df ⟨h_df, vs_df, F_cur_df, R_ctx_df, hbase_d, hb_d, hcap_d, hl_d, hw_d, hwat_d,
      hnd_d, hstr_d, hgu_d, hcx_d, hm_d⟩
    rw [Blocks.get_here]
    refine wp_join_state1 (t := i64)
      (α := BitVec 64 × List (BitVec 64) × FullHdr × ArrVals × List (List Nat) × (Mem 64 → Prop))
      (fun (r_o, _) => r_o)
      (fun (r_o, ext_o, h_o, vs_o, F_cur_o, R_ctx_o) m_o =>
        M6Geom hp ext_o ∧ ExtRel ext0 ext_o ∧
        TransRedLoopBase h0 h_o ∧ DenseHdrBounds h_o ∧
        ArrLensOk h_o transReductionArrs vs_o ∧
        CoreWitnessInv F0 F_cur_o h_o vs_o ∧ (h_o.oom = 0#64 → DenseWatchLargeOk h_o vs_o) ∧
        ArenaVarsNodup h_o.arena_len.toNat vs_o.arena ∧
        (strict = true → F_cur_o = F_cur0 ∧ TransRedLoopFrame h0 h_o ∧
          ArenaPermEq h0.arena_len.toNat vs0.arena vs_o.arena) ∧
        (r_o = 1#64 ∨ r_o = 20#64) ∧ (r_o = 20#64 → F0.Unsat) ∧
        vs_o.glue_used[23]? = vs_ex.glue_used[23]? ∧
        Ctx hp h_o vs_o R_ctx_o ∧ RedMem hp h_o ext_o vs_o R_ctx_o R m_o) ?_ ?_
    · rintro _ ⟨r_o, ext_o, h_o, vs_o, F_cur_o, R_ctx_o⟩ m_o
        ⟨hm6_o, hrel_o, hbase_o, hb_o, hl_o, hw_o, hwat_o, hnd_o, hstr_o, hres_o, hu_o,
          hgu_o, hcx_o, hm_o⟩
      rw [Blocks.get_here]
      dsimp only [RedMem] at hm_o
      sym =>
        fsteps
        ftactic =>
          rename_i m_out hm_out
          let h_out := h_o.set_probing saved_prob
          have hstep_o : TransRedHdrStep h_o h_out := transRedHdrStep_probing h_o saved_prob
          have hbase_out : TransRedLoopBase h0 h_out :=
            { cfg := hbase_o.cfg.trans (transRedHdrStep_cfgEq hstep_o)
              cur_vars := hbase_o.cur_vars
              dense_mode := hbase_o.dense_mode
              cur_level_zero := hbase_o.cur_level_zero
              fuel_le := hbase_o.fuel_le }
          have hpr_o : h_out.probing = h0.probing := hsaved
          have hstr_out : strict = true → TransReductionFrame h0 h_out ∧
              ArenaPermEq h0.arena_len.toNat vs0.arena vs_o.arena ∧ F_cur_o = F_cur0 := by
            intro hst
            obtain ⟨hf_o, hfr_o, hperm_o⟩ := hstr_o hst
            refine ⟨{ hdr := hfr_o.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      arena_len := hfr_o.arena_len
                      probing := hsaved
                      dense_mode := hfr_o.dense_mode
                      cur_level_zero := hfr_o.cur_level_zero
                      fuel_le := hfr_o.fuel_le }, hperm_o, hf_o⟩
          have hb_out : DenseHdrBounds h_out := denseHdrBounds_of_transRedHdrStep hstep_o hb_o
          have hl_out : ArrLensOk h_out transReductionArrs vs_o :=
            arrLensOk_congr_hdr (transRedHdrStep_cfgEq hstep_o) hl_o
          have hw_out : CoreWitnessInv F0 F_cur_o h_out vs_o :=
            coreWitnessInv_congr_hdr hw_o rfl rfl rfl rfl rfl rfl fun h => h
          have hwat_out : h_out.oom = 0#64 → DenseWatchLargeOk h_out vs_o := fun hoom' =>
            Proofs.Dense.denseWatchLargeOk_congr (hwat_o hoom') rfl rfl rfl rfl rfl rfl rfl
          have hnd_out : ArenaVarsNodup h_out.arena_len.toNat vs_o.arena := hnd_o
          have hcx_out : Ctx hp h_out vs_o R_ctx_o := hCtx.hdr_step hstep_o hcx_o
          have h_rest_o : ArrSet h_out transReductionArrs vs_o =
              ArrSet h_o transReductionArrs vs_o := ArrSet.congr_hdr (by cases h_o; rfl)
          exact hQ r_o h_out ext_o vs_o F_cur_o R_ctx_o m_out hm6_o hrel_o hbase_out hpr_o hstr_out
            hb_out hl_out hw_out hwat_out hnd_out hres_o hu_o hgu_o hcx_out (by
              dsimp only [RedMem]; rw [h_rest_o]; dsimp only [h_out]
              simp only [FullHdr.At] at hm_out ⊢
              simp only [sep_assoc] at hm_out ⊢; exact hm_out)
    · intro Js hJs
      have hm_d_save : RedMem hp h_df ext_ex vs_df R_ctx_df R m_df := hm_d
      have h_df_inv : M6Geom hp ext_ex ∧ ExtRel ext0 ext_ex ∧
          TransRedLoopBase h0 h_df ∧ DenseHdrBounds h_df ∧
          ArrLensOk h_df transReductionArrs vs_df ∧
          CoreWitnessInv F0 F_cur_df h_df vs_df ∧ (h_df.oom = 0#64 → DenseWatchLargeOk h_df vs_df) ∧
          ArenaVarsNodup h_df.arena_len.toNat vs_df.arena ∧
          (strict = true → F_cur_df = F_cur0 ∧ TransRedLoopFrame h0 h_df ∧
            ArenaPermEq h0.arena_len.toNat vs0.arena vs_df.arena) ∧
          (res = 1#64 ∨ res = 20#64) ∧ (res = 20#64 → F0.Unsat) ∧
          vs_df.glue_used[23]? = vs_ex.glue_used[23]? ∧
          Ctx hp h_df vs_df R_ctx_df ∧ RedMem hp h_df ext_ex vs_df R_ctx_df R m_df :=
        ⟨hm6, hrel, hbase_d, hb_d, hl_d, hw_d, hwat_d, hnd_d, hstr_d, hres, hu, hgu_d, hcx_d,
          hm_d_save⟩
      dsimp only [RedMem] at hm_d
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_state1 (t := i64)
              (α := BitVec 64 × List (BitVec 64) × FullHdr × ArrVals × (Mem 64 → Prop))
              (fun (r_o, _) => r_o)
              (fun (r_o, ext_ft, h_ft, vs_ft, R_ctx_ft) m_ft =>
                M6Geom hp ext_ft ∧ ExtRel ext0 ext_ft ∧
                TransRedLoopBase h0 h_ft ∧ DenseHdrBounds h_ft ∧
                ArrLensOk h_ft transReductionArrs vs_ft ∧
                CoreWitnessInv F0 F_cur_df h_ft vs_ft ∧
                (h_ft.oom = 0#64 → DenseWatchLargeOk h_ft vs_ft) ∧
                ArenaVarsNodup h_ft.arena_len.toNat vs_ft.arena ∧
                (strict = true → F_cur_df = F_cur0 ∧ TransRedLoopFrame h0 h_ft ∧
                  ArenaPermEq h0.arena_len.toNat vs0.arena vs_ft.arena) ∧
                (r_o = 1#64 ∨ r_o = 20#64) ∧ (r_o = 20#64 → F0.Unsat) ∧
                vs_ft.glue_used[23]? = vs_ex.glue_used[23]? ∧
                Ctx hp h_ft vs_ft R_ctx_ft ∧ RedMem hp h_ft ext_ft vs_ft R_ctx_ft R m_ft) ?_ ?_
            · rintro _ ⟨r_o, ext_ft, h_ft, vs_ft, R_ctx_ft⟩ m_ft hinv_ft
              rw [Blocks.get_here]
              sym =>
                fsteps
                ftactic => exact hJs (r_o, ext_ft, h_ft, vs_ft, F_cur_df, R_ctx_ft) m_ft hinv_ft
            · intro Js_fl hJs_fl
              have hm_fl : (Spec.PropSearch.FlushTrailM6Mem hp h_df ext_ex vs_df ⋆
                  (ArrSet h_df (transReductionArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs))
                    vs_df ⋆ R_ctx_df ⋆ R)) m_df := by
                dsimp only [Spec.PropSearch.FlushTrailM6Mem]
                rw [ArrSet.carve Spec.PropSearch.flushTrailArrs
                  flushTrailArrs_subset_transReductionArrs transReductionArrs_nodup
                  Spec.PropSearch.flushTrailArrs_nodup] at hm_d
                framecalc
              apply wp_call_of_spec
              refine hFlush (hp, ()) m_df _ _ ⟨F0, F_cur_df, h_df, ext_ex, vs_df,
                ArrSet h_df (transReductionArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs)) vs_df ⋆
                  R_ctx_df ⋆ R,
                hm6, Spec.PropSearch.PropSearchHdrBounds.ofDenseCaps hb_d hcap_d,
                fun a ha => hl_d a (flushTrailArrs_subset_transReductionArrs ha),
                hw_d, hwat_d, hnd_d, hbase_d.dense_mode, hm_fl,
                fun r_ft h_ft ext_ft vs_ft m_ft hm6_ft hstep_ft hfl_ft hps_ft hl_ft hft_eq hgu_ft
                  _hw_ex_ft hw_nw_ft hw_20_ft hwat_ft hnd_ft hperm_ft hr_ft hcl_le_ft hfuel_ft _ _ _
                  hfl_r20 hfl_r0 hfl_r1 hm_ft' => ?_⟩
              have hres1 : res = 1#64 := by assumption
              have hcl_ft : h_ft.cur_level = 0#64 := by
                rcases hr_ft with rfl | rfl | rfl
                · exact (hfl_r0 rfl).1
                · exact (hfl_r1 rfl).1
                · exact (hfl_r20 rfl).2.2.2 hbase_d.cur_level_zero
              have hbase_ft : TransRedLoopBase h0 h_ft :=
                { cfg := hbase_d.cfg.trans hfl_ft.cfg
                  cur_vars := hfl_ft.cur_vars.trans hbase_d.cur_vars
                  dense_mode := hfl_ft.dense_mode.trans hbase_d.dense_mode
                  cur_level_zero := hcl_ft
                  fuel_le := Nat.le_trans hfuel_ft hbase_d.fuel_le }
              have hrel_ft : ExtRel ext0 ext_ft :=
                hExtTrans hrel (hExtW2a hstep_ft.toW2aRel)
              have hl_full_ft : ArrLensOk h_ft transReductionArrs vs_ft := by
                intro a ha
                by_cases haf : a ∈ Spec.PropSearch.flushTrailArrs
                · exact hl_ft a haf
                · rw [expectedArrLen_congr_hdr hfl_ft.cfg a, hft_eq a haf]
                  exact hl_d a ha
              have hstr_ft : strict = true → F_cur_df = F_cur0 ∧ TransRedLoopFrame h0 h_ft ∧
                  ArenaPermEq h0.arena_len.toNat vs0.arena vs_ft.arena := by
                intro hst
                obtain ⟨hf_d, hfr_d, hperm_d⟩ := hstr_d hst
                refine ⟨hf_d,
                  { hdr := hfr_d.hdr.trans hfl_ft.toDenseHdrFrame
                    arena_len := hfl_ft.arena_len.trans hfr_d.arena_len
                    dense_mode := hfl_ft.dense_mode.trans hfr_d.dense_mode
                    cur_level_zero := hcl_ft
                    fuel_le := Nat.le_trans hfuel_ft hfr_d.fuel_le }, ?_⟩
                have haleq : h0.arena_len.toNat = h_df.arena_len.toNat := by rw [hfr_d.arena_len]
                rw [haleq] at hperm_d ⊢
                exact arenaPermEq_trans hperm_d hperm_ft
              have hw_ft : CoreWitnessInv F0 F_cur_df h_ft vs_ft := by
                by_cases h20 : r_ft = 20#64
                · exact hw_20_ft h20
                · exact hw_nw_ft h20
              have hgu_out : vs_ft.glue_used[23]? = vs_ex.glue_used[23]? := hgu_ft.trans hgu_d
              have hcx_ft : Ctx hp h_ft vs_ft R_ctx_df :=
                hCtx.flush_step hfl_ft hft_eq hl_ft hcx_d
              have hm_full_ft : RedMem hp h_ft ext_ft vs_ft R_ctx_df R m_ft := by
                dsimp only [RedMem]
                rw [ArrSet.carve Spec.PropSearch.flushTrailArrs
                  flushTrailArrs_subset_transReductionArrs transReductionArrs_nodup
                  Spec.PropSearch.flushTrailArrs_nodup]
                have hrem_eq :
                    ArrSet h_ft (transReductionArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs))
                      vs_ft =
                    ArrSet h_df (transReductionArrs.filter (· ∉ Spec.PropSearch.flushTrailArrs))
                      vs_df := by
                  rw [ArrSet.congr_hdr hfl_ft.cfg.symm]
                  exact ArrSet.congr_vals fun a ha =>
                    hft_eq a (of_decide_eq_true (List.mem_filter.mp ha).2)
                rw [hrem_eq]
                dsimp only [Spec.PropSearch.FlushTrailM6Mem] at hm_ft'
                framecalc
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr20 : r_ft = 20#64 := by assumption
                    exact hJs_fl (20#64, ext_ft, h_ft, vs_ft, R_ctx_df) m_ft
                      ⟨hm6_ft, hrel_ft, hbase_ft, hps_ft.dense, hl_full_ft, hw_ft,
                        hwat_ft.2, hnd_ft, hstr_ft, Or.inr rfl, fun _ => (hfl_r20 hr20).1,
                        hgu_out, hcx_ft, hm_full_ft⟩
                · ftactic =>
                    exact hJs_fl (res, ext_ft, h_ft, vs_ft, R_ctx_df) m_ft
                      ⟨hm6_ft, hrel_ft, hbase_ft, hps_ft.dense, hl_full_ft, hw_ft,
                        hwat_ft.2, hnd_ft, hstr_ft, hres, hu, hgu_out, hcx_ft,
                        hm_full_ft⟩
        · ftactic => exact hJs (res, ext_ex, h_df, vs_df, F_cur_df, R_ctx_df) m_df h_df_inv
        · ftactic => exact hJs (res, ext_ex, h_df, vs_df, F_cur_df, R_ctx_df) m_df h_df_inv
        · ftactic => exact hJs (res, ext_ex, h_df, vs_df, F_cur_df, R_ctx_df) m_df h_df_inv
        · ftactic => exact hJs (res, ext_ex, h_df, vs_df, F_cur_df, R_ctx_df) m_df h_df_inv
        · ftactic => exact hJs (res, ext_ex, h_df, vs_df, F_cur_df, R_ctx_df) m_df h_df_inv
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
            fun h_df vs_df R_ctx_df m_df htf h_ar hb_df hl_df hw_df hwat_df hgu_df hcx_df hm_df' =>
              ?_⟩
          refine hJdf m_df ⟨h_df, vs_df, F_cur, R_ctx_df,
            hbase.trans (TransRedLoopBase.of_transReductionFrame htf), hb_df,
            denseM6CapBounds_of_cfgEq hcap htf.hdr.cfg, hl_df, hw_df, hwat_df,
            h_ar ▸ htf.arena_len ▸ hnd_ex, fun hst => ?_, hgu_df, hcx_df,
            by dsimp only [RedMem]; framecalc⟩
          obtain ⟨hf_e, hfr_e, hperm_e⟩ := hstr hst
          exact ⟨hf_e, transRedLoopFrame_trans hfr_e (transRedLoopFrame_of_transReductionFrame htf),
            h_ar ▸ hperm_e⟩
      · ftactic =>
          exact ⟨h_ex, vs_ex, F_cur, R_ctx_ex, hbase, hb, hcap, hl, hw, hwat, hnd_ex, hstr, rfl,
            hcx, hm⟩

/-! ## 3. Second-Literal Reduction Step (`trRedStep2Expr`) -/

public abbrev trRedStep2Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64]) (L_cont : L [i64])
    (hp : V i64) (stop_early : V .bool) (ld_4 : V i64)
    (ld : V i32) (p_26 p_42 : Tup V [i64]) : Expr V L [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_43 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm (t := i32) 1, ()) }
    fun p_44 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var p_43.fst, Arg.var p_44.fst, ()) }
    fun p_45 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.or i64, args := (Arg.var p_45.fst, Arg.imm 1, ()) }
    fun p_46 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_46.fst, ()) }
    fun p_47 =>
  Expr.load i8 (Arg.var p_47.fst) fun ld_8 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm (t := i32) 0, ()) }
    fun p_48 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_8, ()) } fun p_49 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_48.fst, ()) } fun p_50 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
      args := (Arg.var p_49.fst, Arg.var p_50.fst, ()) } fun p_51 =>
  Expr.jnz (Arg.var p_51.fst) (
    Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
      fun p_52 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_52.fst, Arg.imm 1, ()) }
      fun p_53 =>
    Expr.call (as := [i64, i32, .bool]) (bs := [.bool]) "kissat_transitive_reduce_literal"
      (Arg.var hp, Arg.var p_53.fst, Arg.var stop_early, ()) fun p_54 =>
    Expr.jnz (Arg.var p_54.fst) (
      Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ()) fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_55 =>
      Expr.jnz (Arg.var p_55.fst) (Expr.jump L_brk (Arg.imm 20, Arg.var p_26.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var p.fst, Arg.imm 2, ()) } fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump L_brk (Arg.var p_42.fst, Arg.var p_26.fst, ()))
        (Expr.jump L_cont (Arg.var p_42.fst, ()))))
      (Expr.jump L_brk (Arg.imm 20, Arg.var p_26.fst, ())))
    (Expr.jump L_cont (Arg.var p_42.fst, ()))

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
      (r1 = 1#64 → F0.Unsat) → vs_p.glue_used[23]? = vs_f.glue_used[23]? →
      Ctx hp h_p vs_p R_p →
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
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (_hCtx : TransRedCtxOk Ctx)
    {strict useNodup : Bool}
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {stop_early : Bool} {pv : BitVec 32} {pi_new : BitVec 64}
    {F0 : CNF Nat} {F_cur0 F_cur : List (List Nat)}
    {h0 h_k : FullHdr} {ext0 ext_k : List (BitVec 64)} {vs0 vs_k : ArrVals} {pn : Nat}
    {L_brk : Cont [i64, i64]} {L_cont : Cont [i64]}
    {R_ctx_k R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_k : Mem 64}
    (hm6 : M6Geom hp ext_k) (hrel : ExtRel ext0 ext_k)
    (hbase : TransRedLoopBase h0 h_k) (hb : DenseHdrBounds h_k) (hcap : DenseM6CapBounds h_k)
    (hl : ArrLensOk h_k transReductionArrs vs_k)
    (hw : CoreWitnessInv F0 F_cur h_k vs_k) (hwat : DenseWatchLargeOk h_k vs_k)
    (hnd_k : ArenaVarsNodup h_k.arena_len.toNat vs_k.arena)
    (hstr : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena)
    (hws1 : ∀ idx < pn, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat)
    (hpv_lt : pv.toNat < h_k.cur_vars.toNat) (hval_eq : h_k.values = h0.values)
    (hcx : Ctx hp h_k vs_k R_ctx_k) (hm : RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    (hBrk : ∀ res ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs_k.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi_new, ()) m')
    (hCont : ∀ ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (∀ idx < pn, (vs'.work_stk1[idx]?.getD 0#32).toNat < h'.cur_vars.toNat) →
      vs'.glue_used[23]? = vs_k.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_cont (1#64, ()) m') :
    wp Γ Q X (trRedStep2Expr Val Cont L_brk L_cont hp stop_early h0.values pv
      (pi_new, ()) (1#64, ())) m_k := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hb.cur_vars_le
  have hlit_bounds := tr_bv32_shl1_lt hpv_lt (by omega)
  have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
  have hpv_shl_or :
      ((BitVec.setWidth 64 pv <<< (BitVec.signExtend 64 1#32).toNat) ||| 1#64).toNat =
        2 * pv.toNat + 1 := by
    have hs1 : (BitVec.signExtend 64 1#32).toNat = 1 := rfl
    rw [hs1, tr_bv64_shl1_or1_toNat (by rw [hpv_bv]; omega), hpv_bv]
  have hpv_vlen : 2 * pv.toNat + 1 < vs_k.values.length := by
    change 2 * pv.toNat + 1 < (vs_k.get .values).length
    rw [hl .values (by decide)]; simp [expectedArrLen]; omega
  have hm_split : (Eq (h_k.toBytes.At hp) ⋆ array (t := i8) h0.values vs_k.values ⋆
      ArrSet h_k (transReductionArrs.filter (· ∉ [.values])) vs_k ⋆
      array64 (hp - 2304#64) ext_k ⋆ R_ctx_k ⋆ R) m_k := by
    dsimp only [RedMem] at hm
    rw [ArrSet.carve [.values] (by decide) transReductionArrs_nodup (by decide)] at hm
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
    rw [hval_eq] at hm
    framecalc
  dsimp only [trRedStep2Expr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        have hm_lit : (Eq (h_k.At hp) ⋆ array64 (hp - 2304#64) ext_k ⋆
            ArrSet h_k transLitArrs vs_k ⋆ (ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k) ⋆ R)
          m_k := by
          dsimp only [RedMem] at hm; rw [arrSet_transReduction_eq_lit_extra] at hm; framecalc
        refine hLit vs_k (hp, (pv <<< (1 : Nat)) ||| 1#32, stop_early, ()) m_k _ _
          ⟨h_k, F0, F_cur, ext_k, vs_k, ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k, R, hm6, hb,
            fun a ha => hl a (by
              have hsub : ∀ x ∈ transLitArrs, x ∈ transReductionArrs := by decide
              exact hsub a ha),
            hw, hwat, hnd_k, hbase.cur_level_zero, hbase.dense_mode, hlit_bounds.2.2.2, rfl,
            ⟨vs_k, R_ctx_k, fun _ _ => rfl, fun _ h => Option.some.inj h, rfl, rfl,
              fun a ha => hl a (by
                have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
                rw [this, List.mem_append]; exact Or.inr ha), hcx, rfl⟩,
            hm_lit,
            fun ok h_l ext_l vs_l vs_ar_l F_cur_l R_l m_l hm6_l hrel_l hbase_l hl_str hb_l hl_l
              hw_l hwat_l hnd_l hu_l hcx_l hm_l => ?_⟩
        rcases hcx_l with ⟨vs_f, R_f, hagr_f, har_out_l, hws1_f, hgu_f, hl_ex_f, hcx_f, rfl⟩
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
        have hrel_0l : ExtRel ext0 ext_l := hExtTrans hrel (hExtW2a hrel_l)
        have hstr_0l : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_l ∧
            ArenaPermEq h0.arena_len.toNat vs0.arena vs_f.arena := by
          intro hst
          obtain ⟨hf_k, hfr_k, hperm_k⟩ := hstr hst
          obtain ⟨htf_l, har_l, hf_l⟩ := hl_str hst
          refine ⟨hf_l.trans hf_k,
            transRedLoopFrame_trans hfr_k (transRedLoopFrame_of_transLitFrame htf_l), ?_⟩
          rw [har_eq, har_l]; exact hperm_k
        have hcap_l := denseM6CapBounds_of_cfgEq hcap hbase_l.cfg
        have hnd_f : ArenaVarsNodup h_l.arena_len.toNat vs_f.arena := har_eq ▸ hnd_l
        have hws1_l : ∀ idx < pn, (vs_f.work_stk1[idx]?.getD 0#32).toNat < h_l.cur_vars.toNat := by
          rw [hws1_f, hbase_l.cur_vars]; exact hws1
        have hm_f : RedMem hp h_l ext_l vs_f R_f R m_l := by
          dsimp only [RedMem]
          rw [arrSet_transReduction_eq_lit_extra, ArrSet.congr_vals hagr_f]
          have heq_m :
              (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_l ⋆
                (ArrSet h_l transLitArrs vs_l ⋆ ArrSet h_l transRedExtraArrs vs_f) ⋆ R_f ⋆ R) =
              (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_l ⋆ ArrSet h_l transLitArrs vs_l ⋆
                (ArrSet h_l transRedExtraArrs vs_f ⋆ R_f) ⋆ R) := by
            ac_rfl
          rw [heq_m]
          exact hm_l
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine tr_call_prop_wp hProp hm6_l hb_l hcap_l hl_f hw_f hwat_f
                (fun _ => hnd_f) hbase_0l.cur_level_zero hbase_0l.dense_mode
                hcx_f hm_f _ fun r2 h_p ext2 vs_p R_p m_p hm6_p hrel_p htf_p hb_p hl_p hw_p
                  hwat_p hperm_p hws1_p hr_p hu_p hgu_p hcx_p hm_p => ?_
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
              have hnd_p : ArenaVarsNodup h_p.arena_len.toNat vs_p.arena :=
                htf_p.arena_len ▸ arenaPermEq_arenaVarsNodup hperm_p hnd_f
              have hrel_0p := hExtTrans hrel_0l hrel_p
              have hws1_0p : ∀ idx < pn,
                  (vs_p.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat := by
                rw [hws1_p, htf_p.hdr.cur_vars]; exact hws1_l
              have hgu_0p : vs_p.glue_used[23]? = vs_k.glue_used[23]? := hgu_p.trans hgu_f
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr1 : r2 = 1#64 := by assumption
                    exact hBrk 20#64 ext2 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inr rfl) (fun _ => hu_p hr1)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext2 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inl rfl) (fun h => by cases h)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hCont ext2 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p hcap_p
                      hl_p hw_p hwat_p hnd_p hstr_0p hws1_0p hgu_0p hcx_p hm_p
          · ftactic =>
              have hok : ok = false := by
                cases ok; rfl; exfalso; simp_all only [Bool.true_eq_false]
              exact hBrk 20#64 ext_l h_l vs_f F_cur_l R_f m_l hm6_l hrel_0l hbase_0l hb_l hcap_l
                hl_f
                hw_f hwat_f hnd_f hstr_0l (Or.inr rfl) (fun _ => hu_l hok) hgu_f hcx_f hm_f
    · ftactic =>
        exact hCont ext_k h_k vs_k F_cur R_ctx_k m_k hm6 hrel hbase hb hcap hl hw hwat hnd_k hstr
          hws1 rfl hcx hm

/-! ## 4. First-Literal Reduction Step (`trRedStep1Expr`) -/

public abbrev trRedStep1Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64]) (L_cont : L [i64])
    (hp : V i64) (stop_early : V .bool) (ld_4 : V i64)
    (ld : V i32) (p_26 : Tup V [i64]) : Expr V L [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_42 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm (t := i32) 1, ()) }
    fun p_43 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var p_42.fst, Arg.var p_43.fst, ()) }
    fun p_44 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_44.fst, ()) }
    fun p_45 =>
  Expr.load i8 (Arg.var p_45.fst) fun ld_8 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm (t := i32) 0, ()) }
    fun p_46 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_8, ()) } fun p_47 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_46.fst, ()) } fun p_48 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
      args := (Arg.var p_47.fst, Arg.var p_48.fst, ()) } fun p_49 =>
  Expr.jnz (Arg.var p_49.fst) (
    Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
      fun p_50 =>
    Expr.call (as := [i64, i32, .bool]) (bs := [.bool]) "kissat_transitive_reduce_literal"
      (Arg.var hp, Arg.var p_50.fst, Arg.var stop_early, ()) fun p_51 =>
    Expr.jnz (Arg.var p_51.fst) (
      Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ())
        fun p_52 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var p_52.fst, Arg.imm 1, ()) } fun p_53 =>
      Expr.jnz (Arg.var p_53.fst) (Expr.jump L_brk (Arg.imm 20, Arg.var p_26.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var p_52.fst, Arg.imm 2, ()) } fun p_54 =>
      Expr.jnz (Arg.var p_54.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_26.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
        fun p_55 => Expr.load i64 (Arg.var p_55.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p_56 =>
      Expr.jnz (Arg.var p_56.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_26.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
        fun p_57 => Expr.load i64 (Arg.var p_57.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p_58 =>
      Expr.jnz (Arg.var p_58.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_26.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 168, ()) }
        fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump L_brk (Arg.imm 1, Arg.var p_26.fst, ()))
        (Expr.jump L_cont (Arg.imm 1, ())))))))
    (Expr.jump L_brk (Arg.imm 20, Arg.var p_26.fst, ())))
  (Expr.jump L_cont (Arg.imm 1, ()))

private theorem tr_red_step1_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (_hCtx : TransRedCtxOk Ctx)
    {strict useNodup : Bool}
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    {hp : BitVec 64} {stop_early : Bool} {pv : BitVec 32} {pi_new : BitVec 64}
    {F0 : CNF Nat} {F_cur0 F_cur : List (List Nat)}
    {h0 h_k : FullHdr} {ext0 ext_k : List (BitVec 64)} {vs0 vs_k : ArrVals} {pn : Nat}
    {L_brk : Cont [i64, i64]} {L_cont : Cont [i64]}
    {R_ctx_k R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_k : Mem 64}
    (hm6 : M6Geom hp ext_k) (hrel : ExtRel ext0 ext_k)
    (hbase : TransRedLoopBase h0 h_k) (hb : DenseHdrBounds h_k) (hcap : DenseM6CapBounds h_k)
    (hl : ArrLensOk h_k transReductionArrs vs_k)
    (hw : CoreWitnessInv F0 F_cur h_k vs_k) (hwat : DenseWatchLargeOk h_k vs_k)
    (hnd_k : ArenaVarsNodup h_k.arena_len.toNat vs_k.arena)
    (hstr : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena)
    (hws1 : ∀ idx < pn, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat)
    (hpv_lt : pv.toNat < h_k.cur_vars.toNat) (hval_eq : h_k.values = h0.values)
    (hcx : Ctx hp h_k vs_k R_ctx_k) (hm : RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    (hBrk : ∀ res ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs_k.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi_new, ()) m')
    (hCont : ∀ ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' → DenseM6CapBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (∀ idx < pn, (vs'.work_stk1[idx]?.getD 0#32).toNat < h'.cur_vars.toNat) →
      vs'.glue_used[23]? = vs_k.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_cont (1#64, ()) m') :
    wp Γ Q X (trRedStep1Expr Val Cont L_brk L_cont hp stop_early h0.values pv
      (pi_new, ())) m_k := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hb.cur_vars_le
  have hlit_bounds := tr_bv32_shl1_lt hpv_lt (by omega)
  have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
  have hpv_shl : (BitVec.setWidth 64 pv <<< (BitVec.signExtend 64 1#32).toNat).toNat =
      2 * pv.toNat := by
    have hs1 : (BitVec.signExtend 64 1#32).toNat = 1 := rfl
    rw [hs1, tr_bv64_shl1 (by rw [hpv_bv]; omega), hpv_bv]
  have hpv_vlen : 2 * pv.toNat < vs_k.values.length := by
    change 2 * pv.toNat < (vs_k.get .values).length
    rw [hl .values (by decide)]; simp [expectedArrLen]; omega
  have hm_split : (Eq (h_k.toBytes.At hp) ⋆ array (t := i8) h0.values vs_k.values ⋆
      ArrSet h_k (transReductionArrs.filter (· ∉ [.values])) vs_k ⋆
      array64 (hp - 2304#64) ext_k ⋆ R_ctx_k ⋆ R) m_k := by
    dsimp only [RedMem] at hm
    rw [ArrSet.carve [.values] (by decide) transReductionArrs_nodup (by decide)] at hm
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
    rw [hval_eq] at hm
    framecalc
  dsimp only [trRedStep1Expr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_call_of_spec
        have hm_lit : (Eq (h_k.At hp) ⋆ array64 (hp - 2304#64) ext_k ⋆
            ArrSet h_k transLitArrs vs_k ⋆ (ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k) ⋆ R)
          m_k := by
          dsimp only [RedMem] at hm; rw [arrSet_transReduction_eq_lit_extra] at hm; framecalc
        refine hLit vs_k (hp, pv <<< (1 : Nat), stop_early, ()) m_k _ _
          ⟨h_k, F0, F_cur, ext_k, vs_k, ArrSet h_k transRedExtraArrs vs_k ⋆ R_ctx_k, R, hm6, hb,
            fun a ha => hl a (by
              have hsub : ∀ x ∈ transLitArrs, x ∈ transReductionArrs := by decide
              exact hsub a ha),
            hw, hwat, hnd_k, hbase.cur_level_zero, hbase.dense_mode, hlit_bounds.2.2.1, rfl,
            ⟨vs_k, R_ctx_k, fun _ _ => rfl, fun _ h => Option.some.inj h, rfl, rfl,
              fun a ha => hl a (by
                have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
                rw [this, List.mem_append]; exact Or.inr ha), hcx, rfl⟩,
            hm_lit,
            fun ok h_l ext_l vs_l vs_ar_l F_cur_l R_l m_l hm6_l hrel_l hbase_l hl_str hb_l hl_l
              hw_l hwat_l hnd_l hu_l hcx_l hm_l => ?_⟩
        rcases hcx_l with ⟨vs_f, R_f, hagr_f, har_out_l, hws1_f, hgu_f, hl_ex_f, hcx_f, rfl⟩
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
        have hrel_0l : ExtRel ext0 ext_l := hExtTrans hrel (hExtW2a hrel_l)
        have hstr_0l : strict = true → F_cur_l = F_cur0 ∧ TransRedLoopFrame h0 h_l ∧
            ArenaPermEq h0.arena_len.toNat vs0.arena vs_f.arena := by
          intro hst
          obtain ⟨hf_k, hfr_k, hperm_k⟩ := hstr hst
          obtain ⟨htf_l, har_l, hf_l⟩ := hl_str hst
          refine ⟨hf_l.trans hf_k,
            transRedLoopFrame_trans hfr_k (transRedLoopFrame_of_transLitFrame htf_l), ?_⟩
          rw [har_eq, har_l]; exact hperm_k
        have hcap_l := denseM6CapBounds_of_cfgEq hcap hbase_l.cfg
        have hnd_f : ArenaVarsNodup h_l.arena_len.toNat vs_f.arena := har_eq ▸ hnd_l
        have hws1_l : ∀ idx < pn, (vs_f.work_stk1[idx]?.getD 0#32).toNat < h_l.cur_vars.toNat := by
          rw [hws1_f, hbase_l.cur_vars]; exact hws1
        have hm_f : RedMem hp h_l ext_l vs_f R_f R m_l := by
          dsimp only [RedMem]
          rw [arrSet_transReduction_eq_lit_extra, ArrSet.congr_vals hagr_f]
          have heq_m :
              (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_l ⋆
                (ArrSet h_l transLitArrs vs_l ⋆ ArrSet h_l transRedExtraArrs vs_f) ⋆ R_f ⋆ R) =
              (Eq (h_l.At hp) ⋆ array64 (hp - 2304#64) ext_l ⋆ ArrSet h_l transLitArrs vs_l ⋆
                (ArrSet h_l transRedExtraArrs vs_f ⋆ R_f) ⋆ R) := by
            ac_rfl
          rw [heq_m]
          exact hm_l
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine tr_call_prop_wp hProp hm6_l hb_l hcap_l hl_f hw_f hwat_f
                (fun _ => hnd_f) hbase_0l.cur_level_zero hbase_0l.dense_mode
                hcx_f hm_f _ fun r1 h_p ext1 vs_p R_p m_p hm6_p hrel_p htf_p hb_p hl_p hw_p
                  hwat_p hperm_p hws1_p hr_p hu_p hgu_p hcx_p hm_p => ?_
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
              have hnd_p : ArenaVarsNodup h_p.arena_len.toNat vs_p.arena :=
                htf_p.arena_len ▸ arenaPermEq_arenaVarsNodup hperm_p hnd_f
              have hrel_0p := hExtTrans hrel_0l hrel_p
              have hws1_0p : ∀ idx < pn,
                  (vs_p.work_stk1[idx]?.getD 0#32).toNat < h_p.cur_vars.toNat := by
                rw [hws1_p, htf_p.hdr.cur_vars]; exact hws1_l
              have hgu_0p : vs_p.glue_used[23]? = vs_k.glue_used[23]? := hgu_p.trans hgu_f
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr1 : r1 = 1#64 := by assumption
                    exact hBrk 20#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inr rfl) (fun _ => hu_p hr1)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inl rfl) (fun h => by cases h)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inl rfl) (fun h => by cases h)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inl rfl) (fun h => by cases h)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hBrk 1#64 ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p
                      hcap_p hl_p hw_p hwat_p hnd_p hstr_0p (Or.inl rfl) (fun h => by cases h)
                      hgu_0p hcx_p hm_p
                · ftactic =>
                    exact hCont ext1 h_p vs_p F_cur_l R_p m_p hm6_p hrel_0p hbase_0p hb_p hcap_p
                      hl_p hw_p hwat_p hnd_p hstr_0p hws1_0p hgu_0p hcx_p hm_p
          · ftactic =>
              have hok : ok = false := by
                cases ok; rfl; exfalso; simp_all only [Bool.true_eq_false]
              exact hBrk 20#64 ext_l h_l vs_f F_cur_l R_f m_l hm6_l hrel_0l hbase_0l hb_l hcap_l
                hl_f
                hw_f hwat_f hnd_f hstr_0l (Or.inr rfl) (fun _ => hu_l hok) hgu_f hcx_f hm_f
    · ftactic =>
        exact hCont ext_k h_k vs_k F_cur R_ctx_k m_k hm6 hrel hbase hb hcap hl hw hwat hnd_k hstr
          hws1 rfl hcx hm

/-! ## 5. Main Reduction Loop (`trRedLoop2Expr`) -/

public abbrev trRedLoop2Expr (V : Ty → Type) (L : List Ty → Type)
    (L_brk : L [i64, i64])
    (hp : V i64) (stop_early : V .bool) (ld_3 ld_4 ld_5 : V i64) (p_13 : Tup V [i64, i64]) :
    Expr V L [i64] :=
  Expr.group (fun (Js_1 : Tup L [[i64]]) => Blocks.cons (fun (p_18 : Tup V [i64]) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
        args := (Arg.var p_18.fst, Arg.imm 0, ()) } fun p_19 =>
    Expr.jnz (Arg.var p_19.fst) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
        fun p_20 => Expr.load i64 (Arg.var p_20.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
          args := (Arg.var ld, Arg.imm 0, ()) } fun p_21 =>
      Expr.jnz (Arg.var p_21.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
          fun p_22 => Expr.load i64 (Arg.var p_22.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
            args := (Arg.var ld, Arg.imm 0, ()) } fun p_23 =>
        Expr.jnz (Arg.var p_23.fst) (
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 168, ()) }
            fun p_24 => Expr.load i64 (Arg.var p_24.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_25 =>
          Expr.jnz (Arg.var p_25.fst) (
            Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64
                args := (Arg.var p_18.fst, Arg.imm 1, ()) } fun p_26 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64
                args := (Arg.var p_26.fst, Arg.imm 4, ()) } fun p_27 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var ld_5, Arg.var p_27.fst, ()) } fun p_28 =>
            Expr.load i32 (Arg.var p_28.fst) fun ld =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
              fun p_29 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64
                args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var ld_3, Arg.var p_30.fst, ()) } fun p_31 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
              fun p_32 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64
                args := (Arg.var p_32.fst, Arg.imm 4, ()) } fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var ld_3, Arg.var p_33.fst, ()) } fun p_34 =>
            Expr.load i32 (Arg.var p_34.fst) fun ld_6 =>
            Expr.let_
              { sig := [i32], code := OpCode.not i32, args := (Arg.imm (t := i32) 512, ()) }
              fun p_35 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32
                args := (Arg.var ld_6, Arg.var p_35.fst, ()) } fun p_36 =>
            Expr.store (Arg.var p_36.fst) (Arg.var p_31.fst) (
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p_37 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64
                  args := (Arg.var p_37.fst, Arg.imm 4, ()) } fun p_38 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64
                  args := (Arg.var ld_3, Arg.var p_38.fst, ()) } fun p_39 =>
              Expr.load i32 (Arg.var p_39.fst) fun ld_7 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32
                  args := (Arg.var ld_7, Arg.imm 1, ()) } fun p_40 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
                  args := (Arg.var p_40.fst, Arg.imm 0, ()) } fun p_41 =>
              Expr.jnz (Arg.var p_41.fst) (Expr.jump Js_1.fst (Arg.var p_26.fst, ())) (
                Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (p_42 : Tup V [i64]) =>
                  Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (_p : Tup V [i64]) =>
                    Expr.jump Js_1.fst (Arg.var p_26.fst, ())) Blocks.nil) fun Js_3 =>
                  trRedStep2Expr V L L_brk Js_3.fst hp stop_early ld_4 ld p_26 p_42) Blocks.nil)
                fun Js_2 =>
                trRedStep1Expr V L L_brk Js_2.fst hp stop_early ld_4 ld p_26)))
            (Expr.jump L_brk (Arg.imm 1, Arg.var p_18.fst, ())))
          (Expr.jump L_brk (Arg.imm 1, Arg.var p_18.fst, ())))
        (Expr.jump L_brk (Arg.imm 1, Arg.var p_18.fst, ())))
      (Expr.jump L_brk (Arg.imm 1, Arg.var p_18.fst, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var p_13.fst, ())

public theorem tr_red_loop2_wp {Γ : Env}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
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
    (hw_s : CoreWitnessInv F0 F_cur h_s vs_s) (hwat_s : h_s.oom = 0#64 → DenseWatchLargeOk h_s vs_s)
    (hnd_s : ArenaVarsNodup h_s.arena_len.toNat vs_s.arena)
    (hstr_s : strict = true → F_cur = F_cur0 ∧ TransRedLoopFrame h0 h_s ∧
      ArenaPermEq h0.arena_len.toNat vs0.arena vs_s.arena)
    (hws1_s : ∀ idx < pn_v, (vs_s.work_stk1[idx]?.getD 0#32).toNat < h_s.cur_vars.toNat)
    (hcx_s : Ctx hp h_s vs_s R_ctx_s) (hm_s : RedMem hp h_s ext0 vs_s R_ctx_s R m_s)
    (hBrk : ∀ res pi_b ext' h' vs' F_cur' R_ctx' m',
      M6Geom hp ext' → ExtRel ext0 ext' →
      TransRedLoopBase h0 h' → DenseHdrBounds h' →
      ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) →
      (res = 1#64 ∨ res = 20#64) → (res = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs_s.glue_used[23]? →
      Ctx hp h' vs' R_ctx' → RedMem hp h' ext' vs' R_ctx' R m' → L_brk (res, pi_b, ()) m') :
    wp Γ Q X (trRedLoop2Expr Val Cont L_brk hp stop_early h0.flags h0.values h0.work_stk1
      (pn_bv, 0#64, ())) m_s := by
  dsimp only [trRedLoop2Expr]
  refine wp_while_state
    (α := BitVec 64 × FullHdr × List (BitVec 64) × ArrVals × List (List Nat) ×
      (Mem 64 → Prop))
    (fun (pi_b, _, _, _, _, _) => (pi_b, ()))
    (fun (pi_b, _, _, _, _, _) => pi_b.toNat)
    (fun (pi_b, h_k, ext_k, vs_k, F_cur_k, R_ctx_k) m_k =>
      pi_b.toNat ≤ pn_v ∧
      M6Geom hp ext_k ∧ ExtRel ext0 ext_k ∧
      TransRedLoopBase h0 h_k ∧ DenseHdrBounds h_k ∧ DenseM6CapBounds h_k ∧
      ArrLensOk h_k transReductionArrs vs_k ∧
      CoreWitnessInv F0 F_cur_k h_k vs_k ∧ (h_k.oom = 0#64 → DenseWatchLargeOk h_k vs_k) ∧
      ArenaVarsNodup h_k.arena_len.toNat vs_k.arena ∧
      (strict = true → F_cur_k = F_cur0 ∧ TransRedLoopFrame h0 h_k ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs_k.arena) ∧
      (∀ idx < pn_v, (vs_k.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat) ∧
      vs_k.glue_used[23]? = vs_s.glue_used[23]? ∧
      Ctx hp h_k vs_k R_ctx_k ∧ RedMem hp h_k ext_k vs_k R_ctx_k R m_k)
    ?_ ?_
  · intro Jlp hJlp
    sym =>
      fsteps
      ftactic =>
        exact hJlp (pn_bv, h_s, ext0, vs_s, F_cur, R_ctx_s) m_s
          ⟨Nat.le_of_eq hpn_eq, hm6, hExtRefl ext0, hbase_s, hb_s, hcap_s, hl_s, hw_s, hwat_s,
            hnd_s, hstr_s, hws1_s, rfl, hcx_s, hm_s⟩
  · rintro Jlp ⟨pi_b, h_k, ext_k, vs_k, F_cur_k, R_ctx_k⟩ m_k
      ⟨hpi_le, hm6_k, hrel_k, hbase_k, hb_k, hcap_k, hl_k, hw_k, hwat_k, hnd_k, hstr_k, hws1_k,
        hgu_k, hcx_k, hm_k⟩
      ih
    rw [Blocks.get_here]
    have hmv := hb_k.max_vars_lt; unfold dimacsBound at hmv
    have hcv := hb_k.cur_vars_le
    have hflg_k : h_k.flags = h0.flags := congrArg FullHdrCfg.flags hbase_k.cfg
    have hval_k : h_k.values = h0.values := congrArg FullHdrCfg.values hbase_k.cfg
    have hws1_hdr : h_k.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hbase_k.cfg
    have hm_read : RedMem hp h_k ext_k vs_k R_ctx_k R m_k := hm_k
    dsimp only [RedMem] at hm_k
    rw [ArrSet.carve [.work_stk1, .flags] (by decide) transReductionArrs_nodup (by decide)] at hm_k
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm_k
    rw [hws1_hdr, hflg_k] at hm_k
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hoom0_k : h_k.oom = 0#64 := by assumption
          have hpi_pos : 0 < pi_b.toNat := by
            have h1 : 0#64 < pi_b := by assumption
            bv_omega
          let p_dec := pi_b - 1#64
          have hp_dec_nat : p_dec.toNat = pi_b.toNat - 1 := by
            dsimp only [p_dec]; bv_omega
          have hpi_lt : p_dec.toNat < pn_v := by omega
          have hcv_eq : h_k.cur_vars.toNat = h0.cur_vars.toNat :=
            congrArg BitVec.toNat hbase_k.cur_vars
          have hpi_wlen : p_dec.toNat < vs_k.work_stk1.length := by
            change p_dec.toNat < (vs_k.get .work_stk1).length
            rw [hl_k .work_stk1 (by decide)]; simp [expectedArrLen]; omega
          have hpi_idx : ((pi_b - 1#64) * 4#64).toNat / 4 = (pi_b - 1#64).toNat := by bv_omega
          let pv := vs_k.work_stk1[((pi_b - 1#64) * 4#64).toNat / 4]'(by
            rw [hpi_idx]; exact hpi_wlen)
          have hpv_lt : pv.toNat < h_k.cur_vars.toNat := by
            have h1 := hws1_k p_dec.toNat hpi_lt
            have hget : vs_k.work_stk1[p_dec.toNat]? = some pv := by
              simp only [pv, hpi_idx, List.getElem?_eq_getElem hpi_wlen]; rfl
            simpa only [hget, Option.getD_some] using h1
          have hpv_flen : pv.toNat < vs_k.flags.length := by
            change pv.toNat < (vs_k.get .flags).length
            rw [hl_k .flags (by decide)]; simp [expectedArrLen]; omega
          have hpv_bv : (BitVec.setWidth 64 pv).toNat = pv.toNat := tr_bv32_setWidth64 pv
          have hpv_idx : (BitVec.setWidth 64 pv * 4#64).toNat / 4 = pv.toNat := by bv_omega
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            ftactic =>
                rename_i m_f pk_f hpk_f _ hm_f'
                let vs_f' := vs_k.set .flags pk_f
                have hpk_len : pk_f.length = vs_k.flags.length := by
                  rw [hpk_f, List.length_set]
                have hpv_flen' : pv.toNat < pk_f.length := hpk_len ▸ hpv_flen
                have hl_f' : ArrLensOk h_k transReductionArrs vs_f' :=
                  arrLensOk_set hl_k hpk_len
                have hw_f' : CoreWitnessInv F0 F_cur_k h_k vs_f' :=
                  coreWitnessInv_congr_arrs hw_k rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hwat_f' : DenseWatchLargeOk h_k vs_f' :=
                  Proofs.Dense.denseWatchLargeOk_congr (hwat_k hoom0_k) rfl rfl rfl rfl rfl rfl rfl
                have hnd_f' : ArenaVarsNodup h_k.arena_len.toNat vs_f'.arena := hnd_k
                have hcx_f' : Ctx hp h_k vs_f' R_ctx_k := hCtx.set_flags hpk_len hcx_k
                have hws1_f' : ∀ idx < pn_v,
                    (vs_f'.work_stk1[idx]?.getD 0#32).toNat < h_k.cur_vars.toNat := hws1_k
                have hgu_f' : vs_f'.glue_used[23]? = vs_s.glue_used[23]? := hgu_k
                have hrest_f' :
                    ArrSet h_k (transReductionArrs.filter (· ∉ [.work_stk1, .flags])) vs_f' =
                    ArrSet h_k (transReductionArrs.filter (· ∉ [.work_stk1, .flags])) vs_k :=
                  ArrSet.set_of_not_mem (h := h_k)
                    (as := transReductionArrs.filter (· ∉ [.work_stk1, .flags]))
                    (vs := vs_k) (a := .flags) (by decide) pk_f
                have hm_f_full : RedMem hp h_k ext_k vs_f' R_ctx_k R m_f := by
                  dsimp only [RedMem]
                  rw [ArrSet.carve [.work_stk1, .flags] (by decide) transReductionArrs_nodup
                    (by decide)]
                  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
                  rw [hws1_hdr, hflg_k, hrest_f']
                  dsimp only [vs_f', ArrVals.set]
                  framecalc
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ih (p_dec, h_k, ext_k, vs_f', F_cur_k, R_ctx_k) m_f
                        (by dsimp only; omega)
                        ⟨by omega, hm6_k, hrel_k, hbase_k, hb_k, hcap_k, hl_f', hw_f',
                          fun _ => hwat_f',
                          hnd_f', hstr_k, hws1_f', hgu_f', hcx_f', hm_f_full⟩
                  · ftactic =>
                      refine wp_join_state1 (t := i64)
                        (α := List (BitVec 64) × FullHdr × ArrVals × List (List Nat) ×
                          (Mem 64 → Prop))
                        (fun _ => 1#64)
                        (fun (ext', h', vs', F_cur', R_ctx') m' =>
                          M6Geom hp ext' ∧ ExtRel ext0 ext' ∧
                          TransRedLoopBase h0 h' ∧ DenseHdrBounds h' ∧ DenseM6CapBounds h' ∧
                          ArrLensOk h' transReductionArrs vs' ∧
                          CoreWitnessInv F0 F_cur' h' vs' ∧ DenseWatchLargeOk h' vs' ∧
                          ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
                          (strict = true → F_cur' = F_cur0 ∧ TransRedLoopFrame h0 h' ∧
                            ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena) ∧
                          (∀ idx < pn_v, (vs'.work_stk1[idx]?.getD 0#32).toNat <
                            h'.cur_vars.toNat) ∧
                          vs'.glue_used[23]? = vs_s.glue_used[23]? ∧
                          Ctx hp h' vs' R_ctx' ∧ RedMem hp h' ext' vs' R_ctx' R m') ?_ ?_
                      · rintro _ ⟨ext1, h1, vs1, F_cur1, R_ctx1⟩ m1
                          ⟨hm61, hrel1, hbase1, hb1, hcap1, hl1, hw1, hwat1, hnd1, hstr1, hws11,
                            hgu1, hcx1, hm1⟩
                        rw [Blocks.get_here]
                        refine wp_join_state1 (t := i64)
                          (α := List (BitVec 64) × FullHdr × ArrVals × List (List Nat) ×
                            (Mem 64 → Prop))
                          (fun _ => 1#64)
                          (fun (ext2, h2, vs2, F_cur2, R_ctx2) m2 =>
                            M6Geom hp ext2 ∧ ExtRel ext0 ext2 ∧
                            TransRedLoopBase h0 h2 ∧ DenseHdrBounds h2 ∧ DenseM6CapBounds h2 ∧
                            ArrLensOk h2 transReductionArrs vs2 ∧
                            CoreWitnessInv F0 F_cur2 h2 vs2 ∧ DenseWatchLargeOk h2 vs2 ∧
                            ArenaVarsNodup h2.arena_len.toNat vs2.arena ∧
                            (strict = true → F_cur2 = F_cur0 ∧ TransRedLoopFrame h0 h2 ∧
                              ArenaPermEq h0.arena_len.toNat vs0.arena vs2.arena) ∧
                            (∀ idx < pn_v, (vs2.work_stk1[idx]?.getD 0#32).toNat <
                              h2.cur_vars.toNat) ∧
                            vs2.glue_used[23]? = vs_s.glue_used[23]? ∧
                            Ctx hp h2 vs2 R_ctx2 ∧ RedMem hp h2 ext2 vs2 R_ctx2 R m2) ?_ ?_
                        · rintro _ ⟨ext2, h2, vs2, F_cur2, R_ctx2⟩ m2
                            ⟨hm62, hrel2, hbase2, hb2, hcap2, hl2, hw2, hwat2, hnd2, hstr2,
                              hws12, hgu2, hcx2, hm2⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps
                            ftactic =>
                              exact ih (p_dec, h2, ext2, vs2, F_cur2, R_ctx2) m2
                                (by dsimp only; omega)
                                ⟨by omega, hm62, hrel2, hbase2, hb2, hcap2, hl2, hw2,
                                  fun _ => hwat2, hnd2,
                                  hstr2, hws12, hgu2, hcx2, hm2⟩
                        · intro Jcont2 hJcont2
                          dsimp only
                          have hpv_lt1 : pv.toNat < h1.cur_vars.toNat := by
                            have := congrArg BitVec.toNat
                              (hbase_k.cur_vars.trans hbase1.cur_vars.symm)
                            omega
                          have hval1 : h1.values = h0.values :=
                            congrArg FullHdrCfg.values hbase1.cfg
                          exact tr_red_step2_wp (ExtRel := ExtRel) hExtTrans hExtW2a hCtx hLit hProp
                            hm61 hrel1 hbase1 hb1 hcap1 hl1 hw1 hwat1 hnd1 hstr1 hws11 hpv_lt1
                            hval1 hcx1 hm1
                            (fun res ext2 h2 vs2 F_cur2 R_ctx2 m2 hm62 hrel2 hbase2 hb2 _hcap2
                              hl2 hw2 hwat2 hnd2 hstr2 hr2 hu2 hgu2 hcx2 hm2 =>
                              hBrk res p_dec ext2 h2 vs2 F_cur2 R_ctx2 m2 hm62 hrel2 hbase2 hb2
                                hl2 hw2 (fun _ => hwat2) hnd2 hstr2 hr2 hu2 (hgu2.trans hgu1)
                                hcx2 hm2)
                            (fun ext2 h2 vs2 F_cur2 R_ctx2 m2 hm62 hrel2 hbase2 hb2 hcap2
                              hl2 hw2 hwat2 hnd2 hstr2 hws12 hgu2 hcx2 hm2 =>
                              hJcont2 (ext2, h2, vs2, F_cur2, R_ctx2) m2
                                ⟨hm62, hrel2, hbase2, hb2, hcap2, hl2, hw2, hwat2, hnd2, hstr2,
                                  hws12, hgu2.trans hgu1, hcx2, hm2⟩)
                      · intro Jstep1 hJstep1
                        dsimp only
                        exact tr_red_step1_wp (ExtRel := ExtRel) hExtTrans hExtW2a hCtx hLit hProp
                          hm6_k hrel_k hbase_k hb_k hcap_k hl_f' hw_f' hwat_f' hnd_f' hstr_k
                          hws1_f' hpv_lt hval_k hcx_f' hm_f_full
                          (fun res ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' _hcap'
                            hl' hw' hwat' hnd' hstr' hr' hu' hgu' hcx' hm' =>
                            hBrk res p_dec ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb'
                              hl' hw' (fun _ => hwat') hnd' hstr' hr' hu' (hgu'.trans hgu_f')
                              hcx' hm')
                          (fun ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' hcap'
                            hl' hw' hwat' hnd' hstr' hws1' hgu' hcx' hm' =>
                            hJstep1 (ext', h', vs', F_cur', R_ctx') m'
                              ⟨hm6', hrel', hbase', hb', hcap', hl', hw', hwat', hnd', hstr',
                                hws1', hgu'.trans hgu_f', hcx', hm'⟩)
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hnd_k hstr_k (Or.inl rfl) (fun h => by cases h) hgu_k hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hnd_k hstr_k (Or.inl rfl) (fun h => by cases h) hgu_k hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hnd_k hstr_k (Or.inl rfl) (fun h => by cases h) hgu_k hcx_k hm_read
      · ftactic =>
          exact hBrk 1#64 pi_b ext_k h_k vs_k F_cur_k R_ctx_k m_k hm6_k hrel_k hbase_k hb_k hl_k
            hw_k hwat_k hnd_k hstr_k (Or.inl rfl) (fun h => by cases h) hgu_k hcx_k hm_read

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
