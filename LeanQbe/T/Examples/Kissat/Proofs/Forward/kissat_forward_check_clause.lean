/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.CheckClauseHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_forward_check_clause`
(`Proofs.Forward.kissat_forward_check_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure & Retire-Garbage Sub-Proofs -/

private theorem set_ag_fsc_self (h : FullHdr) (ag : BitVec 64) :
    (h.set_arena_garbage ag).set_fwd_sub_cnt h.fwd_sub_cnt = h.set_arena_garbage ag := rfl

private theorem cc_set_fl_gu_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {fl' gu' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hfl : fl'.length = h.max_vars.toNat) (hgu : gu'.length = 64)
    (hgu23' : gu'[23]? = gu23) :
    CcStateOk F0 F_cur h0 refs0 gu23 h { vs with flags := fl', glue_used := gu' } := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, _⟩ := hok
  let vs' := { vs with flags := fl', glue_used := gu' }
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | flags => exact hfl
    | glue_used => exact hgu
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr, hb, hlen', hw', hlm, hnd, hrefs, hgu23'⟩

private theorem cc_filter_false_entails {F_cur : List (List Nat)}
    {cl : List Nat} {p : Nat → Bool}
    (hcl : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hfalse : ∀ l ∈ cl, p l = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.filter p)) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hcl α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_eq_true] at s1 ⊢
  obtain ⟨l, hl, hsl⟩ := s1
  by_cases hpl : p l = true
  · exact ⟨l, List.mem_filter.mpr ⟨hl, hpl⟩, hsl⟩
  · exfalso
    have hpf : p l = false := Bool.eq_false_iff.mpr hpl
    have sn := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp (hfalse l hl hpf) α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, hsl] at sn; simp at sn

private theorem cc_vals_eq0_false_sound {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} {l : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hl_lt : l < 2 * cv)
    (hne1 : vals[l]?.getD 0#8 ≠ 1#8) (hf : (vals[l]?.getD 0#8 == 0#8) = false) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  rcases hvs.domain l hl_lt with h0 | h1 | hff
  · rw [h0] at hf; simp at hf
  · exact absurd h1 hne1
  · exact hvs.false_sound l hl_lt hff

private theorem cc_unass_filter_comm {C : List Nat} {drop : Nat} {vals : List (BitVec 8)} :
    (C.filter (· != drop)).filter (fun l => vals[l]?.getD 0#8 == 0#8) =
    (C.filter (fun l => vals[l]?.getD 0#8 == 0#8)).filter (· != drop) := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : (x != drop) = true <;> by_cases h2 : (vals[x]?.getD 0#8 == 0#8) = true <;>
      simp [h1, h2, ih]

private theorem list_nodup_of_map {α β : Type _} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), ih h.2⟩

private theorem cc_xor_pair_other {a b : Nat} {d rem : BitVec 32}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hmem : d.toNat = a ∨ d.toNat = b)
    (hrem : rem = (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b) ^^^ d) :
    (d.toNat = a ∧ rem.toNat = b) ∨ (d.toNat = b ∧ rem.toNat = a) := by
  rcases hmem with ha_eq | hb_eq
  · refine Or.inl ⟨ha_eq, ?_⟩
    have hd : d = BitVec.ofNat 32 a := by rw [← ha_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hrem, hd, BitVec.xor_comm (BitVec.ofNat 32 a), BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  · refine Or.inr ⟨hb_eq, ?_⟩
    have hd : d = BitVec.ofNat 32 b := by rw [← hb_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hrem, hd, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private noncomputable def mergeDenseUnit (vs_old vs_new : ArrVals) : ArrVals :=
  { vs_old with
    values := vs_new.values, flags := vs_new.flags, level := vs_new.level,
    reason := vs_new.reason, trail := vs_new.trail, trail_pos := vs_new.trail_pos,
    watch_vec := vs_new.watch_vec, arena := vs_new.arena, watch_stk := vs_new.watch_stk,
    phases := vs_new.phases, q_prev := vs_new.q_prev, q_next := vs_new.q_next,
    frame_trail := vs_new.frame_trail, phases_target := vs_new.phases_target,
    phases_best := vs_new.phases_best, heap := vs_new.heap, pos := vs_new.pos,
    q_stamp := vs_new.q_stamp, score := vs_new.score }

private theorem cc_flush_merge_ok {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h h' : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hpfr : DenseFlushFrame h h' vs vs')
    (hb' : DenseHdrBounds h') (hlen' : ArrLensOk h' denseUnitArrs vs')
    (hw' : CoreWitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hl0' : h'.cur_level = 0#64)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R)) m') :
    CcStateOk F0 F_cur h0 refs0 gu23 h' (mergeDenseUnit vs vs') ∧
    CcMem F hp h' (mergeDenseUnit vs vs') R m' := by
  let vsm := mergeDenseUnit vs vs'
  have hout : ∀ a, a ∉ denseUnitArrs → vsm a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hin : ∀ a ∈ denseUnitArrs, vsm a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hlenm : ArrLensOk h' denseUnitArrs vsm := fun a ha => by rw [hin a ha]; exact hlen' a ha
  have hwm : CoreWitnessInv F0 F_cur h' vsm :=
    coreWitnessInv_congr (h' := h') (vs' := vsm) hw' rfl rfl rfl rfl rfl rfl
      hw'.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hpfr' : DenseFlushFrame h h' vs vsm :=
    ⟨hpfr.hdr, hpfr.arena_len, hpfr.first_reducible, hpfr.wlen, hpfr.fuel, hpfr.dense_mode,
      hpfr.arena_refs⟩
  have hokm := cc_flush_post hok hpfr' hb' hlenm hwm hnd' hl0' hout
  have hArr : ArrSet h' denseUnitArrs vsm = ArrSet h' denseUnitArrs vs' := ArrSet.congr_vals hin
  exact ⟨hokm, cc_uncarve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc
    hpfr.hdr.cfg hout (hArr ▸ hm')⟩

private noncomputable abbrev ccGarbStoreAst (hp arPtr : BitVec 64) (cref hdr sz : Val i32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  ccQZ32 (Arg.var cref) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
  ccQO32 (Arg.var hdr) (Arg.imm 524288) fun p1 =>
  Expr.store (Arg.var p1.1) (Arg.var p.1)
    (ccQA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    ccQA64 (Arg.var ld) (Arg.imm 3) fun p => ccQZ32 (Arg.var sz) fun p2 =>
    ccQA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
    ccQA64 (Arg.var hp) (Arg.imm 472) fun p3 =>
    Expr.store (Arg.var p.1) (Arg.var p3.1) cont)

private noncomputable abbrev ccRetireGarbAst (hp arPtr : BitVec 64) (cref hdr sz : Val i32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (Arg.var hp, Arg.var cref, ()) fun _ =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdr, ()) fun _ =>
  ccGarbStoreAst hp arPtr cref hdr sz cont

private noncomputable abbrev ccRetireUnitAst (hp arPtr : BitVec 64) (cref hdr sz lit : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccRetireGarbAst hp arPtr cref hdr sz
    (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var lit, ()) fun p =>
    Expr.jnz (Arg.var p.1)
      (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
        (Arg.var hp, ()) fun p => Expr.ret (Arg.var p.1, ()))
      (Expr.ret (Arg.imm false, ())))

private def CcNoLmOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (refs0 : List Nat) (gu23 : Option (BitVec 32))
    (h : FullHdr) (vs : ArrVals) : Prop :=
  ForwardDenseFrame h0 h ∧ DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
  CoreWitnessInv F0 F_cur h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  arenaClauseRefs vs.arena h.arena_len.toNat = refs0 ∧ vs.glue_used[23]? = gu23

private theorem cc_nolm_to_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs) (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark)
      :
    CcStateOk F0 F_cur h0 refs0 gu23 h vs :=
  ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hlm, hok.2.2.2.2.1, hok.2.2.2.2.2⟩

private theorem cc_mark_garb_nolm_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {cref : Nat}
    {hdr : BitVec 32} {ag' : BitVec 64}
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref) :
    let h' := h.set_arena_garbage ag'
    let vs' := { vs with arena := vs.arena.set cref (hdr ||| 0x00080000#32) }
    CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' := by
  intro h' vs'
  obtain ⟨hfr, hb, hlen, hw, hnd, hrefs, hgu23⟩ := hok
  let lm_d := List.replicate (2 * h.max_vars.toNat) 0#8
  have hlm_d_len : lm_d.length = 2 * h.max_vars.toNat := List.length_replicate
  have hlm_d : LitMarksClear h.max_vars.toNat lm_d := fun x hx => by
    simp [lm_d, show x < 2 * h.max_vars.toNat from hx]
  have hok_d : CcStateOk F0 F_cur h0 refs0 gu23 h { vs with lit_mark := lm_d } :=
    ⟨hfr, hb, fun a ha => by cases a <;> first | exact hlm_d_len | exact hlen _ ha,
     coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hlm_d, hnd, hrefs, hgu23⟩
  have hok_d' := cc_mark_garb_ok (ag' := ag') (fsc' := h.fwd_sub_cnt) hok_d href hhdr
  rw [set_ag_fsc_self] at hok_d'
  obtain ⟨hf', hb', hln', hw', _, hnd', hrfs', hgu23'⟩ := hok_d'
  refine ⟨hf', hb', fun a ha => ?_, ?_, hnd', hrfs', hgu23'⟩
  · cases a with
    | lit_mark =>
      have hmv' : h'.max_vars = h.max_vars := rfl
      change vs.lit_mark.length = expectedArrLen h' .lit_mark
      dsimp only [expectedArrLen]; rw [hmv']; exact hlen .lit_mark (by decide)
    | _ => exact hln' _ ha
  · exact coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem cc_garb_store_nolm_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {cont : Expr Val Cont [Ty.bool]}
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ h' vs' m',
      h' = h.set_arena_garbage (h.arena_garbage + 3#64 + sz.setWidth 64) →
      vs' = { vs with arena := vs.arena.set cref.toNat (hdr ||| 0x00080000#32) } →
      CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccGarbStoreAst hp h0.arena cref hdr sz cont) m := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hcfg : h0.CfgEq h := hfr.hdr.cfg
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hcr_lt : cref.toNat < vs.arena.length := by omega
  replace hm := cc_carve_body hcfg hm
  unfold ccGarbStoreAst
  sym => fsteps_nogrp; ftactic =>
    let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
    let h' := h.set_arena_garbage ag'
    let vs' := { vs with arena := vs.arena.set cref.toNat (hdr ||| 0x00080000#32) }
    have hok' := cc_mark_garb_nolm_ok (ag' := ag') hok href hhdr
    refine hK h' vs' _ rfl rfl hok' ?_
    refine cc_uncarve_body_mod (vs := vs) hcfg
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    unfold CcBodyMem
    rw [← hF hp h h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    rename_i hm_s; fold_pk at hm_s; fperm! hm_s

private theorem cc_garb_store_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {cont : Expr Val Cont [Ty.bool]}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ h' vs' m',
      h' = h.set_arena_garbage (h.arena_garbage + 3#64 + sz.setWidth 64) →
      vs' = { vs with arena := vs.arena.set cref.toNat (hdr ||| 0x00080000#32) } →
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccGarbStoreAst hp h0.arena cref hdr sz cont) m :=
  cc_garb_store_nolm_wp Γ F hF
    ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2⟩
    href hhdr hm fun h' vs' m' hh' hvs' hok' hm' =>
      hK h' vs' m' hh' hvs'
        (cc_nolm_to_ok hok' (by
          rw [hvs', show h'.max_vars = h.max_vars from by rw [hh']; rfl]; exact hok.2.2.2.2.1))
        hm'

private theorem cc_retire_garb_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {cont : Expr Val Cont [Ty.bool]}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ h' vs' m',
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccRetireGarbAst hp h0.arena cref hdr sz cont) m := by
  refine cc_call_mark_rem hMarkRem hok href hm fun fl1 m1 _ hok1 hm1 => ?_
  refine cc_call_dec_count hF hDec hok1 hm1 fun m2 hok2 hm2 => ?_
  let hd := decClauseCountHdr h hdr
  change CcStateOk F0 F_cur h0 refs0 gu23 hd { vs with flags := fl1 } at hok2
  change CcMem F hp hd { vs with flags := fl1 } R m2 at hm2
  have href2 : cref.toNat ∈ arenaClauseRefs ({ vs with flags := fl1 } : ArrVals).arena
      hd.arena_len.toNat := by
    rw [hok2.2.2.2.2.2.2.1, ← hok.2.2.2.2.2.2.1]; exact href
  exact cc_garb_store_wp Γ F hF hok2 href2 hhdr hm2 fun h3 vs3 m3 _ _ hok3 hm3 =>
    hK h3 vs3 m3 hok3 hm3

private theorem cc_retire_unit_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz lit : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : CcMem F hp h vs R m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccRetireUnitAst hp h0.arena cref hdr sz lit) m := by
  refine cc_retire_garb_wp Γ F hF hMarkRem hDec hok href hhdr hm fun h1 vs1 m1 hok1 hm1 => ?_
  have hcv1 : h1.cur_vars = h.cur_vars := hok1.1.hdr.cur_vars.trans hok.1.hdr.cur_vars.symm
  have hlit1 : lit.toNat < 2 * h1.cur_vars.toNat := by rw [hcv1]; exact hlit_lt
  refine wp_call_of_spec _ _ (hUnit _ m1 _ X ?_)
  dsimp only [assignUnitSpecWith, T.vals, Arg.val]
  refine ⟨F0, F_cur, h1, vs1, ArrSet h1 (checkClauseArrs.filter (· ∉ assignUnitArrs)) vs1 ⋆ R,
    cc_assign_unit_pre hok1, fun _ => hent,
    cc_carve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup hm1, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs2 m2 hpost hm2
  let h2 := assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hok2 := cc_assign_unit_post hok1 hpost
  replace hm2 := cc_uncarve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup
    (h := h1) (h' := h2) rfl hpost.unowned_eq hm2
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ (hFlush _ m2 _ X ?_)
        dsimp only [denseFlushUnitsSpecWithFwd, T.vals, Arg.val]
        refine ⟨h2, F0, F_cur, vs2,
          ArrSet h2 (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs2 ⋆ R,
          hok2.2.1, arrLensOk_mono denseUnitArrs_subset_checkClauseArrs hok2.2.2.1,
          hok2.2.2.2.1, hok2.2.2.2.2.2.1, hok2.1.cur_level_zero,
          by rw [hok2.1.dense_mode]; exact hdm0,
          cc_carve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc hm2, ?_⟩
        intro ok3 h3 vs3 m3 hpfr3 hb3 hlen3 hw3 hnd3 hl03 huns3 hm3
        obtain ⟨hok3, hm3'⟩ := cc_flush_merge_ok hok2 hpfr3 hb3 hlen3 hw3 hnd3 hl03 hm3
        sym => fsteps_nogrp; ftactic => exact hQ ok3 h3 _ m3 hok3 huns3 hm3'
    · ftactic =>
        exact hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_false_lt hlit1 (by assumption)).1) hm2

/-! ## 2. `nsz ≤ 2` Sub-Proof (`cc_v2_nsz2_wp`) -/

private noncomputable abbrev ccNsz2GarbAst (hp arPtr : BitVec 64) (cref hdr sz b0 b1 : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccQZ32 (Arg.var cref) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
  ccQO32 (Arg.var hdr) (Arg.imm 524288) fun p2 =>
  ccQO32 (Arg.var p2.1) (Arg.imm 16777216) fun p3 =>
  Expr.store (Arg.var p3.1) (Arg.var p.1)
    (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 3) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
    Expr.store (Arg.var b0) (Arg.var p.1)
      (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 4) fun p =>
      ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
      Expr.store (Arg.var b1) (Arg.var p.1)
        (ccQA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
        ccQA64 (Arg.var ld) (Arg.imm 3) fun p => ccQZ32 (Arg.var sz) fun p4 =>
        ccQA64 (Arg.var p.1) (Arg.var p4.1) fun p =>
        ccQA64 (Arg.var hp) (Arg.imm 472) fun p5 =>
        Expr.store (Arg.var p.1) (Arg.var p5.1) (Expr.ret (Arg.imm true, ())))))

private noncomputable abbrev ccWvSzLoadAst (wvPtr : Val i64) (lit : Val i32)
    (k : Val i32 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  ccQZ32 (Arg.var lit) fun p => ccQSx (Arg.imm 1) fun s =>
  ccQShl (Arg.var p.1) (Arg.var s.1) fun p => ccQA64 (Arg.var p.1) (Arg.imm 1) fun p =>
  ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var wvPtr) (Arg.var p.1) fun p =>
  Expr.load i32 (Arg.var p.1) k

private noncomputable abbrev ccOccBumpAst (occPtr : Val i64) (lit old_w new_w : Val i32)
    (j : Cont []) : Expr Val Cont [Ty.bool] :=
  ccQC32 .ugt (Arg.var new_w) (Arg.var old_w) fun p =>
  Expr.jnz (Arg.var p.1)
    (ccQZ32 (Arg.var lit) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    ccQA64 (Arg.var occPtr) (Arg.var p.1) fun a =>
    ccQZ32 (Arg.var lit) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    ccQA64 (Arg.var occPtr) (Arg.var p.1) fun a1 =>
    Expr.load i32 (Arg.var a1.1) fun ov =>
    ccQL (OpCode.sub i32) (Arg.var new_w, Arg.var old_w, ()) fun d =>
    ccQA32 (Arg.var ov) (Arg.var d.1) fun s =>
    Expr.store (Arg.var s.1) (Arg.var a.1) (Expr.jump j ()))
    (Expr.jump j ())

private noncomputable def ccV2Nsz2Ast (hp arPtr tmpPtr : BitVec 64) (cref hdr sz : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccQSx (Arg.imm 0) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun b0 =>
  ccQSx (Arg.imm 1) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  ccQA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun b1 =>
  ccQA64 (Arg.var hp) (Arg.imm 104) fun p => Expr.load i64 (Arg.var p.1) fun wvec_b =>
  ccWvSzLoadAst wvec_b b0 fun old0 =>
  ccWvSzLoadAst wvec_b b1 fun old1 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
    (Arg.var hp, Arg.var b0, Arg.var b1, ()) fun br =>
  ccQC64 .eq (Arg.var br.1) (Arg.imm 20) fun p1 =>
  Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm false, ()))
    (ccQC64 .eq (Arg.var br.1) (Arg.imm 2) fun p2 =>
    Expr.jnz (Arg.var p2.1) (Expr.ret (Arg.imm true, ()))
      (ccQA64 (Arg.var hp) (Arg.imm 856) fun p => Expr.load i64 (Arg.var p.1) fun occ_b =>
      ccWvSzLoadAst wvec_b b0 fun new0 =>
      Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.group (sig := [[]]) (fun _ =>
            Blocks.cons (fun _ =>
              Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                (Arg.var hp, Arg.var b0, ()) fun _ =>
              Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                (Arg.var hp, Arg.var b1, ()) fun _ =>
              Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                (Arg.var hp, Arg.var hdr, ()) fun _ =>
              ccNsz2GarbAst hp arPtr cref hdr sz b0 b1) Blocks.nil)
            fun J1 =>
            ccQC32 .ne (Arg.var b1) (Arg.var b0) fun pne =>
            Expr.jnz (Arg.var pne.1)
              (ccWvSzLoadAst wvec_b b1 fun new1 =>
              Expr.group (sig := [[]]) (fun _ =>
                Blocks.cons (fun _ => Expr.jump J1.1 ()) Blocks.nil)
                fun J2 => ccOccBumpAst occ_b b1 old1 new1 J2.1)
              (Expr.jump J1.1 ())) Blocks.nil)
        fun J0 => ccOccBumpAst occ_b b0 old0 new0 J0.1))

private theorem cc_nsz2_garb_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz b0 b1 : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h vs R m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccNsz2GarbAst hp h0.arena cref hdr sz b0 b1) m := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hcfg : h0.CfgEq h := hfr.hdr.cfg
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hcr4 : cref.toNat + 4 < vs.arena.length := by have := hwf.2.1; omega
  replace hm := cc_carve_body hcfg hm
  unfold ccNsz2GarbAst
  sym => fsteps_nogrp; ftactic =>
    let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
    let h' := h.set_arena_garbage ag'
    let ar' := ((vs.arena.set cref.toNat ((hdr ||| 0x00080000#32) ||| 0x01000000#32)).set
      (cref.toNat + 3) b0).set (cref.toNat + 4) b1
    let vs' := { vs with arena := ar' }
    have hok' : CcStateOk F0 F_cur h0 refs0 gu23 h' vs' :=
      cc_nsz2_garb_ok (b0 := b0) (b1 := b1) (ag' := ag') hok href hhdr
    refine hQ true h' vs' _ hok' (fun h => by cases h) ?_
    refine cc_uncarve_body_mod (vs := vs) hcfg
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    unfold CcBodyMem
    rw [← hF hp h h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    rename_i hm_s; (iterate 3 fold_pk at hm_s); fperm! hm_s

private theorem cc_v2_nsz2_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vsf : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf) (hcv2 : 2 ≤ hf.max_vars.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take 2).map BitVec.toNat)))
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take 2).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccV2Nsz2Ast hp h0.arena h0.tmp_lits cref hdr sz) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hmv_lt := hb.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hb.cur_vars_le
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hwv_len : vsf.watch_vec.length = 4 * hf.max_vars.toNat := hlen .watch_vec (by decide)
  have hwv_ptr : hf.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h0_tmp : 0 < vsf.tmp_lits.length := by omega
  have h1_tmp : 1 < vsf.tmp_lits.length := by omega
  have htake2 : (vsf.tmp_lits.take 2).map BitVec.toNat =
      [(vsf.tmp_lits[0]'h0_tmp).toNat, (vsf.tmp_lits[1]'h1_tmp).toNat] := by
    rw [show vsf.tmp_lits.take 2 = [vsf.tmp_lits[0]'h0_tmp, vsf.tmp_lits[1]'h1_tmp] from
      match vsf.tmp_lits, h0_tmp, h1_tmp with | _ :: _ :: _, _, _ => rfl]; rfl
  rw [htake2] at htmp_ent htmp_lt
  have hb0_lt : (vsf.tmp_lits[0]'h0_tmp).toNat < 2 * hf.cur_vars.toNat :=
    htmp_lt _ (by simp)
  have hb1_lt : (vsf.tmp_lits[1]'h1_tmp).toNat < 2 * hf.cur_vars.toNat :=
    htmp_lt _ (by simp)
  have hb0_wv : 2 * (vsf.tmp_lits[0]'h0_tmp).toNat + 1 < vsf.watch_vec.length := by omega
  have hb1_wv : 2 * (vsf.tmp_lits[1]'h1_tmp).toNat + 1 < vsf.watch_vec.length := by omega
  replace hmf := cc_carve_body hcfg hmf
  unfold ccV2Nsz2Ast
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_of_spec _ _ (hAddBin _ mf _ X ?_)
    dsimp only [addBinTopSpecWith, T.vals, Arg.val]
    refine ⟨F0, F_cur, hf, vsf, ArrSet hf (checkClauseArrs.filter (· ∉ addBinArrs)) vsf ⋆ R,
      cc_add_bin_pre hok, ⟨F_cur, hf.arena_len.toNat, vsf.arena, hw.watches⟩,
      fun _ _ => htmp_ent,
      cc_carve_sub addBinArrs_sub_checkClause addBinArrs_nodup (cc_uncarve_body hcfg hmf), ?_⟩
    intro br te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs2 m2 hpost hm2
    let h2 := addBinHdr hf te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    have hok2 := cc_add_bin_post hok hpost
    have har2_eq : vs2.arena = vsf.arena := hpost.unowned_eq .arena (by decide)
    replace hm2 := cc_uncarve_sub addBinArrs_sub_checkClause addBinArrs_nodup
      (h := hf) (h' := h2) rfl hpost.unowned_eq hm2
    sym =>
      fsteps_nogrp
      · ftactic => exact hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_20 (by assumption)).1) hm2
      · ftactic => exact hQ true h2 vs2 m2 hok2 (fun h => by cases h) hm2
      · ftactic =>
          have hwv2_len : vs2.watch_vec.length = 4 * hf.max_vars.toNat :=
            hok2.2.2.1 .watch_vec (by decide)
          have hocc2_len : vs2.work_stk2.length = 2 * hf.max_vars.toNat :=
            hok2.2.2.1 .work_stk2 (by decide)
          have hb0_wv2 : 2 * (vsf.tmp_lits[0]'h0_tmp).toNat + 1 < vs2.watch_vec.length := by omega
          have hb1_wv2 : 2 * (vsf.tmp_lits[1]'h1_tmp).toNat + 1 < vs2.watch_vec.length := by omega
          have hb0_occ2 : (vsf.tmp_lits[0]'h0_tmp).toNat < vs2.work_stk2.length := by omega
          have hb1_occ2 : (vsf.tmp_lits[1]'h1_tmp).toNat < vs2.work_stk2.length := by omega
          have hwv2_ptr : h2.watch_vec = hf.watch_vec := rfl
          have hm2_wo := cc_carve_wv_occ hm2
          sym => fsteps_nogrp; ftactic =>
            let WvOccInv : List (BitVec 32) → Mem 64 → Prop := fun occ_x mx =>
              occ_x.length = 2 * hf.max_vars.toNat ∧
              (Eq (h2.At hp) ⋆ array (t := i32) h2.watch_vec vs2.watch_vec ⋆
                array (t := i32) h2.work_stk2 occ_x ⋆
                (ArrSet h2 (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs2 ⋆ F hp h2 ⋆ R)) mx
            refine wp_join_state0 (α := List (BitVec 32)) WvOccInv ?_ ?_
            · intro _ occA mA ⟨hoccA_len, hmA⟩
              rw [Blocks.get_here]
              refine wp_join_state0 (α := List (BitVec 32)) WvOccInv ?_ ?_
              · intro _ occB mB ⟨hoccB_len, hmB⟩
                rw [Blocks.get_here]
                have hok2' := cc_set_occ_ok hok2 hoccB_len
                have hm2' := cc_uncarve_wv_occ hmB
                refine cc_call_mark_added hMarkAdd hok2' hm2' fun vs3 m3 hok3 h3eq hm3 => ?_
                refine cc_call_mark_added hMarkAdd hok3 hm3 fun vs4 m4 hok4 h4eq hm4 => ?_
                refine cc_call_dec_count hF hDec hok4 hm4 fun m5 hok5 hm5 => ?_
                let hd := decClauseCountHdr h2 hdr
                have har4_eq : vs4.arena = vsf.arena := by
                  have h4a := h4eq .arena (by decide) (by decide)
                  have h3a := h3eq .arena (by decide) (by decide)
                  simp only [arrset_simp] at h4a h3a
                  rw [h4a, h3a]; exact har2_eq
                change CcStateOk F0 F_cur h0 refs0 gu23 hd vs4 at hok5
                change CcMem F hp hd vs4 R m5 at hm5
                have href5 : cref.toNat ∈ arenaClauseRefs vs4.arena hd.arena_len.toNat := by
                  rw [hok5.2.2.2.2.2.2.1, ← hok2.2.2.2.2.2.2.1, har2_eq]; exact href
                exact cc_nsz2_garb_wp Γ F hF hok5 href5 (har4_eq.symm ▸ hhdr) hm5 hQ
              · intro _ hJ1
                have hb1_occA : (vsf.tmp_lits[1]'h1_tmp).toNat < occA.length := by omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state0 (α := List (BitVec 32)) WvOccInv
                        (fun _ occB mB hB => by rw [Blocks.get_here]; exact hJ1 occB mB hB) ?_
                      intro _ hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i mA' occx _ hx hmA'
                            exact hJ2 occx mA' ⟨hx.trans hoccA_len, fperm% hmA'⟩
                        · ftactic => exact hJ2 occA mA ⟨hoccA_len, hmA⟩
                  · ftactic => exact hJ1 occA mA ⟨hoccA_len, hmA⟩
            · intro _ hJ0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i m2' occx _ hx hm2'
                    exact hJ0 occx m2' ⟨hx.trans hocc2_len, fperm% hm2'⟩
                · ftactic => exact hJ0 vs2.work_stk2 m2 ⟨hocc2_len, hm2_wo⟩

/-! ## 3. `nsz ≥ 3` Sub-Proof (`cc_v2_nsz3_wp`) -/

private def ccNsz3Arrs : List ArrayFieldTag := [.arena, .flags, .glue_used, .tmp_lits]

private theorem ccNsz3Arrs_sub : ccNsz3Arrs ⊆ checkClauseArrs := by decide
private theorem ccNsz3Arrs_nodup : ccNsz3Arrs.Nodup := by decide

private def ccNsz3RestBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (vsR : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vsR ⋆ F hp h ⋆ R

private def ccNsz3PostBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (fl gu tmp : List (BitVec 32)) (vsR : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h0.flags fl ⋆ array (t := i32) h0.glue_used gu ⋆
    array (t := i32) h0.tmp_lits tmp ⋆ ccNsz3RestBox F hp h0 h vsR R

private def ccNsz3Mem (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (ar fl gu tmp : List (BitVec 32)) (vsR : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i32) h0.flags fl ⋆
    array (t := i32) h0.glue_used gu ⋆ array (t := i32) h0.tmp_lits tmp ⋆
    ccNsz3RestBox F hp h0 h vsR R) m

private theorem cc_carve_nsz3 {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CcMem F hp h vs R m) :
    ccNsz3Mem F hp h0 h vs.arena vs.flags vs.glue_used vs.tmp_lits vs R m := by
  unfold CcMem at hm; unfold ccNsz3Mem ccNsz3RestBox
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve ccNsz3Arrs ccNsz3Arrs_sub checkClauseArrs_nodup
    ccNsz3Arrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .flags, .glue_used, .tmp_lits] vs ⋆
    ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm; fperm

private theorem cc_uncarve_nsz3 {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {ar fl gu : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hm : ccNsz3Mem F hp h0 h ar fl gu vs.tmp_lits vs R m) :
    CcMem F hp h { vs with arena := ar, flags := fl, glue_used := gu } R m := by
  let vs' := { vs with arena := ar, flags := fl, glue_used := gu }
  have hrest : ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vs' =
      ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2
      cases a <;> first | rfl | exact absurd (by decide) hne
  unfold CcMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve ccNsz3Arrs ccNsz3Arrs_sub checkClauseArrs_nodup
    ccNsz3Arrs_nodup]
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .flags, .glue_used, .tmp_lits] vs' ⋆
    ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vs') ⋆ F hp h ⋆ R) m
  rw [hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
  unfold ccNsz3Mem ccNsz3RestBox at hm; fperm

private noncomputable def ccV2Nsz3CopyAst (hp arPtr tmpPtr : BitVec 64) (cref nsz : Val i32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    ccQC32 .ult (Arg.var p.1) (Arg.var nsz) fun p1 => Expr.jnz (Arg.var p1.1)
      (ccQZ32 (Arg.var cref) fun p2 => ccQA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
      ccQZ32 (Arg.var p.1) fun p4 => ccQA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
      ccQM64 (Arg.var p5.1) (Arg.imm 4) fun p6 => ccQA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
      ccQZ32 (Arg.var p.1) fun p8 => ccQM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      ccQA64 (Arg.var tmpPtr) (Arg.var p9.1) fun p10 =>
      Expr.load i32 (Arg.var p10.1) fun ld => Expr.store (Arg.var ld) (Arg.var p7.1)
        (ccQZ32 (Arg.var p.1) fun p11 => ccQM64 (Arg.var p11.1) (Arg.imm 4) fun p12 =>
        ccQA64 (Arg.var tmpPtr) (Arg.var p12.1) fun p13 => Expr.load i32 (Arg.var p13.1) fun ld2 =>
        Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
          (Arg.var hp, Arg.var ld2, ()) fun _ =>
        ccQA32 (Arg.var p.1) (Arg.imm 1) fun p14 => Expr.jump Js.1 (Arg.var p14.1, ())))
      cont) Blocks.nil) fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private noncomputable def ccV2Nsz3ShrinkAst (arPtr : BitVec 64) (cref hdr sz nsz : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 2) fun p =>
  ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
  Expr.store (Arg.var nsz) (Arg.var p.1)
    (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 1) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
    Expr.store (t := i32) (Arg.imm 2) (Arg.var p.1)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
        ccQO32 (Arg.var p.1) (Arg.imm 16777216) fun p => ccQZ32 (Arg.var cref) fun p2 =>
        ccQM64 (Arg.var p2.1) (Arg.imm 4) fun p3 => ccQA64 (Arg.var arPtr) (Arg.var p3.1) fun p4 =>
        Expr.store (Arg.var p.1) (Arg.var p4.1) (Expr.ret (Arg.imm true, ()))) Blocks.nil)
        fun Jsh =>
      ccQN32 (Arg.var hdr) (Arg.imm 8388608) fun p =>
      ccQC32 .eq (Arg.var p.1) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
        (ccQZ32 (Arg.var cref) fun p => ccQA64 (Arg.var p.1) (Arg.imm 3) fun p =>
        ccQZ32 (Arg.var sz) fun p2 => ccQA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
        ccQS64 (Arg.var p.1) (Arg.imm 1) fun p => ccQM64 (Arg.var p.1) (Arg.imm 4) fun p =>
        ccQA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1)
          (ccQO32 (Arg.var hdr) (Arg.imm 8388608) fun p => ccQZ32 (Arg.var cref) fun p3 =>
          ccQM64 (Arg.var p3.1) (Arg.imm 4) fun p4 =>
          ccQA64 (Arg.var arPtr) (Arg.var p4.1) fun p5 =>
          Expr.store (Arg.var p.1) (Arg.var p5.1) (Expr.jump Jsh.1 (Arg.var p.1, ()))))
        (Expr.jump Jsh.1 (Arg.var hdr, ()))))

private noncomputable def ccV2Nsz3Ast (hp arPtr tmpPtr : BitVec 64) (cref hdr sz nsz : Val i32) :
    Expr Val Cont [Ty.bool] :=
  ccV2Nsz3CopyAst hp arPtr tmpPtr cref nsz (ccV2Nsz3ShrinkAst arPtr cref hdr sz nsz)

private theorem cc_v2_nsz3_shrink_core_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {arPtr : BitVec 64} {cref hdr sz nsz : BitVec 32}
    {ar_c : List (BitVec 32)} {R_sh : Mem 64 → Prop} {mc : Mem 64}
    (hsz3 : 3 ≤ sz.toNat) (hsz_ar : cref.toNat + 3 + sz.toNat ≤ ar_c.length)
    (hac_lt : ar_c.length < 2 * 2 ^ 28)
    (hmc : (array (t := i32) arPtr ar_c ⋆ R_sh) mc)
    (hDone : ∀ (hdr_s : BitVec 32) (ar_s : List (BitVec 32)) (m_end : Mem 64),
      let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
      (((hdr &&& 0x00800000#32) = 0#32 ∧ hdr_s = hdr ||| 0x00800000#32 ∧
        ar_s = (ar_w.set (cref.toNat + sz.toNat + 3 - 1) 0xFFFFFFFF#32).set cref.toNat
          (hdr ||| 0x00800000#32)) ∨
       ((hdr &&& 0x00800000#32) ≠ 0#32 ∧ hdr_s = hdr ∧ ar_s = ar_w)) →
      (array (t := i32) arPtr (ar_s.set cref.toNat (hdr_s ||| 0x01000000#32)) ⋆ R_sh) m_end →
      Q (true, ()) m_end) :
    wp Γ Q X (ccV2Nsz3ShrinkAst arPtr cref hdr sz nsz) mc := by
  let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
  have _ := hsz3; have _ := hsz_ar; have _ := hac_lt
  unfold ccV2Nsz3ShrinkAst
  sym => fsteps_nogrp; ftactic =>
    rename_i hm_w; (iterate 2 fold_pk at hm_w)
    refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
      (fun x => (x.1, ()))
      (fun (hdr_s, ar_s) ms' =>
        ar_s.length = ar_c.length ∧
        (((hdr &&& 0x00800000#32) = 0#32 ∧ hdr_s = hdr ||| 0x00800000#32 ∧
          ar_s = (ar_w.set (cref.toNat + sz.toNat + 3 - 1) 0xFFFFFFFF#32).set cref.toNat
            (hdr ||| 0x00800000#32)) ∨
         ((hdr &&& 0x00800000#32) ≠ 0#32 ∧ hdr_s = hdr ∧ ar_s = ar_w)) ∧
        (array (t := i32) arPtr ar_s ⋆ R_sh) ms') ?_ ?_
    · rintro _ ⟨hdr_s, ar_s⟩ ms' ⟨hars_l, hcase, hms'⟩
      rw [Blocks.get_here]; dsimp only
      have _ : cref.toNat < ar_s.length := by rw [hars_l]; omega
      sym => fsteps_nogrp; ftactic =>
        exact hDone hdr_s ar_s _ hcase (by rename_i hm_s; fold_pk at hm_s; fperm! hm_s)
    · intro _ hJsh
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsh0 : (hdr &&& 0x00800000#32) = 0#32 := by assumption
            let ar_s := (ar_w.set (cref.toNat + sz.toNat + 3 - 1) 0xFFFFFFFF#32).set cref.toNat
              (hdr ||| 0x00800000#32)
            exact hJsh (hdr ||| 0x00800000#32, ar_s) _
              ⟨by simp [ar_s, ar_w], Or.inl ⟨hsh0, rfl, rfl⟩,
               by dsimp only [ar_s, ar_w]; rename_i hm_s; (iterate 2 fold_pk at hm_s); fperm! hm_s⟩
        · ftactic =>
            have hsh1 : (hdr &&& 0x00800000#32) ≠ 0#32 := by assumption
            exact hJsh (hdr, ar_w) _
              ⟨by simp [ar_w], Or.inr ⟨hsh1, rfl, rfl⟩,
               by dsimp only [ar_w]; fperm! hm_w⟩

private theorem cc_v2_nsz3_copy_wp (Γ : Env) (F : FwdExtraFrame)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {hp : BitVec 64} {h0 hf : FullHdr} {gu23 : Option (BitVec 32)} {vsf : ArrVals}
    {R : Mem 64 → Prop} {cref nsz : BitVec 32} {mf : Mem 64}
    {Q : Post [Ty.bool]} {X : XPost} {cont : Expr Val Cont [Ty.bool]}
    (hcfg : h0.CfgEq hf) (hb : DenseHdrBounds hf)
    (har_len : vsf.arena.length = hf.arena_cap.toNat)
    (hfl_len : vsf.flags.length = hf.max_vars.toNat)
    (hgu_len : vsf.glue_used.length = 64) (hgu23_0 : vsf.glue_used[23]? = gu23)
    (htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat)
    (hnsz_ar : cref.toNat + 3 + nsz.toNat ≤ vsf.arena.length)
    (hnsz_cv : nsz.toNat ≤ hf.cur_vars.toNat)
    (hmf : ccNsz3Mem F hp h0 hf vsf.arena vsf.flags vsf.glue_used vsf.tmp_lits vsf R mf)
    (hCont : ∀ (ar_c fl_c gu_c : List (BitVec 32)) (mc : Mem 64),
      ar_c.length = vsf.arena.length → fl_c.length = hf.max_vars.toNat →
      gu_c.length = 64 → gu_c[23]? = gu23 →
      (∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ idx →
        ar_c[idx]? = vsf.arena[idx]?) →
      (∀ idx < nsz.toNat, ar_c[cref.toNat + 3 + idx]? = vsf.tmp_lits[idx]?) →
      ccNsz3Mem F hp h0 hf ar_c fl_c gu_c vsf.tmp_lits vsf R mc →
      wp Γ Q X cont mc) :
    wp Γ Q X (ccV2Nsz3CopyAst hp h0.arena h0.tmp_lits cref nsz cont) mf := by
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have hcv_lt : hf.cur_vars.toNat < 2 ^ 32 := by have := hb.cur_vars_le; omega
  have hfl_ptr : hf.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hgu_ptr : hf.glue_used = h0.glue_used := congrArg FullHdrCfg.glue_used hcfg
  let LpSt := BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold ccV2Nsz3CopyAst
  refine wp_while_state1 (α := LpSt) (fun s => s.1) (fun s => nsz.toNat - s.1.toNat)
    (fun (ic, ar_c, fl_c, gu_c) mc =>
      ar_c.length = vsf.arena.length ∧ fl_c.length = hf.max_vars.toNat ∧ gu_c.length = 64 ∧
      gu_c[23]? = gu23 ∧ ic.toNat ≤ nsz.toNat ∧
      (∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + ic.toNat ≤ idx →
        ar_c[idx]? = vsf.arena[idx]?) ∧
      (∀ idx < ic.toNat, ar_c[cref.toNat + 3 + idx]? = vsf.tmp_lits[idx]?) ∧
      ccNsz3Mem F hp h0 hf ar_c fl_c gu_c vsf.tmp_lits vsf R mc) ?_ ?_
  · intro _ hLc
    sym => fsteps_nogrp; ftactic =>
      exact hLc (0#32, vsf.arena, vsf.flags, vsf.glue_used) mf
        ⟨rfl, hfl_len, hgu_len, hgu23_0, Nat.zero_le _, fun _ _ => rfl,
         fun _ hi => by simp at hi, hmf⟩
  · rintro _ ⟨ic, ar_c, fl_c, gu_c⟩ mc
      ⟨harc_l, hflc_l, hguc_l, hgu23_c, hic_le, hout_c, hcopy_c, hmc⟩ hLc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hic_lt : ic.toNat < nsz.toNat := by assumption
          have hic_tmp : ic.toNat < vsf.tmp_lits.length := by have := hb.cur_vars_le; omega
          have hic_ar : cref.toNat + ic.toNat + 3 < ar_c.length := by omega
          have hic1 := cc_add1_bv32 (i := ic) (by omega)
          obtain ⟨hl', ho', hc'⟩ := cc_copy_iter harc_l hic_ar hic_tmp hout_c hcopy_c
          let lit := vsf.tmp_lits[ic.toNat]'hic_tmp
          let ar_c1 := ar_c.set (cref.toNat + ic.toNat + 3) lit
          unfold ccNsz3Mem ccNsz3RestBox at hmc
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i hm_c1; fold_pk at hm_c1
              refine wp_call_of_spec _ _ (hMarkAdd (hp, lit, ()) _ _ X
                ⟨hf, fl_c, gu_c,
                 array (t := i32) h0.arena ar_c1 ⋆ array (t := i32) h0.tmp_lits vsf.tmp_lits ⋆
                   ArrSet h0 (checkClauseArrs.filter (· ∉ ccNsz3Arrs)) vsf ⋆ R,
                 hcv_lt, by have := hb.cur_vars_le; omega, hguc_l,
                 by rw [hfl_ptr, hgu_ptr]; fperm! hm_c1, ?_⟩)
              by_cases hle : hf.cur_vars.toNat ≤ lit.toNat / 2
              · simp only [hle, ↓reduceIte]
                sym => fsteps_nogrp; ftactic =>
                  exact hLc (ic + 1#32, ar_c1, fl_c, gu_c) _ (by dsimp only; omega)
                    ⟨hl', hflc_l, hguc_l, hgu23_c, by omega, by rw [hic1]; exact ho',
                     by rw [hic1]; exact hc', by
                       unfold ccNsz3Mem ccNsz3RestBox
                       fperm! hm_c1⟩
              · simp only [hle, ↓reduceIte]
                intro m_ma hm_ma
                let v := lit.toNat / 2
                let fv := fl_c[v]?.getD 0#32
                let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
                let fl' := fl_c.set v (fv ||| 8#32 ||| fbit)
                let gu' := if (fv &&& fbit) = 0#32 then
                  extSet64List gu_c 24 (extGet64Val gu_c 24 + 1#64) else gu_c
                have hgu23' : gu'[23]? = gu23 := by
                  dsimp only [gu']; split
                  · simp only [extSet64List]
                    rw [List.getElem?_set_ne (by decide : 24 + 1 ≠ 23),
                      List.getElem?_set_ne (by decide : 24 ≠ 23)]
                    exact hgu23_c
                  · exact hgu23_c
                sym => fsteps_nogrp; ftactic =>
                  exact hLc (ic + 1#32, ar_c1, fl', gu') m_ma (by dsimp only; omega)
                    ⟨hl', by simp [fl', hflc_l],
                     by dsimp only [gu']; split <;> simp [extSet64List, hguc_l], hgu23',
                     by omega, by rw [hic1]; exact ho', by rw [hic1]; exact hc', by
                       unfold ccNsz3Mem ccNsz3RestBox; rw [← hfl_ptr, ← hgu_ptr]; fperm⟩
      · ftactic =>
          have hic_eq : ic.toNat = nsz.toNat := by omega
          exact hCont ar_c fl_c gu_c mc harc_l hflc_l hguc_l hgu23_c
            (by rw [← hic_eq]; exact hout_c) (by rw [← hic_eq]; exact hcopy_c) hmc

private theorem cc_v2_nsz3_wp (Γ : Env) (F : FwdExtraFrame)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vsf : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz nsz : BitVec 32}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat)))
    (htmp_nd : (((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccV2Nsz3Ast hp h0.arena h0.tmp_lits cref hdr sz nsz) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; unfold dimacsBound at hac_lt
  have har_len : vsf.arena.length = hf.arena_cap.toNat := hlen .arena (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  unfold ccV2Nsz3Ast
  refine cc_v2_nsz3_copy_wp Γ F hMarkAdd hcfg hb har_len
    (hlen .flags (by decide)) (hlen .glue_used (by decide)) hok.2.2.2.2.2.2.2
    (hlen .tmp_lits (by decide)) (by omega) (by omega) (cc_carve_nsz3 hcfg hmf)
    fun ar_c fl_c gu_c mc harc_l hflc_l hguc_l hgu23_c hout_c hcopy_c hmc => ?_
  let vsf_fg := { vsf with flags := fl_c, glue_used := gu_c }
  have hok_fg : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf_fg :=
    cc_set_fl_gu_ok hok hflc_l hguc_l hgu23_c
  let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
  have hmc_p : (array (t := i32) h0.arena ar_c ⋆
      ccNsz3PostBox F hp h0 hf fl_c gu_c vsf.tmp_lits vsf R) mc := by
    unfold ccNsz3PostBox; unfold ccNsz3Mem at hmc; fperm hmc
  refine cc_v2_nsz3_shrink_core_wp (by omega) (by omega) (by omega) hmc_p
    fun hdr_s ar_s m_end hcase hm_end => ?_
  have hpost_s : CcStateOk F0 F_cur h0 refs0 gu23 hf { vsf_fg with arena := ar_s } ∧
      hdr_s = arenaHdr ar_s cref.toNat ∧ arenaClauseSize ar_s cref.toNat = nsz.toNat ∧
      arenaClauseGarb ar_s cref.toNat = false := by
    rcases hcase with ⟨hsh0, h1, h2⟩ | ⟨hsh1, h1, h2⟩
    · subst hdr_s ar_s
      exact cc_shrink_post (ar_c := ar_c)
        (ar' := (ar_w.set (cref.toNat + sz.toNat + 3 - 1) 0xFFFFFFFF#32).set cref.toNat
          (hdr ||| 0x00800000#32))
        (hdr' := hdr ||| 0x00800000#32) hok_fg href hng hsz hhdr hnsz3 hnsz_lt
        (by simp [ar_w, harc_l, vsf_fg]) harc_l hout_c hcopy_c
        htmp_lt htmp_nd htmp_ent (by simp [hsh0])
        (by rw [List.getElem?_set_self (by simp [ar_w, harc_l]; omega)])
        (by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harc_l]; omega)])
        (by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; simp)
        (fun idx _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
        (fun _ => ⟨by
          rw [List.getElem?_set_ne (by omega),
            show cref.toNat + 3 + sz.toNat - 1 = cref.toNat + sz.toNat + 3 - 1 by omega,
            List.getElem?_set_self (by simp [ar_w, harc_l]; omega)],
          fun idx _ _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]⟩)
        (fun hne => absurd hsh0 hne)
        (fun idx _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
    · subst hdr_s ar_s
      exact cc_shrink_post (ar_c := ar_c) (ar' := ar_w) (hdr' := hdr)
        hok_fg href hng hsz hhdr hnsz3 hnsz_lt (by simp [ar_w, harc_l, vsf_fg]) harc_l hout_c
        hcopy_c htmp_lt htmp_nd htmp_ent (by simp [hsh1])
        (by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            hout_c cref.toNat (Or.inl (by omega)), hhdr]
            unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some])
        (by dsimp only [ar_w]; rw [List.getElem?_set_self (by simp [harc_l]; omega)])
        (by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by omega)]; simp)
        (fun idx _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
        (fun h0' => absurd h0' hsh1)
        (fun _ idx _ _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
        (fun idx _ => by dsimp only [ar_w]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)])
  obtain ⟨hoks, hhdrs, hszs, hngs⟩ := hpost_s
  have href_s : cref.toNat ∈ arenaClauseRefs ar_s hf.arena_len.toNat := by
    rw [hoks.2.2.2.2.2.2.1, ← hok_fg.2.2.2.2.2.2.1]; exact href
  have hsub := cc_nsz3_sub_ok hoks href_s hngs hszs hhdrs
  refine hQ true hf
    { vsf_fg with arena := ar_s.set cref.toNat (hdr_s ||| 0x01000000#32) }
    m_end hsub.1 (fun h => by cases h) ?_
  exact cc_uncarve_nsz3 (vs := vsf) hcfg (by
    unfold ccNsz3Mem; unfold ccNsz3PostBox at hm_end; fperm hm_end)

/-! ## 4. Filter & Post-Scan Sub-Proofs (`cc_v2_filter_wp`, `cc_v2_post_scan_wp`) -/

private def CcLoopBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (wv : List (BitVec 32)) (vsR : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h0.watch_vec wv ⋆ ArrSet h0 ccBodyRest vsR ⋆ F hp h ⋆ R

private abbrev CcBodyMemB (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (ar fl wv tmp : List (BitVec 32)) (vals lm : List (BitVec 8))
    (vsR : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vals ⋆
    array (t := i8) h0.lit_mark lm ⋆ array (t := i32) h0.flags fl ⋆
    array (t := i32) h0.tmp_lits tmp ⋆ CcLoopBox F hp h0 h wv vsR R) m

private theorem ccBodyMem_to_B {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {vsR : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CcBodyMem F hp h0 h ar fl wv tmp vals lm vsR R m) :
    CcBodyMemB F hp h0 h ar fl wv tmp vals lm vsR R m := by
  unfold CcBodyMemB CcLoopBox; unfold CcBodyMem at hm; fperm hm

private theorem ccBodyMem_of_B {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {vsR : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CcBodyMemB F hp h0 h ar fl wv tmp vals lm vsR R m) :
    CcBodyMem F hp h0 h ar fl wv tmp vals lm vsR R m := by
  unfold CcBodyMem; unfold CcBodyMemB CcLoopBox at hm; fperm hm

private noncomputable abbrev ccDropElimFlagAst (valsPtr flPtr : BitVec 64) (drop : Val i32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun J =>
  ccQL (OpCode.lshr i32) (Arg.var drop, Arg.imm 1, ()) fun p =>
  ccQL (OpCode.shl i32) (Arg.var p.1, Arg.imm 1, ()) fun p =>
  ccQZ32 (Arg.var p.1) fun p => ccQA64 (Arg.var valsPtr) (Arg.var p.1) fun p =>
  Expr.load i8 (Arg.var p.1) fun ld =>
  ccQTr (Arg.imm 0) fun p1 => ccQL (OpCode.sext 8 32) (Arg.var ld, ()) fun p2 =>
  ccQL (OpCode.sext 8 32) (Arg.var p1.1, ()) fun p3 =>
  ccQC32 .eq (Arg.var p2.1) (Arg.var p3.1) fun p4 =>
  Expr.jnz (Arg.var p4.1)
    (ccQL (OpCode.lshr i32) (Arg.var drop, Arg.imm 1, ()) fun p => ccQZ32 (Arg.var p.1) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var flPtr) (Arg.var p.1) fun p5 =>
    ccQL (OpCode.lshr i32) (Arg.var drop, Arg.imm 1, ()) fun p => ccQZ32 (Arg.var p.1) fun p =>
    ccQM64 (Arg.var p.1) (Arg.imm 4) fun p => ccQA64 (Arg.var flPtr) (Arg.var p.1) fun p6 =>
    Expr.load i32 (Arg.var p6.1) fun ld2 => ccQO32 (Arg.var ld2) (Arg.imm 16) fun p7 =>
    Expr.store (Arg.var p7.1) (Arg.var p5.1) (Expr.jump J.1 ()))
    (Expr.jump J.1 ())

private noncomputable def ccV2FilterLoopAst (arPtr valsPtr tmpPtr : BitVec 64)
    (cref sz drop : Val i32) (cont : Val i32 → Val i32 → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun Lf => Blocks.cons (fun p =>
    ccQC32 .ult (Arg.var p.1) (Arg.var sz) fun p1 => Expr.jnz (Arg.var p1.1)
      (ccQZ32 (Arg.var cref) fun p2 => ccQA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
      ccQZ32 (Arg.var p.1) fun p4 => ccQA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
      ccQM64 (Arg.var p5.1) (Arg.imm 4) fun p6 => ccQA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
      Expr.load i32 (Arg.var p7.1) fun ld =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun q =>
        ccQA32 (Arg.var p.1) (Arg.imm 1) fun p8 =>
        Expr.jump Lf.1 (Arg.var p8.1, Arg.var q.1, ())) Blocks.nil) fun J =>
      ccQC32 .ne (Arg.var ld) (Arg.var drop) fun p9 => Expr.jnz (Arg.var p9.1)
        (ccQZ32 (Arg.var ld) fun p10 => ccQA64 (Arg.var valsPtr) (Arg.var p10.1) fun p11 =>
        Expr.load i8 (Arg.var p11.1) fun ldv => ccQTr (Arg.imm 0) fun p12 =>
        ccQL (OpCode.sext 8 32) (Arg.var ldv, ()) fun p13 =>
        ccQL (OpCode.sext 8 32) (Arg.var p12.1, ()) fun p14 =>
        ccQC32 .eq (Arg.var p13.1) (Arg.var p14.1) fun p15 => Expr.jnz (Arg.var p15.1)
          (ccQZ32 (Arg.var p.2.1) fun p16 => ccQM64 (Arg.var p16.1) (Arg.imm 4) fun p17 =>
          ccQA64 (Arg.var tmpPtr) (Arg.var p17.1) fun p18 => Expr.store (Arg.var ld) (Arg.var p18.1)
            (ccQA32 (Arg.var p.2.1) (Arg.imm 1) fun p19 => Expr.jump J.1 (Arg.var p19.1, ())))
          (Expr.jump J.1 (Arg.var p.2.1, ())))
        (Expr.jump J.1 (Arg.var p.2.1, ())))
      (cont p.1 p.2.1)) Blocks.nil) fun Lf => Expr.jump Lf.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def ccV2FilterAst (hp arPtr valsPtr flPtr tmpPtr : BitVec 64)
    (cref hdr sz drop : Val i32) : Expr Val Cont [Ty.bool] :=
  ccDropElimFlagAst valsPtr flPtr drop
    (ccV2FilterLoopAst arPtr valsPtr tmpPtr cref sz drop fun _ nsz =>
      ccQC32 .ule (Arg.var nsz) (Arg.imm 2) fun p20 => Expr.jnz (Arg.var p20.1)
        (ccV2Nsz2Ast hp arPtr tmpPtr cref hdr sz) (ccV2Nsz3Ast hp arPtr tmpPtr cref hdr sz nsz))

private theorem cc_filter_take_keep2 {tmp : List (BitVec 32)} {cl : List Nat} {nsz i : Nat}
    {li : BitVec 32} {drop : Nat} {vals : List (BitVec 8)}
    (hnsz_lt : nsz < tmp.length) (hi_lt : i < cl.length)
    (hget : cl[i]'hi_lt = li.toNat) (hne : li.toNat ≠ drop)
    (hz : (vals[li.toNat]?.getD 0#8 == 0#8) = true)
    (hfilt : (tmp.take nsz).map BitVec.toNat =
      (cl.take i).filter (fun l => l != drop && (vals[l]?.getD 0#8 == 0#8))) :
    ((tmp.set nsz li).take (nsz + 1)).map BitVec.toNat =
      (cl.take (i + 1)).filter (fun l => l != drop && (vals[l]?.getD 0#8 == 0#8)) := by
  have hlen_set : nsz + 1 ≤ (tmp.set nsz li).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hlen_set, List.map_append, List.map_singleton,
    List.take_set_of_le (Nat.le_refl _), List.getElem_set_self (by simp; omega), hfilt,
    List.take_succ_eq_append_getElem hi_lt, hget, List.filter_append]
  have hbn : (li.toNat != drop && (vals[li.toNat]?.getD 0#8 == 0#8)) = true := by
    simp [bne_iff_ne.mpr hne, hz]
  simp [hbn]

private theorem cc_filter_take_skip2 {cl : List Nat} {i : Nat} {li : BitVec 32}
    {drop : Nat} {vals : List (BitVec 8)} (hi_lt : i < cl.length)
    (hget : cl[i]'hi_lt = li.toNat)
    (hskip : (li.toNat != drop && (vals[li.toNat]?.getD 0#8 == 0#8)) = false) :
    (cl.take (i + 1)).filter (fun l => l != drop && (vals[l]?.getD 0#8 == 0#8)) =
      (cl.take i).filter (fun l => l != drop && (vals[l]?.getD 0#8 == 0#8)) := by
  rw [List.take_succ_eq_append_getElem hi_lt, hget, List.filter_append]
  simp [hskip]

private theorem cc_v2_filter_post {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hf : FullHdr}
    {vsf : ArrVals} {cref sz drop_f : BitVec 32} {unass : List Nat}
    {i nsz : BitVec 32} {tmp' : List (BitVec 32)}
    (hb : DenseHdrBounds hf) (hw : CoreWitnessInv F0 F_cur hf vsf)
    (hnd : ArenaVarsNodup hf.arena_len.toNat vsf.arena) (hfr : ForwardDenseFrame h0 hf)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hal : hf.arena_len.toNat ≤ vsf.arena.length)
    (hsz_cv : arenaClauseSize vsf.arena cref.toNat ≤ hf.cur_vars.toNat)
    (hdrop_mem : drop_f.toNat ∈ unass)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hunass3 : 3 ≤ unass.length)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))))
    (htl' : tmp'.length = hf.max_vars.toNat) (hi_eq : i.toNat = sz.toNat)
    (hnsz_le : nsz.toNat ≤ i.toNat)
    (hfilt : (tmp'.take nsz.toNat).map BitVec.toNat =
      ((arenaClauseLits vsf.arena cref.toNat).take i.toNat).filter
        (fun l => l != drop_f.toNat && (vsf.values[l]?.getD 0#8 == 0#8))) :
    (tmp'.take nsz.toNat).map BitVec.toNat = unass.filter (· != drop_f.toNat) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp'.take nsz.toNat).map BitVec.toNat)) ∧
    2 ≤ nsz.toNat ∧ nsz.toNat < sz.toNat := by
  have hwf := hw.arena.refs_wf cref.toNat href
  have hcl_len : (arenaClauseLits vsf.arena cref.toNat).length = sz.toNat := by
    rw [arenaClauseLits_length (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal)), hsz]
  have htmp_eq : (tmp'.take nsz.toNat).map BitVec.toNat = unass.filter (· != drop_f.toNat) := by
    rw [hi_eq, ← hcl_len, List.take_length] at hfilt
    have heq_f : (arenaClauseLits vsf.arena cref.toNat).filter
        (fun l => l != drop_f.toNat && (vsf.values[l]?.getD 0#8 == 0#8)) =
        ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat)).filter
          (fun l => vsf.values[l]?.getD 0#8 == 0#8) := by
      rw [← List.filter_filter]; exact cc_unass_filter_comm.symm
    rw [hfilt, heq_f, cc_unass_filter_comm, ← hunass_eq]
  have hfilt_c : ((arenaClauseLits vsf.arena cref.toNat).filter
      (· != drop_f.toNat)).filter (fun l => vsf.values[l]?.getD 0#8 == 0#8) =
      (tmp'.take nsz.toNat).map BitVec.toNat := by
    rw [htmp_eq, hunass_eq, ← cc_unass_filter_comm]
  have htmp_ent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp'.take nsz.toNat).map BitVec.toNat)) := by
    rw [← hfilt_c]
    refine cc_filter_false_entails hent_drop fun l hl hf_eq => ?_
    have hl_c := (List.mem_filter.mp hl).1
    exact cc_vals_eq0_false_sound (level0ValsSound_of_core hw hfr.cur_level_zero)
      (hw.arena.lits_lt cref.toNat href hng l hl_c) (hno_pos l hl_c) hf_eq
  have hsub_u : unass.erase drop_f.toNat = unass.filter (· != drop_f.toNat) := by
    have hnd_c := hnd cref.toNat href hng
    have hnd_l : (arenaClauseLits vsf.arena cref.toNat).Nodup := list_nodup_of_map (· / 2) hnd_c
    have hnd_u : unass.Nodup := by rw [hunass_eq]; exact hnd_l.filter _
    exact hnd_u.erase_eq_filter drop_f.toNat
  have hlen_u : (unass.filter (· != drop_f.toNat)).length = unass.length - 1 := by
    rw [← hsub_u]; exact List.length_erase_of_mem hdrop_mem
  have hlen_tmp : nsz.toNat = unass.length - 1 := by
    have h1 := congrArg List.length htmp_eq
    have := hb.cur_vars_le
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega), hlen_u] at h1
    exact h1
  have hunass_le : unass.length ≤ sz.toNat := by
    rw [hunass_eq, ← hcl_len]; exact List.length_filter_le _ _
  rw [hsz] at hsz_cv
  exact ⟨htmp_eq, htmp_ent', by omega, by omega⟩

private theorem cc_drop_elim_flag_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {valsPtr flPtr : BitVec 64} {drop_f : BitVec 32}
    {vals : List (BitVec 8)} {fl0 : List (BitVec 32)}
    {R_df : Mem 64 → Prop} {mf : Mem 64} {cont : Expr Val Cont [Ty.bool]}
    (hdrop_v0 : ((drop_f >>> (1 : Nat)) <<< (1 : Nat)).toNat < vals.length)
    (hdrop_fl : (drop_f >>> (1 : Nat)).toNat < fl0.length)
    (hvals_lt : vals.length < 4 * 2 ^ 28) (hfl_lt : fl0.length < 2 * 2 ^ 28)
    (hmf : (array (t := i8) valsPtr vals ⋆ array (t := i32) flPtr fl0 ⋆ R_df) mf)
    (hCont : ∀ (fl1 : List (BitVec 32)) (mf1 : Mem 64),
      fl1.length = fl0.length →
      (array (t := i8) valsPtr vals ⋆ array (t := i32) flPtr fl1 ⋆ R_df) mf1 →
      wp Γ Q X cont mf1) :
    wp Γ Q X (ccDropElimFlagAst valsPtr flPtr drop_f cont) mf := by
  have _ := hvals_lt; have _ := hfl_lt
  unfold ccDropElimFlagAst
  refine wp_join_state0 (α := List (BitVec 32))
    (fun fl1 mf1 => fl1.length = fl0.length ∧
      (array (t := i8) valsPtr vals ⋆ array (t := i32) flPtr fl1 ⋆ R_df) mf1)
    (fun _ fl1 mf1 ⟨hfl1, hmf1⟩ => by rw [Blocks.get_here]; exact hCont fl1 mf1 hfl1 hmf1) ?_
  intro _ hJf
  sym =>
    fsteps_nogrp
    · ftactic =>
        let idx_f := (drop_f >>> (1 : Nat)).toNat
        exact hJf (fl0.set idx_f (fl0[idx_f]'hdrop_fl ||| 16#32)) _
          ⟨by simp, by dsimp only [idx_f]; rename_i hm_s; fold_pk at hm_s; fperm! hm_s⟩
    · ftactic => exact hJf fl0 mf ⟨rfl, hmf⟩

private theorem cc_v2_filter_loop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {arPtr valsPtr tmpPtr : BitVec 64} {cref sz drop_f : BitVec 32}
    {ar tmp0 : List (BitVec 32)} {vals : List (BitVec 8)}
    {R_fl : Mem 64 → Prop} {mf1 : Mem 64}
    {cont : Val i32 → Val i32 → Expr Val Cont [Ty.bool]}
    (har_lt : ar.length < 2 * 2 ^ 28) (hvals_lt : vals.length < 4 * 2 ^ 28)
    (htmp_lt : tmp0.length < 2 * 2 ^ 28)
    (hcl_len : (arenaClauseLits ar cref.toNat).length = sz.toNat)
    (hsz_tmp : sz.toNat ≤ tmp0.length)
    (hlit_at : ∀ idx (hidx : idx < sz.toNat), ∃ hcri : cref.toNat + idx + 3 < ar.length,
      (arenaClauseLits ar cref.toNat)[idx]'(hcl_len.symm ▸ hidx) =
        (ar[cref.toNat + idx + 3]'hcri).toNat ∧
      (ar[cref.toNat + idx + 3]'hcri).toNat < vals.length)
    (hmf1 : (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) tmpPtr tmp0 ⋆ R_fl) mf1)
    (hCont : ∀ (i nsz : BitVec 32) (tmp' : List (BitVec 32)) (m_i : Mem 64),
      tmp'.length = tmp0.length → i.toNat = sz.toNat → nsz.toNat ≤ i.toNat →
      (tmp'.take nsz.toNat).map BitVec.toNat =
        ((arenaClauseLits ar cref.toNat).take i.toNat).filter
          (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8)) →
      (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i32) tmpPtr tmp' ⋆ R_fl) m_i →
      wp Γ Q X (cont i nsz) m_i) :
    wp Γ Q X (ccV2FilterLoopAst arPtr valsPtr tmpPtr cref sz drop_f cont) mf1 := by
  have _ := har_lt; have _ := hvals_lt; have _ := htmp_lt
  unfold ccV2FilterLoopAst
  refine wp_while_state (α := BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun x => (x.1, x.2.1, ())) (fun x => sz.toNat - x.1.toNat)
    (fun (i, nsz, tmp') mf => tmp'.length = tmp0.length ∧
      i.toNat ≤ sz.toNat ∧ nsz.toNat ≤ i.toNat ∧
      (tmp'.take nsz.toNat).map BitVec.toNat =
        ((arenaClauseLits ar cref.toNat).take i.toNat).filter
          (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8)) ∧
      (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i32) tmpPtr tmp' ⋆ R_fl) mf) ?_ ?_
  · intro _ hLf
    sym => fsteps_nogrp; ftactic =>
      exact hLf (0#32, 0#32, tmp0) mf1 ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp, hmf1⟩
  · rintro _ ⟨i, nsz, tmp'⟩ m_i ⟨htl', hi_le, hnsz_le, hfilt, hmi⟩ hLf
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < sz.toNat := by assumption
          obtain ⟨hcri, hli_s, hli_v⟩ := hlit_at i.toNat hi_lt
          let l_i := ar[cref.toNat + i.toNat + 3]'hcri
          have hi1 := cc_add1_bv32 (i := i) (by omega)
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
              (fun x => (x.1, ()))
              (fun (nsz', tmp'') mj' => tmp''.length = tmp0.length ∧
                nsz'.toNat ≤ i.toNat + 1 ∧
                (tmp''.take nsz'.toNat).map BitVec.toNat =
                  ((arenaClauseLits ar cref.toNat).take (i.toNat + 1)).filter
                    (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8)) ∧
                (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
                  array (t := i32) tmpPtr tmp'' ⋆ R_fl) mj') ?_ ?_
            · rintro _ ⟨nsz', tmp''⟩ mj' ⟨htl'', hnl', hfl', hmj'⟩
              rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic =>
                exact hLf (i + 1#32, nsz', tmp'') mj' (by dsimp only; omega)
                  ⟨htl'', by omega, by rw [hi1]; exact hnl', by rw [hi1]; exact hfl', hmj'⟩
            · intro _ hJ52
              have hnsz_tmp : nsz.toNat < tmp'.length := by rw [htl']; omega
              have hnsz1 := cc_add1_bv32 (i := nsz) (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hne_n : l_i.toNat ≠ drop_f.toNat :=
                      fun h => ‹l_i ≠ drop_f› (BitVec.eq_of_toNat_eq h)
                    have hz0 : vals[l_i.toNat]?.getD 0#8 = 0#8 := by
                      have heq : (vals[l_i.toNat]'hli_v).signExtend 32 = 0#32 := by assumption
                      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]
                      exact Common.bv8_sext32_eq0_of_eq0 heq
                    have hzt : (vals[l_i.toNat]?.getD 0#8 == 0#8) = true := by simp [hz0]
                    exact hJ52 (nsz + 1#32, tmp'.set nsz.toNat l_i) _
                      ⟨by simp [htl'], by rw [hnsz1]; omega, by
                        rw [hnsz1]
                        exact cc_filter_take_keep2 hnsz_tmp (by omega) hli_s hne_n hzt hfilt,
                       by rename_i hm_s; fold_pk at hm_s; fperm! hm_s⟩
                · ftactic =>
                    have hnz : (vals[l_i.toNat]'hli_v).signExtend 32 ≠ 0#32 := by assumption
                    have hzf : (vals[l_i.toNat]?.getD 0#8 == 0#8) = false := by
                      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]
                      exact beq_false_of_ne fun h0v => hnz (by rw [h0v]; decide)
                    have hsk : (l_i.toNat != drop_f.toNat &&
                        (vals[l_i.toNat]?.getD 0#8 == 0#8)) = false := by simp [hzf]
                    exact hJ52 (nsz, tmp') m_i
                      ⟨htl', Nat.le_succ_of_le hnsz_le, by
                        rw [cc_filter_take_skip2 (by omega) hli_s hsk]; exact hfilt, hmi⟩
                · ftactic =>
                    have heq_n : l_i.toNat = drop_f.toNat :=
                      congrArg BitVec.toNat (by assumption)
                    have hsk : (l_i.toNat != drop_f.toNat &&
                        (vals[l_i.toNat]?.getD 0#8 == 0#8)) = false := by simp [heq_n]
                    exact hJ52 (nsz, tmp') m_i
                      ⟨htl', Nat.le_succ_of_le hnsz_le, by
                        rw [cc_filter_take_skip2 (by omega) hli_s hsk]; exact hfilt, hmi⟩
      · ftactic =>
          exact hCont i nsz tmp' m_i htl' (by omega) hnsz_le hfilt hmi

private theorem cc_v2_filter_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vsf : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz drop_f : BitVec 32}
    {unass : List Nat} {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf)
    (_hsz3 : 3 ≤ sz.toNat) (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (hdrop_lt : drop_f.toNat < 2 * hf.cur_vars.toNat)
    (hdrop_mem : drop_f.toNat ∈ unass)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hunass3 : 3 ≤ unass.length)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))))
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccV2FilterAst hp h0.arena h0.values h0.flags h0.tmp_lits
      cref hdr sz drop_f) mf := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vsf.arena.length = hf.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vsf.values.length = 2 * hf.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vsf.flags.length = hf.max_vars.toNat := hlen .flags (by decide)
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  have hdrop_v0 : ((drop_f >>> (1 : Nat)) <<< (1 : Nat)).toNat < vsf.values.length := by
    have := hb.cur_vars_le
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hdrop_fl : (drop_f >>> (1 : Nat)).toNat < vsf.flags.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := hb.cur_vars_le; omega
  have hmf_b := ccBodyMem_to_B (cc_carve_body hcfg hmf)
  unfold ccV2FilterAst
  refine cc_drop_elim_flag_wp (vals := vsf.values) (fl0 := vsf.flags)
    (R_df := array (t := i32) h0.arena vsf.arena ⋆ array (t := i8) h0.lit_mark vsf.lit_mark ⋆
      array (t := i32) h0.tmp_lits vsf.tmp_lits ⋆ CcLoopBox F hp h0 hf vsf.watch_vec vsf R)
    hdrop_v0 hdrop_fl (by omega) (by omega)
    (by dsimp only [CcBodyMemB, CcLoopBox] at hmf_b ⊢; fperm hmf_b)
    fun fl1 mf1 hfl1' hmf1 => ?_
  have hfl1 : fl1.length = hf.max_vars.toNat := hfl1'.trans hfl_len
  have hok1 := cc_set_flags_ok hok hfl1
  refine cc_v2_filter_loop_wp (ar := vsf.arena) (vals := vsf.values) (tmp0 := vsf.tmp_lits)
    (R_fl := array (t := i8) h0.lit_mark vsf.lit_mark ⋆ array (t := i32) h0.flags fl1 ⋆
      CcLoopBox F hp h0 hf vsf.watch_vec vsf R)
    (by omega) (by omega) (by omega) (by rw [arenaClauseLits_length (by omega), hsz])
    (by have := hb.cur_vars_le; rw [htmp_len, ← hsz]; omega)
    (fun idx hidx => by
      obtain ⟨_, hcri, hli_get, _, hli_lt⟩ := cc_lit_at hal hw.arena href hng hsz hidx
      exact ⟨hcri, hli_get, by have := hb.cur_vars_le; omega⟩)
    (fperm% hmf1)
    fun i nsz tmp' m_i htl'' hi_eq hnsz_le hfilt hmi => ?_
  have htl' : tmp'.length = hf.max_vars.toNat := htl''.trans htmp_len
  have hmi_b : CcBodyMemB F hp h0 hf vsf.arena fl1 vsf.watch_vec tmp'
      vsf.values vsf.lit_mark vsf R m_i := by dsimp only [CcBodyMemB]; fperm hmi
  have hm_f' := cc_uncarve_body_mod (vs := vsf)
    (vs' := { vsf with flags := fl1, tmp_lits := tmp' }) hcfg
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
    (ccBodyMem_of_B hmi_b)
  obtain ⟨htmp_eq, htmp_ent', hnsz2, hnsz_lt⟩ := cc_v2_filter_post hb hw hnd hfr href hng hsz
    hal hsz_cv hdrop_mem hunass_eq hno_pos hunass3 hent_drop htl' hi_eq hnsz_le hfilt
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hle2 : nsz.toNat ≤ 2 := by assumption
        have hnsz_eq2 : nsz.toNat = 2 := by omega
        have htmp_lt : ∀ l ∈ (tmp'.take 2).map BitVec.toNat,
            l < 2 * hf.cur_vars.toNat := fun l hl => by
          rw [← hnsz_eq2, htmp_eq, hunass_eq] at hl
          have hl_c := (List.mem_filter.mp (List.mem_filter.mp hl).1).1
          exact hw.arena.lits_lt cref.toNat href hng l hl_c
        rw [hnsz_eq2] at htmp_ent'
        exact cc_v2_nsz2_wp Γ F hF hDec hMarkAdd hAddBin (cc_set_tmp_ok hok1 htl')
          (by have := hb.cur_vars_le; omega) href hhdr htmp_ent' htmp_lt hm_f' hQ
    · ftactic =>
        have hgt2 : ¬ nsz.toNat ≤ 2 := by assumption
        have htmp_nd : (((tmp'.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup := by
          rw [htmp_eq, hunass_eq]
          exact fwd_filter_nodup (fwd_filter_nodup (hnd cref.toNat href hng))
        have htmp_lt : ∀ l ∈ (tmp'.take nsz.toNat).map BitVec.toNat,
            l < 2 * hf.cur_vars.toNat := fun l hl => by
          rw [htmp_eq, hunass_eq] at hl
          have hl_c := (List.mem_filter.mp (List.mem_filter.mp hl).1).1
          exact hw.arena.lits_lt cref.toNat href hng l hl_c
        exact cc_v2_nsz3_wp Γ F hMarkAdd (cc_set_tmp_ok hok1 htl') (by omega) hnsz_lt href hng hsz
          hhdr htmp_ent' htmp_nd htmp_lt hm_f' hQ

private noncomputable def ccV2PostScanAst (hp arPtr valsPtr flPtr tmpPtr : BitVec 64)
    (cref hdr sz non_false unit : Val i32) (subsumed : Val .bool) (drop : Val i32) :
    Expr Val Cont [Ty.bool] :=
  Expr.jnz (Arg.var subsumed)
    (ccRetireGarbAst hp arPtr cref hdr sz
      (ccQA64 (Arg.var hp) (Arg.imm 1120) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
      ccQA64 (Arg.var ld) (Arg.imm 1) fun p => ccQA64 (Arg.var hp) (Arg.imm 1120) fun p1 =>
      Expr.store (Arg.var p.1) (Arg.var p1.1) (Expr.ret (Arg.imm true, ()))))
    (ccQC32 .eq (Arg.var drop) (Arg.imm 4294967295) fun p =>
    Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm true, ()))
      (ccQA64 (Arg.var hp) (Arg.imm 1128) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
      ccQA64 (Arg.var ld) (Arg.imm 1) fun p => ccQA64 (Arg.var hp) (Arg.imm 1128) fun p1 =>
      Expr.store (Arg.var p.1) (Arg.var p1.1)
        (ccQC32 .eq (Arg.var non_false) (Arg.imm 2) fun p =>
        Expr.jnz (Arg.var p.1)
          (ccQX32 (Arg.var unit) (Arg.var drop) fun rem_u =>
          ccRetireUnitAst hp arPtr cref hdr sz rem_u.1)
          (ccV2FilterAst hp arPtr valsPtr flPtr tmpPtr cref hdr sz drop))))

private theorem cc_v2_post_scan_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vsf : ArrVals} {R : Mem 64 → Prop}
    {cref hdr sz non_false unit drop_f : BitVec 32} {sub_b : Bool} {unass : List Nat}
    {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf) (hdm0 : h0.dense_mode ≠ 0#64)
    (hsz3 : 3 ≤ sz.toNat) (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (hnf2 : 2 ≤ non_false.toNat) (hunass_len : unass.length = non_false.toNat)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hpair : non_false = 2#32 → ∃ a b, unass = [a, b] ∧
      unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hdrop : sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))) ∧
      drop_f.toNat < 2 * hf.cur_vars.toNat ∧ drop_f.toNat ∈ unass)
    (hmf : CcMem F hp hf vsf R mf)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccV2PostScanAst hp h0.arena h0.values h0.flags h0.tmp_lits
      cref hdr sz non_false unit sub_b drop_f) mf := by
  have hfr := hok.1
  unfold ccV2PostScanAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine cc_retire_garb_wp Γ F hF hMarkRem hDec hok href hhdr hmf fun h1 vs1 m1 hok1 hm1 => ?_
        let h2 := h1.set_fwd_sub_cnt (h1.fwd_sub_cnt + 1#64)
        have hok2 := cc_set_fwd_sub_ok (h1.fwd_sub_cnt + 1#64) hok1
        replace hm1 := cc_carve_body hok1.1.hdr.cfg hm1
        sym => fsteps_nogrp; ftactic =>
          refine hQ true h2 vs1 _ hok2 (fun h => by cases h) ?_
          refine cc_uncarve_body_mod hok1.1.hdr.cfg
            (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
          unfold CcBodyMem
          rw [← hF hp h1 h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; fperm
    · ftactic => exact hQ true hf vsf mf hok (fun h => by cases h) hmf
    · ftactic =>
        obtain ⟨hent_drop, hdrop_lt, hdrop_mem⟩ := hdrop (by assumption) (by assumption)
        let h1 := hf.set_fwd_str_cnt (hf.fwd_str_cnt + 1#64)
        have hok1 : CcStateOk F0 F_cur h0 refs0 gu23 h1 vsf :=
          cc_set_fwd_str_ok (hf.fwd_str_cnt + 1#64) hok
        have hnf2_eq : non_false = 2#32 := by assumption
        obtain ⟨a, b, hun_eq, hunit_eq⟩ := hpair hnf2_eq
        rw [hun_eq] at hdrop_mem
        have hlit_cv : ∀ l ∈ unass, l < 2 * hf.cur_vars.toNat := fun l hl => by
          rw [hunass_eq] at hl
          exact hok.2.2.2.1.arena.lits_lt cref.toNat href hng l (List.mem_filter.mp hl).1
        have ha_lt : a < 2 ^ 32 := by
          have := hlit_cv a (by rw [hun_eq]; simp)
          have := hok.2.1.max_vars_lt; have := hok.2.1.cur_vars_le; unfold dimacsBound at *; omega
        have hb_lt : b < 2 ^ 32 := by
          have := hlit_cv b (by rw [hun_eq]; simp)
          have := hok.2.1.max_vars_lt; have := hok.2.1.cur_vars_le; unfold dimacsBound at *; omega
        have hnd_u : unass.Nodup := by
          rw [hunass_eq]
          exact (list_nodup_of_map (· / 2) (hok.2.2.2.2.2.1 cref.toNat href hng)).filter _
        have hab_ne : a ≠ b := by
          rw [hun_eq] at hnd_u
          exact fun h => (List.nodup_cons.mp hnd_u).1 (List.mem_singleton.mpr h)
        let rem_u := unit ^^^ drop_f
        have hmem_ab : drop_f.toNat = a ∨ drop_f.toNat = b := by simpa using hdrop_mem
        have hrem_facts : rem_u.toNat < 2 * h1.cur_vars.toNat ∧
            ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat)).filter
              (fun l => vsf.values[l]?.getD 0#8 == 0#8) = [rem_u.toNat] := by
          obtain ⟨hd_a, hr_b⟩ | ⟨hd_b, hr_a⟩ := cc_xor_pair_other ha_lt hb_lt hmem_ab
            (show rem_u = _ by dsimp only [rem_u]; rw [hunit_eq])
          · refine ⟨by rw [hr_b]; exact hlit_cv b (by rw [hun_eq]; simp), ?_⟩
            rw [cc_unass_filter_comm, ← hunass_eq, hun_eq, hd_a, hr_b]
            simp [bne_iff_ne, hab_ne.symm]
          · refine ⟨by rw [hr_a]; exact hlit_cv a (by rw [hun_eq]; simp), ?_⟩
            rw [cc_unass_filter_comm, ← hunass_eq, hun_eq, hd_b, hr_a]
            simp [bne_iff_ne, hab_ne]
        have hrem_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [rem_u.toNat]) := by
          rw [← hrem_facts.2]
          refine cc_filter_false_entails hent_drop fun l hl hfl => ?_
          have hl_c := (List.mem_filter.mp hl).1
          exact cc_vals_eq0_false_sound (level0ValsSound_of_core hok.2.2.2.1 hok.1.cur_level_zero)
            (hok.2.2.2.1.arena.lits_lt cref.toNat href hng l hl_c) (hno_pos l hl_c) hfl
        refine cc_retire_unit_wp Γ F hF hMarkRem hDec hUnit hFlush hok1 hdm0 href hhdr
          hrem_facts.1 hrem_ent ?_ hQ
        unfold CcMem
        rw [← ArrSet.congr_hdr (show hf.CfgEq h1 from rfl),
            ← hF hp hf h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
        fperm
    · ftactic =>
        obtain ⟨hent_drop, hdrop_lt, hdrop_mem⟩ := hdrop (by assumption) (by assumption)
        let h1 := hf.set_fwd_str_cnt (hf.fwd_str_cnt + 1#64)
        have hok1 : CcStateOk F0 F_cur h0 refs0 gu23 h1 vsf :=
          cc_set_fwd_str_ok (hf.fwd_str_cnt + 1#64) hok
        have hnf_ne2 : non_false ≠ 2#32 := by assumption
        have hunass3 : 3 ≤ unass.length := by
          have hnf_val : non_false.toNat ≠ 2 := fun h => hnf_ne2 (BitVec.eq_of_toNat_eq h)
          omega
        refine cc_v2_filter_wp Γ F hF hDec hMarkAdd hAddBin hok1 hsz3 href hng hsz hhdr
          (by dsimp only [h1]; exact hdrop_lt) hdrop_mem hunass_eq hno_pos hunass3 hent_drop ?_ hQ
        unfold CcMem
        rw [← ArrSet.congr_hdr (show hf.CfgEq h1 from rfl),
            ← hF hp hf h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
        fperm

/-! ## 5. Non-False Scan Loop & Main Framed / Unframed Proofs -/

private noncomputable def ccNonFalseLitStepAst (lmPtr : BitVec 64)
    (nf unit i l_i : Val i32) (ldv : Val i8) (Ln_k : Cont [i32, i32, i32]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun pn =>
    ccQA32 (Arg.var i) (Arg.imm 1) fun p31 =>
    Expr.jump Ln_k (Arg.var pn.1, Arg.var pn.2.1, Arg.var p31.1, ())) Blocks.nil) fun Jn =>
  ccQTr (Arg.imm 0) fun p32 => ccQL (OpCode.sext 8 32) (Arg.var ldv, ()) fun p33 =>
  ccQL (OpCode.sext 8 32) (Arg.var p32.1, ()) fun p34 =>
  ccQC32 .eq (Arg.var p33.1) (Arg.var p34.1) fun p35 => Expr.jnz (Arg.var p35.1)
    (ccQZ32 (Arg.var l_i) fun p36 => ccQA64 (Arg.var lmPtr) (Arg.var p36.1) fun p37 =>
    ccQTr (Arg.imm 1) fun p38 => Expr.store (Arg.var p38.1) (Arg.var p37.1)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pu =>
        ccQA32 (Arg.var nf) (Arg.imm 1) fun p39 =>
        Expr.jump Jn.1 (Arg.var p39.1, Arg.var pu.1, ())) Blocks.nil) fun Ju =>
      ccQC32 .eq (Arg.var nf) (Arg.imm 0) fun p40 =>
      Expr.jnz (Arg.var p40.1) (Expr.jump Ju.1 (Arg.var l_i, ()))
        (ccQX32 (Arg.var unit) (Arg.var l_i) fun p41 => Expr.jump Ju.1 (Arg.var p41.1, ()))))
    (Expr.jump Jn.1 (Arg.var nf, Arg.var unit, ()))

private noncomputable def ccNonFalseBodyAst (hp arPtr lmPtr valsPtr : BitVec 64)
    (cref hdr sz : Val i32) (Brk : Cont [.bool, i32, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32, i32]]) (fun Ln => Blocks.cons (fun p17 =>
    ccQC32 .ult (Arg.var p17.2.2.1) (Arg.var sz) fun p18 => Expr.jnz (Arg.var p18.1)
      (ccQZ32 (Arg.var cref) fun p19 => ccQA64 (Arg.var p19.1) (Arg.imm 3) fun p20 =>
      ccQZ32 (Arg.var p17.2.2.1) fun p21 => ccQA64 (Arg.var p20.1) (Arg.var p21.1) fun p22 =>
      ccQM64 (Arg.var p22.1) (Arg.imm 4) fun p23 =>
      ccQA64 (Arg.var arPtr) (Arg.var p23.1) fun p24 => Expr.load i32 (Arg.var p24.1) fun ld7 =>
      ccQZ32 (Arg.var ld7) fun p25 => ccQA64 (Arg.var valsPtr) (Arg.var p25.1) fun p26 =>
      Expr.load i8 (Arg.var p26.1) fun ld8 => ccQTr (Arg.imm 0) fun p27 =>
      ccQL (OpCode.sext 8 32) (Arg.var ld8, ()) fun p28 =>
      ccQL (OpCode.sext 8 32) (Arg.var p27.1, ()) fun p29 =>
      ccQC32 .sgt (Arg.var p28.1) (Arg.var p29.1) fun p30 => Expr.jnz (Arg.var p30.1)
        (ccRetireGarbAst hp arPtr cref hdr sz
          (Expr.jump Brk (Arg.imm true, Arg.var p17.1, Arg.var p17.2.1, Arg.var p17.2.2.1, ())))
        (ccNonFalseLitStepAst lmPtr p17.1 p17.2.1 p17.2.2.1 ld7 ld8 Ln.1))
      (Expr.jump Brk (Arg.imm false, Arg.var p17.1, Arg.var p17.2.1, Arg.var p17.2.2.1, ())))
    Blocks.nil) fun Ln => Expr.jump Ln.1 (Arg.imm 0, Arg.imm 4294967295, Arg.imm 0, ())

private theorem cc_non_false_step {ar : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {cref sz i nf : BitVec 32} {unass : List Nat} {unit l : BitVec 32}
    {hbd_ar : cref.toNat + 3 + sz.toNat ≤ ar.length} {hi_lt : i.toNat < sz.toNat}
    (hsz : arenaClauseSize ar cref.toNat = sz.toNat)
    (hget : (arenaClauseLits ar cref.toNat)[i.toNat]'(by
      rw [arenaClauseLits_length (by rw [hsz]; exact hbd_ar), hsz]; exact hi_lt) = l.toNat)
    (hunass : unass = ((arenaClauseLits ar cref.toNat).take i.toNat).filter
      (fun x => vals[x]?.getD 0#8 == 0#8))
    (hunass_len : unass.length = nf.toNat)
    (hnf1 : nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u)
    (hlm_sub : ∀ x < lm.length, lm[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
    (hz : (vals[l.toNat]?.getD 0#8 == 0#8) = true) :
    let unass' := unass ++ [l.toNat]
    let unit' := if nf = 0#32 then l else unit ^^^ l
    let nf' := nf + 1#32
    let lm' := lm.set l.toNat 1#8
    unass' = ((arenaClauseLits ar cref.toNat).take (i.toNat + 1)).filter
      (fun x => vals[x]?.getD 0#8 == 0#8) ∧
    (nf' = 1#32 → ∃ u, unass' = [u] ∧ unit' = BitVec.ofNat 32 u) ∧
    (nf' = 2#32 → ∃ a b, unass' = [a, b] ∧
      unit' = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b) ∧
    (∀ x < lm'.length, lm'[x]?.getD 0#8 ≠ 0#8 → x ∈ unass') := by
  intro unass' unit' nf' lm'
  have hi_cl : i.toNat < (arenaClauseLits ar cref.toNat).length := by
    rw [arenaClauseLits_length (by rw [hsz]; exact hbd_ar), hsz]; exact hi_lt
  have hun' : unass' = ((arenaClauseLits ar cref.toNat).take (i.toNat + 1)).filter
      (fun x => vals[x]?.getD 0#8 == 0#8) := by
    dsimp only [unass']
    rw [List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append, hunass]
    simp [hz]
  refine ⟨hun', ?_, ?_, ?_⟩
  · intro hnf1'
    have hnf0 : nf = 0#32 := by dsimp only [nf'] at hnf1'; bv_alg
    have hlen0 : unass.length = 0 := by rw [hunass_len, hnf0]; rfl
    rw [List.length_eq_zero_iff] at hlen0
    refine ⟨l.toNat, by simp [unass', hlen0], ?_⟩
    simp [unit', hnf0, BitVec.ofNat_toNat]
  · intro hnf2'
    have hnf1_eq : nf = 1#32 := by dsimp only [nf'] at hnf2'; bv_alg
    obtain ⟨u, hu_eq, hunit_u⟩ := hnf1 hnf1_eq
    have hne0 : nf ≠ 0#32 := by rw [hnf1_eq]; decide
    refine ⟨u, l.toNat, by simp [unass', hu_eq], ?_⟩
    simp [unit', hne0, hunit_u, BitVec.ofNat_toNat]
  · intro x hx hnz
    rw [List.length_set] at hx
    by_cases hxl : x = l.toNat
    · subst hxl; dsimp only [unass']; simp
    · dsimp only [lm'] at hnz
      rw [List.getElem?_set_ne (by omega)] at hnz
      exact List.mem_append_left _ (hlm_sub x hx hnz)

private theorem cc_sat_retire_wp_clean (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {cont : Expr Val Cont [Ty.bool]}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    {lm : List (BitVec 8)} (hlm_l : lm.length = 2 * h.max_vars.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h { vs with lit_mark := lm } R m)
    (hK : ∀ h' vs' m',
      vs'.arena = vs.arena.set cref.toNat (hdr ||| 0x00080000#32) →
      vs'.lit_mark = lm →
      CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccRetireGarbAst hp h0.arena cref hdr sz cont) m := by
  -- Use `hok` with remaining non-`LitMarksClear` hypotheses directly through
  -- `mark_removed_clause`, `dec_clause_count`, and the `PH_GARB` store.
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hcfg : h0.CfgEq h := hfr.hdr.cfg
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwf := hw.arena.refs_wf cref.toNat href
  have hal : h.arena_len.toNat ≤ vs.arena.length := by have := hb.arena_len_le; omega
  have hcr_lt : cref.toNat < vs.arena.length := by omega
  let vs_lm := { vs with lit_mark := lm }
  have hm_carv := cc_carve_sub ccMarkRemArrs_sub ccMarkRemArrs_nodup hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm_carv
  refine wp_call_of_spec _ _ (hMarkRem (hp, cref, ()) m _ X ?_)
  refine ⟨h, vs.arena, vs.values, vs.flags,
    ArrSet h (checkClauseArrs.filter (· ∉ [.arena, .values, .flags])) vs_lm ⋆ R,
    hb.max_vars_lt, hb.arena_cap_lt, hb.cur_vars_le, hb.arena_len_le, har_len,
    hvals_len, hfl_len, by omega, fun _ => by
      unfold arenaClauseSize at hwf; exact Nat.le_trans hwf.2.2.1 hwf.2.2.2.1,
    by fperm, fun fl1 m1 hfl1_len _ hm1 => ?_⟩
  have hfl1 : fl1.length = h.max_vars.toNat := hfl1_len.trans hfl_len
  let vs1 := { vs_lm with flags := fl1 }
  have hm1_u : CcMem F hp h vs1 R m1 := cc_uncarve_sub ccMarkRemArrs_sub ccMarkRemArrs_nodup rfl
    (vs := vs_lm) (vs' := vs1)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) (by
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs1]; fperm)
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m1 _ X ⟨h, ArrSet h checkClauseArrs vs1 ⋆ R,
    by unfold CcMem at hm1_u; fperm, fun m2 hm2 => ?_⟩)
  let hd := decClauseCountHdr h hdr
  have hcfg_d : h.CfgEq hd := by
    unfold hd decClauseCountHdr
    split <;> (try split) <;> (try split) <;> rfl
  have hm2_u : CcMem F hp hd vs1 R m2 := by unfold CcMem; rw [← ArrSet.congr_hdr hcfg_d]; fperm
  have hok_dummy1 : CcStateOk F0 F_cur h0 refs0 gu23 h { vs with flags := fl1 } :=
    cc_set_flags_ok hok hfl1
  have hok_dummy2 := cc_dec_count_ok hdr hok_dummy1
  have hok2 : CcNoLmOk F0 F_cur h0 refs0 gu23 hd vs1 := by
    obtain ⟨hf2, hb2, hln2, hw2, _, hnd2, hrfs2, hgu23'⟩ := hok_dummy2
    refine ⟨hf2, hb2, fun a ha => ?_, ?_, hnd2, hrfs2, hgu23'⟩
    · cases a with
      | lit_mark =>
        have hmv2 : hd.max_vars = h.max_vars := by
          unfold hd decClauseCountHdr
          split <;> (try split) <;> (try split) <;> rfl
        change vs1.lit_mark.length = expectedArrLen hd .lit_mark
        dsimp only [vs1, vs_lm, expectedArrLen]; rw [hmv2]; exact hlm_l
      | _ => exact hln2 _ ha
    · exact coreWitnessInv_congr hw2 rfl rfl rfl rfl rfl rfl hw2.inconsistent_sound
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have href2 : cref.toNat ∈ arenaClauseRefs vs1.arena hd.arena_len.toNat := by
    rw [hok2.2.2.2.2.2.1, ← hok.2.2.2.2.2.2.1]; exact href
  exact cc_garb_store_nolm_wp Γ F hF hok2 href2 hhdr hm2_u fun h3 vs3 m3 _ hvs3 hok3 hm3 =>
    hK h3 vs3 m3 (by rw [hvs3]) (by rw [hvs3]) hok3 hm3

private theorem cc_lm_clear_core_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {arPtr lmPtr : BitVec 64} {mv : Nat} {ar : List (BitVec 32)} {lm0 : List (BitVec 8)}
    {R_sub : Mem 64 → Prop} {cref sz : BitVec 32} {m : Mem 64}
    {cont : Expr Val Cont [Ty.bool]}
    (har_lt : ar.length < 2 * 2 ^ 28) (hlm_lt : lm0.length < 4 * 2 ^ 28)
    (hlm_len : lm0.length = 2 * mv)
    (hsz_lt : cref.toNat + 3 + sz.toNat ≤ ar.length)
    (hlit_lt : ∀ idx < sz.toNat, (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * mv)
    (hlm_sub : ∀ x < 2 * mv, lm0[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
    (hm : (array (t := i32) arPtr ar ⋆ array (t := i8) lmPtr lm0 ⋆ R_sub) m)
    (hK : ∀ lm' m', lm'.length = 2 * mv → LitMarksClear mv lm' →
      (array (t := i32) arPtr ar ⋆ array (t := i8) lmPtr lm' ⋆ R_sub) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (ccLmClearAst arPtr lmPtr cref sz cont) m := by
  have _ := har_lt; have _ := hlm_lt
  unfold ccLmClearAst
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (fun (iu, lmu) mu => lmu.length = 2 * mv ∧ iu.toNat ≤ sz.toNat ∧
      (∀ x < 2 * mv, lmu[x]?.getD 0#8 ≠ 0#8 →
        ∃ idx, iu.toNat ≤ idx ∧ idx < sz.toNat ∧
          (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x) ∧
      (array (t := i32) arPtr ar ⋆ array (t := i8) lmPtr lmu ⋆ R_sub) mu) ?_ ?_
  · intro _ hLu
    sym => fsteps_nogrp; ftactic =>
      exact hLu (0#32, lm0) m ⟨hlm_len, Nat.zero_le _, fun x hx hnz => by
        obtain ⟨idx, hlt, heq⟩ := hlm_sub x hx hnz
        exact ⟨idx, Nat.zero_le _, hlt, heq⟩, hm⟩
  · rintro _ ⟨iu, lmu⟩ mu ⟨hlmu, hiu_le, hrem_lm, hmu⟩ hLu
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiu_lt : iu.toNat < sz.toNat := by assumption
          have hcri : cref.toNat + iu.toNat + 3 < ar.length := by omega
          have hi_lt := hlit_lt iu.toNat hiu_lt
          rw [show cref.toNat + 3 + iu.toNat = cref.toNat + iu.toNat + 3 by omega,
            List.getElem?_eq_getElem hcri, Option.getD_some] at hi_lt
          have hli_lm : (ar[cref.toNat + iu.toNat + 3]'hcri).toNat < lmu.length := by omega
          have hiu1 := cc_add1_bv32 (i := iu) (by omega)
          have hrem' : ∀ x < 2 * mv,
              (lmu.set (ar[cref.toNat + iu.toNat + 3]'hcri).toNat 0#8)[x]?.getD 0#8 ≠ 0#8 →
                ∃ idx, (iu + 1#32).toNat ≤ idx ∧ idx < sz.toNat ∧
                  (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x := by
            intro x hx hnz
            by_cases heq : x = (ar[cref.toNat + iu.toNat + 3]'hcri).toNat
            · subst heq; rw [List.getElem?_set_self hli_lm, Option.getD_some] at hnz
              exact absurd rfl hnz
            · rw [List.getElem?_set_ne (by omega)] at hnz
              obtain ⟨idx, hge, hlt, hx_eq⟩ := hrem_lm x hx hnz
              refine ⟨idx, ?_, hlt, hx_eq⟩
              rcases Nat.eq_or_lt_of_le hge with rfl | hgt
              · rw [show cref.toNat + 3 + iu.toNat = cref.toNat + iu.toNat + 3 by omega,
                  List.getElem?_eq_getElem hcri, Option.getD_some] at hx_eq
                exact absurd hx_eq.symm heq
              · rw [hiu1]; omega
          sym => fsteps_nogrp; ftactic =>
            exact hLu (iu + 1#32, lmu.set (ar[cref.toNat + iu.toNat + 3]'hcri).toNat 0#8) _
              (by dsimp only; omega)
              ⟨by simp [hlmu], by omega, hrem', by rename_i hm_s; fold_pk at hm_s; fperm! hm_s⟩
      · ftactic =>
          have hlm_clr : LitMarksClear mv lmu :=
            fun x hx => Classical.byContradiction fun hnz => by
              obtain ⟨idx, hge, hlt, _⟩ := hrem_lm x hx hnz; omega
          exact hK lmu mu hlmu hlm_clr hmu

private theorem cc_lm_clear_garb_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {R : Mem 64 → Prop} {cref sz : BitVec 32} {m : Mem 64} {cont : Expr Val Cont [Ty.bool]}
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (hsz_lt : cref.toNat + 3 + sz.toNat ≤ vs.arena.length)
    (hlit_lt : ∀ idx < sz.toNat,
      (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm_sub : ∀ x < 2 * h.max_vars.toNat, vs.lit_mark[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ lm' m', lm'.length = 2 * h.max_vars.toNat →
      LitMarksClear h.max_vars.toNat lm' →
      CcMem F hp h { vs with lit_mark := lm' } R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccLmClearAst h0.arena h0.lit_mark cref sz cont) m := by
  have hfr := hok.1.hdr.cfg; have hb := hok.2.1; have hlen := hok.2.2.1
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hm_c := ccBodyMem_to_B (cc_carve_body hfr hm)
  refine cc_lm_clear_core_wp (ar := vs.arena) (lm0 := vs.lit_mark)
    (R_sub := array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ CcLoopBox F hp h0 h vs.watch_vec vs R)
    (by omega) (by omega) hlm_len hsz_lt
    (fun idx hidx => by have := hb.cur_vars_le; have := hlit_lt idx hidx; omega)
    hlm_sub (by dsimp only [CcBodyMemB, CcLoopBox] at hm_c ⊢; fperm hm_c)
    fun lm' m' hlm' hlm_clr hm' =>
      hK lm' m' hlm' hlm_clr (cc_uncarve_body_mod (vs := vs) (vs' := { vs with lit_mark := lm' })
        hfr (fun a ha' => by cases a <;> first | rfl | exact absurd (by decide) ha')
        (ccBodyMem_of_B (vsR := vs) (by dsimp only [CcBodyMemB]; fperm hm')))

private theorem cc_non_false_lit_step_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {lmPtr : BitVec 64} {nf unit i l_i : BitVec 32} {ldv : BitVec 8}
    {lm : List (BitVec 8)} {R_nf : Mem 64 → Prop} {mi : Mem 64}
    {Ln_k : Cont [i32, i32, i32]}
    (hli_lm : l_i.toNat < lm.length) (hlm_lt : lm.length < 4 * 2 ^ 28)
    (hmi : (array (t := i8) lmPtr lm ⋆ R_nf) mi)
    (hZero : ldv = 0#8 → ∀ mj,
      (array (t := i8) lmPtr (lm.set l_i.toNat 1#8) ⋆ R_nf) mj →
      Ln_k (nf + 1#32, if nf = 0#32 then l_i else unit ^^^ l_i, i + 1#32, ()) mj)
    (hNonZero : ldv ≠ 0#8 → Ln_k (nf, unit, i + 1#32, ()) mi) :
    wp Γ Q X (ccNonFalseLitStepAst lmPtr nf unit i l_i ldv Ln_k) mi := by
  have _ := hlm_lt
  unfold ccNonFalseLitStepAst
  refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2, ()))
    (fun (nf', unit') mj => Ln_k (nf', unit', i + 1#32, ()) mj)
    (fun _ ⟨nf', unit'⟩ mj hpost => by
      rw [Blocks.get_here]; dsimp only
      sym => fsteps_nogrp; ftactic => exact hpost) ?_
  intro _ hJn
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hm_s; fold_pk at hm_s
        have hz0 : ldv = 0#8 := Common.bv8_sext32_eq0_of_eq0 (by assumption)
        refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
          (fun u' mj => u' = (if nf = 0#32 then l_i else unit ^^^ l_i) ∧
            (array (t := i8) lmPtr (lm.set l_i.toNat 1#8) ⋆ R_nf) mj)
          (fun _ u' mj ⟨hu, hmj⟩ => by
            subst hu; rw [Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
              exact hJn (nf + 1#32, if nf = 0#32 then l_i else unit ^^^ l_i) mj
                (hZero hz0 mj hmj)) ?_
        intro _ hJu
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hnf0 : nf = 0#32 := by assumption
              exact ⟨by simp [hnf0], fperm% hm_s⟩
          · ftactic =>
              have hnf_ne0 : nf ≠ 0#32 := by assumption
              exact ⟨by simp [hnf_ne0], fperm% hm_s⟩
    · ftactic =>
        have hnz : ldv.signExtend 32 ≠ 0#32 := by assumption
        exact hJn (nf, unit) mi (hNonZero fun h0 => hnz (by rw [h0]; decide))

private theorem cc_non_false_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
      {cref hdr sz : BitVec 32}
    {m : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {Brk : Cont [.bool, i32, i32, i32]}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (_hsz3 : 3 ≤ sz.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz : arenaClauseSize vs.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat) (hm : CcMem F hp h vs R m)
    (hBrk : ∀ (sat : Bool) (nf unit i_end : BitVec 32) (unass : List Nat)
      (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' →
      cref.toNat + 3 + sz.toNat ≤ vs'.arena.length →
      (∀ idx < sz.toNat,
        (vs'.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat) →
      (∀ x < 2 * h'.max_vars.toNat, vs'.lit_mark[x]?.getD 0#8 ≠ 0#8 →
        ∃ idx < sz.toNat, (vs'.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x) →
      (sat = false →
        h' = h ∧ vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
        vs'.lit_mark.length = 2 * h.max_vars.toNat ∧
        (∀ x < 2 * h.max_vars.toNat, vs'.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass) ∧
        unass.length = nf.toNat ∧
        unass = (arenaClauseLits vs.arena cref.toNat).filter
          (fun l => vs.values[l]?.getD 0#8 == 0#8) ∧
        (∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 ≠ 1#8) ∧
        (nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) ∧
        (nf = 2#32 → ∃ a b, unass = [a, b] ∧
          unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)) →
      CcMem F hp h' vs' R m' → Brk (sat, nf, unit, i_end, ()) m') :
    wp Γ Q X (ccNonFalseBodyAst hp h0.arena h0.lit_mark h0.values cref hdr sz Brk) m := by
  have hfr := hok.1; have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq h := hfr.hdr.cfg
  have hac_lt := hb.arena_cap_lt; have hmv_lt := hb.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by have := hb.arena_len_le; omega
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  have hcl_len : (arenaClauseLits vs.arena cref.toNat).length = sz.toNat := by
    rw [arenaClauseLits_length (by omega), hsz]
  have hsz_ar : cref.toNat + 3 + sz.toNat ≤ vs.arena.length := by rw [← hsz]; omega
  have hlits_idx : ∀ idx < sz.toNat,
      (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
    intro idx hidx
    obtain ⟨_, hcri, _, hmem, hlt⟩ := cc_lit_at hal hw.arena href hng hsz hidx
    rw [show cref.toNat + 3 + idx = cref.toNat + idx + 3 by omega,
      List.getElem?_eq_getElem hcri, Option.getD_some]
    exact hlt
  let R_nfl : Mem 64 → Prop :=
    array (t := i32) h0.flags vs.flags ⋆ array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
      CcLoopBox F hp h0 h vs.watch_vec vs R
  let LpSt := BitVec 32 × BitVec 32 × BitVec 32 × List Nat × List (BitVec 8)
  let LpInv : LpSt → Mem 64 → Prop := fun (nf, unit, i, unass, lm) mi =>
    i.toNat ≤ sz.toNat ∧ unass.length = nf.toNat ∧ lm.length = 2 * h.max_vars.toNat ∧
    unass = ((arenaClauseLits vs.arena cref.toNat).take i.toNat).filter
      (fun l => vs.values[l]?.getD 0#8 == 0#8) ∧
    (∀ l ∈ (arenaClauseLits vs.arena cref.toNat).take i.toNat, vs.values[l]?.getD 0#8 ≠ 1#8) ∧
    (∀ x < 2 * h.max_vars.toNat, lm[x]?.getD 0#8 ≠ 0#8 → x ∈ unass) ∧
    (nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) ∧
    (nf = 2#32 → ∃ a b, unass = [a, b] ∧ unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b) ∧
    (array (t := i32) h0.arena vs.arena ⋆ array (t := i8) h0.values vs.values ⋆
      array (t := i8) h0.lit_mark lm ⋆ R_nfl) mi
  unfold ccNonFalseBodyAst
  refine wp_while_state (ts := [i32, i32, i32]) (α := LpSt)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => sz.toNat - s.2.2.1.toNat) LpInv ?_ ?_
  · intro _ hLn
    have hm_init := ccBodyMem_to_B (cc_carve_body hcfg hm)
    sym => fsteps_nogrp; ftactic =>
      refine hLn (0#32, 0xFFFFFFFF#32, 0#32, [], vs.lit_mark) m
        ⟨Nat.zero_le _, rfl, hlm_len, by simp, fun _ hl => by simp at hl,
         fun x hx hnz => absurd (hok.2.2.2.2.1 x hx) hnz,
         fun h => absurd h (by decide), fun h => absurd h (by decide),
         by dsimp only [R_nfl]; fperm hm_init⟩
  · rintro Ln_k ⟨nf, unit, i, unass, lm⟩ mi
      ⟨hi_le, hun_len, hlm_l, hun_eq, hno_pos, hlm_sub, hnf1, hnf2, hmi⟩ hLn
    rw [Blocks.get_here]; dsimp only
    have hnf_le_i : nf.toNat ≤ i.toNat := by
      have := List.length_filter_le (fun l => vs.values[l]?.getD 0#8 == 0#8)
        ((arenaClauseLits vs.arena cref.toNat).take i.toNat)
      rw [← hun_eq, hun_len] at this; rw [List.length_take] at this; omega
    have hlm_idx_f : ∀ x < 2 * h.max_vars.toNat, lm[x]?.getD 0#8 ≠ 0#8 →
        ∃ idx < sz.toNat, (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x := by
      intro x hx hnz
      have hx_u := hlm_sub x hx hnz
      rw [hun_eq] at hx_u
      have hx_c := List.mem_of_mem_take (List.mem_filter.mp hx_u).1
      rw [arenaClauseLits_mem_iff (by rw [hsz]; exact hsz_ar)] at hx_c
      obtain ⟨idx, hidx, heq⟩ := hx_c
      exact ⟨idx, by rw [← hsz]; exact hidx, heq⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < sz.toNat := by assumption
          obtain ⟨hbd_ar, hcri, hli_get, _, hli_lt⟩ :=
            cc_lit_at hal hw.arena href hng hsz hi_lt
          let l_i := vs.arena[cref.toNat + i.toNat + 3]'hcri
          have hli_v : l_i.toNat < vs.values.length := by
            dsimp only [l_i]; have := hb.cur_vars_le; omega
          have hli_lm : l_i.toNat < lm.length := by dsimp only [l_i]; have := hb.cur_vars_le; omega
          have hi1 := cc_add1_bv32 (i := i) (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hmi_b : CcBodyMemB F hp h0 h vs.arena vs.flags vs.watch_vec vs.tmp_lits
                    vs.values lm vs R mi := by
                  dsimp only [CcBodyMemB]; dsimp only [R_nfl] at hmi; fperm hmi
                have hm_u : CcMem F hp h { vs with lit_mark := lm } R mi :=
                  cc_uncarve_body_mod hcfg
                    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
                    (ccBodyMem_of_B hmi_b)
                refine cc_sat_retire_wp_clean Γ F hF hMarkRem hDec hok hlm_l href hhdr hm_u
                  fun h' vs' m' har_s hlm_s hok' hm' => ?_
                have hcv_eq : h'.cur_vars = h.cur_vars :=
                  hok'.1.hdr.cur_vars.trans hok.1.hdr.cur_vars.symm
                have hmv_eq : h'.max_vars = h.max_vars :=
                  (congrArg FullHdrCfg.max_vars hok'.1.hdr.cfg).trans
                    (congrArg FullHdrCfg.max_vars hcfg).symm
                refine hBrk true nf unit i unass h' vs' m' hok' (by rw [har_s]; simp [hsz_ar])
                  (fun idx hidx => by
                    rw [hcv_eq, har_s, List.getElem?_set_ne (by omega)]
                    exact hlits_idx idx hidx)
                  (fun x hx hnz => by
                    rw [hmv_eq] at hx; rw [hlm_s] at hnz; rw [har_s]
                    obtain ⟨idx, hidx, heq⟩ := hlm_idx_f x hx hnz
                    exact ⟨idx, hidx, by rw [List.getElem?_set_ne (by omega)]; exact heq⟩)
                  (fun h => by cases h) hm'
            · ftactic =>
                have hli_ne1 : vs.values[l_i.toNat]?.getD 0#8 ≠ 1#8 := by
                  intro h1
                  rw [List.getElem?_eq_getElem hli_v, Option.getD_some] at h1
                  have hff : (0#32 : BitVec 32).slt
                      ((vs.values[l_i.toNat]'hli_v).signExtend 32) = false := by assumption
                  rw [h1] at hff; cases hff
                have hno_pos' : ∀ l ∈ (arenaClauseLits vs.arena cref.toNat).take (i.toNat + 1),
                    vs.values[l]?.getD 0#8 ≠ 1#8 := by
                  have hi_cl : i.toNat < (arenaClauseLits vs.arena cref.toNat).length := by
                    rw [hcl_len]; exact hi_lt
                  intro l hl
                  rw [List.take_succ_eq_append_getElem hi_cl, hli_get] at hl
                  rcases List.mem_append.mp hl with h1 | h2
                  · exact hno_pos l h1
                  · rw [List.mem_singleton] at h2; subst h2; exact hli_ne1
                have hnf1_32 := cc_add1_bv32 (i := nf) (by omega)
                exact cc_non_false_lit_step_wp (lm := lm)
                  (R_nf := array (t := i32) h0.arena vs.arena ⋆
                    array (t := i8) h0.values vs.values ⋆ R_nfl)
                  hli_lm (by omega) (fperm% hmi)
                  (fun hz0 mj hmj => by
                    have hzt : (vs.values[l_i.toNat]?.getD 0#8 == 0#8) = true := by
                      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]
                      dsimp only [l_i]; rw [hz0]; rfl
                    have hst := cc_non_false_step (hbd_ar := hsz_ar) (hi_lt := hi_lt)
                      hsz hli_get hun_eq hun_len hnf1 (fun x hx => hlm_sub x (by omega)) hzt
                    exact hLn (nf + 1#32, _, i + 1#32, unass ++ [l_i.toNat],
                      lm.set l_i.toNat 1#8) mj (by dsimp only; omega)
                      ⟨by omega, by simp [hun_len, hnf1_32], by simp [hlm_l],
                       by rw [hi1]; exact hst.1, by rw [hi1]; exact hno_pos',
                       fun x hx => hst.2.2.2 x (by simp [hlm_l]; exact hx),
                       hst.2.1, hst.2.2.1, fperm% hmj⟩)
                  (fun hnz0 => by
                    have hzf : (vs.values[l_i.toNat]?.getD 0#8 == 0#8) = false := by
                      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]
                      exact beq_false_of_ne hnz0
                    have hun_sk : unass = ((arenaClauseLits vs.arena cref.toNat).take
                        (i.toNat + 1)).filter (fun l => vs.values[l]?.getD 0#8 == 0#8) := by
                      have hi_cl : i.toNat < (arenaClauseLits vs.arena cref.toNat).length := by
                        rw [hcl_len]; exact hi_lt
                      rw [List.take_succ_eq_append_getElem hi_cl, hli_get, List.filter_append,
                        ← hun_eq, List.filter_cons]
                      dsimp only [l_i] at hzf; rw [hzf]; simp
                    exact hLn (nf, unit, i + 1#32, unass, lm) mi (by dsimp only; omega)
                      ⟨by omega, hun_len, hlm_l, by rw [hi1]; exact hun_sk,
                       by rw [hi1]; exact hno_pos', hlm_sub, hnf1, hnf2, hmi⟩)
      · ftactic =>
          have hi_eq : i.toNat = sz.toNat := by omega
          have hun_fin : unass = (arenaClauseLits vs.arena cref.toNat).filter
              (fun l => vs.values[l]?.getD 0#8 == 0#8) := by
            rw [hi_eq, ← hcl_len, List.take_length] at hun_eq; exact hun_eq
          have hnp_fin : ∀ l ∈ arenaClauseLits vs.arena cref.toNat,
              vs.values[l]?.getD 0#8 ≠ 1#8 := by
            rw [hi_eq, ← hcl_len, List.take_length] at hno_pos; exact hno_pos
          let vs_fin := { vs with lit_mark := lm }
          have hok_fin : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs_fin := by
            obtain ⟨hf, hbd, hln, hwt, _, hndp, hrfs, hgu23'⟩ := hok
            refine ⟨hf, hbd, fun a ha => ?_, ?_, hndp, hrfs, hgu23'⟩
            · cases a <;> first | exact hlm_l | exact hln _ ha
            · exact coreWitnessInv_congr hwt rfl rfl rfl rfl rfl rfl hwt.inconsistent_sound
                rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hmi_b : CcBodyMemB F hp h0 h vs.arena vs.flags vs.watch_vec vs.tmp_lits
              vs.values lm vs R mi := by
            dsimp only [CcBodyMemB]; dsimp only [R_nfl] at hmi; fperm hmi
          have hm_fin := cc_uncarve_body_mod (vs := vs) (vs' := vs_fin) hcfg
            (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
            (ccBodyMem_of_B hmi_b)
          exact hBrk false nf unit i unass h vs_fin mi hok_fin hsz_ar hlits_idx hlm_idx_f
            (fun _ => ⟨rfl, rfl, rfl, hlm_l, hlm_sub, hun_len, hun_fin, hnp_fin, hnf1, hnf2⟩)
            hm_fin

private abbrev CcBrkSt : Type :=
  Bool × BitVec 32 × BitVec 32 × BitVec 32 × List Nat × FullHdr × ArrVals

private def ccBrkInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (refs0 : List Nat) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (cref sz0 : BitVec 32) (st : CcBrkSt) (mb : Mem 64) : Prop :=
  let (sat, nf, unit, _, unass, hb1, vsb) := st
  CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsb ∧
  cref.toNat + 3 + sz0.toNat ≤ vsb.arena.length ∧
  (∀ idx < sz0.toNat,
    (vsb.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * hb1.cur_vars.toNat) ∧
  (∀ x < 2 * hb1.max_vars.toNat, vsb.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ idx < sz0.toNat, (vsb.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x) ∧
  (sat = false →
    hb1 = h0 ∧ vsb.arena = vs0.arena ∧ vsb.values = vs0.values ∧
    vsb.lit_mark.length = 2 * h0.max_vars.toNat ∧
    (∀ x < 2 * h0.max_vars.toNat, vsb.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass) ∧
    unass.length = nf.toNat ∧
    unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8) ∧
    (∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8) ∧
    (nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) ∧
    (nf = 2#32 → ∃ a b, unass = [a, b] ∧
      unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)) ∧
  CcMem F hp hb1 vsb R mb

private theorem cc_nf_ge2_after_scan (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hb1 hf : FullHdr} {refs0 : List Nat} {vs0 vsb vsc vsf : ArrVals}
    {R : Mem 64 → Prop} {cref hdr0 sz0 nf unit drop_f : BitVec 32}
    {sub_b : Bool} {unass : List Nat} {mf : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (href0 : cref.toNat ∈ refs0)
    (hsz3_0 : 3 ≤ sz0.toNat) (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat)
    (_hhb_eq : hb1 = h0)
    (_hokc : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc)
    (har_c : vsc.arena = vsb.arena) (hval_c : vsc.values = vsb.values)
    (har_b : vsb.arena = vs0.arena) (hvals_b : vsb.values = vs0.values)
    (hun_len : unass.length = nf.toNat) (hnf_gt1 : ¬ nf.toNat ≤ 1)
    (hun_eq : unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8)
    (hnf2 : nf = 2#32 → ∃ a b, unass = [a, b] ∧
      unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hlmc_u : ∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
    (hsl : CcScanLoopOk F0 F_cur h0 refs0 vsc cref.toNat vsc.lit_mark hf vsf)
    (hdrop_s : sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((arenaClauseLits vsc.arena cref.toNat).filter (· != drop_f.toNat))) ∧
      drop_f.toNat < 2 * h0.cur_vars.toNat ∧
      vsc.lit_mark[drop_f.toNat]?.getD 0#8 ≠ 0#8)
    (hmf : CcMem F hp hf vsf R mf)
    (hQ' : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccLmClearAst h0.arena h0.lit_mark cref sz0
      (ccV2PostScanAst hp h0.arena h0.values h0.flags h0.tmp_lits
        cref hdr0 sz0 nf unit sub_b drop_f)) mf := by
  have href_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat := by
    rw [hsl.2.2.2.2.2.1]; exact href0
  have hsz_f : arenaClauseSize vsf.arena cref.toNat = sz0.toNat := by
    rw [hsl.2.2.2.2.2.2.2.2.2.2.1]; unfold arenaClauseSize
    rw [har_c, har_b]; exact hsz0
  have hng_f := hsl.2.2.2.2.2.2.2.2.2.1
  have hok_nolm : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hf vsf :=
    ⟨hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2.1, hsl.2.2.2.2.1, hsl.2.2.2.2.2.1,
     hsl.2.2.2.2.2.2.2.2.2.2.2.2.trans _hokc.2.2.2.2.2.2⟩
  have hlen_f : vsf.arena.length = hf.arena_cap.toNat := hsl.2.2.1 .arena (by decide)
  have hwf_f := hsl.2.2.2.1.arena.refs_wf cref.toNat href_f
  have hal_f : hf.arena_len.toNat ≤ vsf.arena.length := by have := hsl.2.1.arena_len_le; omega
  have hmv_f : hf.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsl.1.hdr.cfg
  refine cc_lm_clear_garb_wp hok_nolm (by rw [← hsz_f]; omega)
    (fun idx hidx => by
      obtain ⟨_, hcri, _, _, hlt⟩ := cc_lit_at hal_f hsl.2.2.2.1.arena href_f hng_f hsz_f hidx
      rw [show cref.toNat + 3 + idx = cref.toNat + idx + 3 by omega,
        List.getElem?_eq_getElem hcri, Option.getD_some]
      exact hlt)
    (fun x hx hnz => by
      rw [hsl.2.2.2.2.2.2.2.1] at hnz; rw [hmv_f] at hx
      have hx_c : x ∈ arenaClauseLits vsf.arena cref.toNat := by
        rw [hsl.2.2.2.2.2.2.2.2.2.2.2.1, har_c, har_b]
        have hx_u := hlmc_u x hx hnz
        rw [hun_eq] at hx_u; exact (List.mem_filter.mp hx_u).1
      rw [arenaClauseLits_mem_iff (by rw [hsz_f]; omega)] at hx_c
      rw [hsz_f] at hx_c; exact hx_c)
    hmf fun lm_clr m_clr hlm_clr_len hlm_clr hm_clr => ?_
  let vs_c := { vsf with lit_mark := lm_clr }
  have hok_c := cc_scan_loop_finish hsl hlm_clr_len hlm_clr
  rw [_hokc.2.2.2.2.2.2] at hok_c
  have hlits_eq : arenaClauseLits vs_c.arena cref.toNat =
      arenaClauseLits vs0.arena cref.toNat := by
    change arenaClauseLits vsf.arena cref.toNat = _
    rw [hsl.2.2.2.2.2.2.2.2.2.2.2.1, har_c, har_b]
  have hval_eq : vs_c.values = vs0.values := by
    change vsf.values = _; rw [hsl.2.2.2.2.2.2.1, hval_c, hvals_b]
  have hhdr_c : hdr0 = arenaHdr vs_c.arena cref.toNat := by
    change hdr0 = arenaHdr vsf.arena cref.toNat
    rw [hsl.2.2.2.2.2.2.2.2.1, har_c, har_b]; exact hhdr0
  refine cc_v2_post_scan_wp Γ F hF hMarkRem hDec hMarkAdd hUnit hFlush hAddBin
    hok_c hdm0 hsz3_0 href_f hng_f hsz_f hhdr_c (by omega) hun_len
    (by rw [hlits_eq, hval_eq]; exact hun_eq)
    (fun l hl => by rw [hlits_eq] at hl; rw [hval_eq]; exact hno_pos l hl)
    hnf2 (fun hs hd => by
      obtain ⟨he, hlt, hnz⟩ := hdrop_s hs hd
      have hmv_le : 2 * h0.cur_vars.toNat ≤ 2 * h0.max_vars.toNat := by
        have := hok0.2.1.cur_vars_le; omega
      refine ⟨by rw [hlits_eq]; rwa [har_c, har_b] at he,
        by rw [hsl.1.hdr.cur_vars]; exact hlt,
        hlmc_u drop_f.toNat (Nat.lt_of_lt_of_le hlt hmv_le) hnz⟩)
    hm_clr hQ'

private theorem cc_nf_ge2_wp (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hb1 : FullHdr} {refs0 : List Nat} {vs0 vsb vsc : ArrVals}
    {R : Mem 64 → Prop} {cref hdr0 sz0 nf unit : BitVec 32}
    {unass : List Nat} {mc : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (href0 : cref.toNat ∈ refs0)
    (hsz3_0 : 3 ≤ sz0.toNat) (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat)
    (hhb_eq : hb1 = h0)
    (hokc : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc)
    (har_c : vsc.arena = vsb.arena) (hval_c : vsc.values = vsb.values)
    (har_b : vsb.arena = vs0.arena) (hvals_b : vsb.values = vs0.values)
    (hun_len : unass.length = nf.toNat) (hnf_gt1 : ¬ nf.toNat ≤ 1)
    (hun_eq : unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8)
    (hnf2 : nf = 2#32 → ∃ a b, unass = [a, b] ∧
      unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hlmc_u : ∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
    (hmc : CcMem F hp (hb1.set_ant_sz (hb1.ant_sz + 1#64)) vsc R mc)
    (hQ' : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (Expr.group (sig := [[i32, .bool, i32]]) (fun _ =>
      Blocks.cons (fun p => ccLmClearAst h0.arena h0.lit_mark cref sz0
        (ccV2PostScanAst hp h0.arena h0.values h0.flags h0.tmp_lits
          cref hdr0 sz0 nf unit p.2.1 p.2.2.1)) Blocks.nil)
      (fun Js => ccScanLoopAst hp h0.arena h0.flags h0.values cref sz0 Js.1)) mc := by
  let h_a := hb1.set_ant_sz (hb1.ant_sz + 1#64)
  have hfr_a : ForwardDenseFrame h0 h_a :=
    hokc.1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hokc.1.cur_level_zero⟩
  have hb_a : DenseHdrBounds h_a := denseHdrBounds_set_ant_sz hokc.2.1 _
  have hlen_a : ArrLensOk h_a checkClauseArrs vsc := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := hb1) (h' := h_a) rfl]
    exact hokc.2.2.1 a ha
  have hw_a : CoreWitnessInv F0 F_cur h_a vsc :=
    coreWitnessInv_congr hokc.2.2.2.1 rfl rfl rfl rfl rfl rfl
      hokc.2.2.2.1.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine wp_join_state (ts := [i32, .bool, i32])
    (α := BitVec 32 × Bool × BitVec 32 × FullHdr × ArrVals)
    (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun (_, sub_b, drop_f, hf, vsf) mf =>
      CcScanLoopOk F0 F_cur h0 refs0 vsc cref.toNat vsc.lit_mark hf vsf ∧
      (sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((arenaClauseLits vsc.arena cref.toNat).filter
            (· != drop_f.toNat))) ∧
        drop_f.toNat < 2 * h0.cur_vars.toNat ∧
        vsc.lit_mark[drop_f.toNat]?.getD 0#8 ≠ 0#8) ∧
      CcMem F hp hf vsf R mf) ?_ ?_
  · rintro _ ⟨_, sub_b, drop_f, hf, vsf⟩ mf ⟨hsl, hdrop_s, hmf⟩
    rw [Blocks.get_here]; dsimp only
    exact cc_nf_ge2_after_scan Γ F hF hMarkRem hDec hMarkAdd hUnit hFlush hAddBin hok0 hdm0
      href0 hsz3_0 hhdr0 hsz0 hhb_eq hokc har_c hval_c har_b hvals_b hun_len hnf_gt1 hun_eq
      hno_pos hnf2 hlmc_u hsl hdrop_s hmf hQ'
  · intro _ hJs_s
    have href_a : cref.toNat ∈ arenaClauseRefs vsc.arena h_a.arena_len.toNat := by
      change cref.toNat ∈ arenaClauseRefs vsc.arena hb1.arena_len.toNat
      rw [hokc.2.2.2.2.2.1]; exact href0
    exact cc_scan_loop_wp Γ F hScan hfr_a hb_a hlen_a hw_a
      hokc.2.2.2.2.1 hokc.2.2.2.2.2.1 hdm0 hsz3_0 href_a
      (by unfold arenaClauseGarb arenaHdr; rw [har_c, har_b]; exact hng0)
      (by unfold arenaClauseSize; rw [har_c, har_b]; exact hsz0)
      (fun x hx hnz => by
        have hmv_a : h_a.max_vars = h0.max_vars := by dsimp only [h_a]; rw [hhb_eq]; rfl
        rw [hmv_a] at hx
        have hx_c := hlmc_u x hx hnz
        rw [hun_eq] at hx_c; rw [har_c, har_b]
        exact (List.mem_filter.mp hx_c).1)
      hmc fun i_f sub_b drop_f hf vsf mf hsl hdrop hm_s => by
        refine hJs_s (i_f, sub_b, drop_f, hf, vsf) mf ⟨hsl, ?_, hm_s⟩
        intro hs hd
        obtain ⟨he, hlt, hnz⟩ := hdrop hs hd
        rw [hfr_a.hdr.cur_vars] at hlt
        exact ⟨he, hlt, hnz⟩

private c0_subexpr_slice! ccBodySlice from kissat_forward_check_clause_body at []
  cut [brkGroupSub at [to_jnz, jnzF, to_jnz, jnzF, to_group]]

private c0_subexpr ccPostBrkAst from kissat_forward_check_clause_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_group, body]

private theorem cc_body_slice_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {hp : BitVec 64} {cref : BitVec 32} {h0 : FullHdr} {ar0 : List (BitVec 32)}
    {R_hdr0 : Mem 64 → Prop} {m0 : Mem 64}
    {brkGroupSub : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 → Val i32 →
      Expr Val Cont [Ty.bool]}
    (hac_lt : ar0.length < 2 * 2 ^ 28) (hcr2_ar : cref.toNat + 2 < ar0.length)
    (hm0 : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar0 ⋆ R_hdr0) m0)
    (_hret_true : Q (true, ()) m0)
    (hBrkGrp :
      let hdr0 := ar0[cref.toNat]'(by omega)
      let sz0 := ar0[cref.toNat + 2]'hcr2_ar
      (hdr0 &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32 → 3 ≤ sz0.toNat →
      wp Γ Q X (brkGroupSub h0.arena h0.lit_mark h0.values h0.flags h0.tmp_lits hdr0 sz0) m0) :
    wp Γ Q X (ccBodySlice hp cref brkGroupSub) m0 := by
  have _ := hac_lt; unfold ccBodySlice
  sym => fsteps_nogrp; ftactic => exact hBrkGrp (by assumption) (by bv_alg)

private theorem cc_post_brk_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {cref hdr0 sz0 : BitVec 32} {st : CcBrkSt} {mb : Mem 64}
    {Q : Post [Ty.bool]} {X : XPost}
    (hok0 : CcStateOk F0 F_cur h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs0.glue_used[23]? h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) (hsz3_0 : 3 ≤ sz0.toNat)
    (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat)
    (hinv_b : ccBrkInv F F0 F_cur hp h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs0 R cref sz0 st mb)
    (hQ' : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs0.glue_used[23]? h' vs' →
      (ok = false → F0.Unsat) → CcMem F hp h' vs' R m' → Q (ok, ()) m') :
    wp Γ Q X (ccPostBrkAst hp cref h0.arena h0.lit_mark h0.values h0.flags h0.tmp_lits hdr0 sz0
      st.1 st.2.1 st.2.2.1) mb := by
  rcases st with ⟨sat, nf, unit, _i_end, unass, hb1, vsb⟩
  obtain ⟨hokb, hsz_ar, hlits_idx, hlm_idx, hnsat, hmb⟩ := hinv_b
  have hb0 := hok0.2.1; have hw0 := hok0.2.2.2.1
  let refs0 := arenaClauseRefs vs0.arena h0.arena_len.toNat
  unfold ccPostBrkAst; dsimp only
  refine wp_join_state0 (α := ArrVals)
    (fun vsc mc =>
      CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc ∧
      ((sat = true ∨ nf.toNat ≤ 1) → LitMarksClear hb1.max_vars.toNat vsc.lit_mark) ∧
      vsc.arena = vsb.arena ∧ vsc.values = vsb.values ∧
      (sat = false →
        vsc.lit_mark.length = 2 * h0.max_vars.toNat ∧
        (∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)) ∧
      CcMem F hp hb1 vsc R mc) ?_ ?_
  · intro _ vsc mc ⟨hokc, hclr_c, har_c, hval_c, hlm_c, hmc⟩
    rw [Blocks.get_here]
    let R_hdr : Mem 64 → Prop := ArrSet hb1 checkClauseArrs vsc ⋆ F hp hb1 ⋆ R
    have hmc_box : (Eq (hb1.At hp) ⋆ R_hdr) mc := by
      dsimp only [R_hdr, CcMem] at hmc ⊢; simpa only [sep_assoc] using hmc
    clear hmc hmb
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsat_t : sat = true := by assumption
          exact hQ' true hb1 vsc mc (cc_nolm_to_ok hokc (hclr_c (Or.inl hsat_t)))
            (fun h => by cases h)
            (by dsimp only [R_hdr, CcMem] at hmc_box ⊢; simpa only [sep_assoc] using hmc_box)
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have hclr_t : nf.toNat ≤ 1 := by rw [‹nf = 0#32›]; decide
          obtain ⟨hhb_eq, har_b, hvals_b, _, _, hun_len, hun_eq, hno_pos, _, _⟩ := hnsat hsat_f
          have hnf0 : nf.toNat = 0 := by rw [‹nf = 0#32›]; rfl
          rw [hnf0, List.length_eq_zero_iff] at hun_len
          have hC_ent := hokc.2.2.2.1.arena.entails cref.toNat
            (by rw [hokc.2.2.2.2.2.1]; exact href0)
            (by unfold arenaClauseGarb arenaHdr at hng0 ⊢; rw [har_c, har_b]; exact hng0)
          have hfilt_nil : (arenaClauseLits vsc.arena cref.toNat).filter
              (fun l => vsc.values[l]?.getD 0#8 == 0#8) = [] := by
            rw [har_c, har_b, hval_c, hvals_b, ← hun_eq, hun_len]
          have hent_nil : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
            rw [← hfilt_nil]; refine cc_filter_false_entails hC_ent fun l hl hf => ?_
            rw [har_c, har_b] at hl; rw [hval_c, hvals_b] at hf
            exact cc_vals_eq0_false_sound
              (level0ValsSound_of_core hok0.2.2.2.1 hok0.1.cur_level_zero)
              (hw0.arena.lits_lt cref.toNat href0 hng0 l hl) (hno_pos l hl) hf
          obtain ⟨hok2, hf0_uns⟩ := cc_set_inc_unsat_ok
            (cc_nolm_to_ok hokc (hclr_c (Or.inr hclr_t))) (fwd_entails_empty_unsat hent_nil)
          let h2 := hb1.set_inconsistent 1#64
          refine hQ' false h2 vsc _ hok2 (fun _ => hf0_uns) ?_
          dsimp only [CcMem, R_hdr] at *
          rw [← ArrSet.congr_hdr (show hb1.CfgEq h2 from rfl),
              ← hF hp hb1 h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; fperm
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have hnf1_b : nf = 1#32 := by assumption
          have hclr_t : nf.toNat ≤ 1 := by rw [hnf1_b]; decide
          obtain ⟨hhb_eq, har_b, hvals_b, _, _, _, hun_eq, hno_pos, hnf1, _⟩ := hnsat hsat_f
          obtain ⟨u, hu_eq, hunit_eq⟩ := hnf1 hnf1_b
          have hC_ent := hokc.2.2.2.1.arena.entails cref.toNat
            (by rw [hokc.2.2.2.2.2.1]; exact href0)
            (by unfold arenaClauseGarb arenaHdr at hng0 ⊢; rw [har_c, har_b]; exact hng0)
          have hu_c : u ∈ arenaClauseLits vs0.arena cref.toNat := by
            have : u ∈ unass := by rw [hu_eq]; simp
            rw [hun_eq] at this; exact (List.mem_filter.mp this).1
          have hu_lt := hw0.arena.lits_lt cref.toNat href0 hng0 u hu_c
          have hunit_to : unit.toNat = u := by
            have := hb0.cur_vars_le; have := hb0.max_vars_lt; unfold dimacsBound at this
            rw [hunit_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hfilt_u : (arenaClauseLits vsc.arena cref.toNat).filter
              (fun l => vsc.values[l]?.getD 0#8 == 0#8) = [unit.toNat] := by
            rw [har_c, har_b, hval_c, hvals_b, ← hun_eq, hu_eq, hunit_to]
          have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [unit.toNat]) := by
            rw [← hfilt_u]; refine cc_filter_false_entails hC_ent fun l hl hf => ?_
            rw [har_c, har_b] at hl; rw [hval_c, hvals_b] at hf
            exact cc_vals_eq0_false_sound
              (level0ValsSound_of_core hok0.2.2.2.1 hok0.1.cur_level_zero)
              (hw0.arena.lits_lt cref.toNat href0 hng0 l hl) (hno_pos l hl) hf
          refine cc_retire_unit_wp Γ F hF hMarkRem hDec hUnit hFlush
            (cc_nolm_to_ok hokc (hclr_c (Or.inr hclr_t))) hdm0
            (by rw [hokc.2.2.2.2.2.1]; exact href0)
            (by unfold arenaHdr; rw [har_c, har_b]; exact hhdr0)
            (by rw [hhb_eq, hunit_to]; exact hu_lt) hent_u
            (by dsimp only [R_hdr, CcMem] at hmc_box ⊢; simpa only [sep_assoc] using hmc_box) hQ'
      · ftactic =>
          have hsat_f : sat = false := by assumption
          have hnf_gt1 : ¬ nf.toNat ≤ 1 := by
            have hne1 : nf ≠ 1#32 := by assumption
            have hne0 : nf ≠ 0#32 := by assumption
            have hn0 : nf.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
            have hn1 : nf.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
            omega
          obtain ⟨hhb_eq, har_b, hvals_b, _, _, hun_len, hun_eq, hno_pos, _, hnf2⟩ := hnsat hsat_f
          obtain ⟨_, hlmc_u⟩ := hlm_c hsat_f
          refine cc_nf_ge2_wp Γ F hF hScan hMarkRem hDec hMarkAdd hUnit hFlush hAddBin
            hok0 hdm0 href0 hsz3_0 hhdr0 hng0 hsz0 hhb_eq hokc har_c hval_c har_b
            hvals_b hun_len hnf_gt1 hun_eq hno_pos hnf2 hlmc_u ?_ hQ'
          let h_a := hb1.set_ant_sz (hb1.ant_sz + 1#64)
          dsimp only [CcMem, R_hdr] at *
          rw [← ArrSet.congr_hdr (show hb1.CfgEq h_a from rfl),
              ← hF hp hb1 h_a ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; fperm
  · intro _ hJs_cl
    refine wp_join_state0 (α := Unit)
      (fun _ mj => (sat = true ∨ nf.toNat ≤ 1) ∧ mj = mb) ?_ ?_
    · intro _ _ mj ⟨hcond, rfl⟩
      rw [Blocks.get_here]
      exact cc_lm_clear_garb_wp hokb hsz_ar hlits_idx hlm_idx hmb
        fun lm' m' hlm' hclr hm' =>
          hJs_cl { vsb with lit_mark := lm' } m'
            ⟨⟨hokb.1, hokb.2.1, fun a ha => by
                cases a <;> first | exact hlm' | exact hokb.2.2.1 _ ha,
              coreWitnessInv_congr hokb.2.2.2.1 rfl rfl rfl rfl rfl rfl
                hokb.2.2.2.1.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
              hokb.2.2.2.2.1, hokb.2.2.2.2.2.1, hokb.2.2.2.2.2.2⟩,
              fun _ => hclr, rfl, rfl, fun hsf => by
                rcases hcond with hst | _
                · cases hst.symm.trans hsf
                · obtain ⟨rfl, _⟩ := hnsat hsf
                  exact ⟨hlm', fun x hx hnz => absurd (hclr x hx) hnz⟩,
              hm'⟩
    · intro _ hJclr
      sym =>
        fsteps_nogrp
        · ftactic => exact hJclr () mb ⟨Or.inl (by assumption), rfl⟩
        · ftactic => exact hJclr () mb ⟨Or.inr (by assumption), rfl⟩
        · ftactic =>
            have hsat_f : sat = false := by cases sat <;> simp_all
            have hnf_gt1 : ¬ nf.toNat ≤ 1 := by assumption
            obtain ⟨rfl, _, _, hlm_blen, hlm_u, _⟩ := hnsat hsat_f
            exact hJs_cl vsb mb
              ⟨hokb, by rintro (hs | hn); cases hsat_f.symm.trans hs; omega,
                rfl, rfl, fun _ => ⟨hlm_blen, hlm_u⟩, hmb⟩

/-- Framed WP soundness proof for `kissat_forward_check_clause`. -/
private theorem kissat_forward_check_clause_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F)) :
    ∀ a m Q X, forwardCheckClauseSpecWith F a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨h0, F0, F_cur, vs0, R, hb0, hlen0, hw0, hlm0, hnd0, hl0, hdm0,
    href0, hm0, hQ⟩
  let refs0 := arenaClauseRefs vs0.arena h0.arena_len.toNat
  have hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0 :=
    ⟨ForwardDenseFrame.refl hl0, hb0, hlen0, hw0, hlm0, hnd0, rfl, rfl⟩
  have hQ' : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h' vs' → (ok = false → F0.Unsat) →
      CcMem F hp h' vs' R m' → Q (ok, ()) m' :=
    fun ok h' vs' m' ⟨hfr', hb', hlen', hw', hlm', hnd', hrefs', hgu23'⟩ huns' hm' =>
      hQ ok h' vs' m' hfr' hb' hlen' hw' hlm' hnd' hrefs' huns' hgu23' hm'
  have hac_lt := hb0.arena_cap_lt; unfold dimacsBound at hac_lt
  have har_len0 : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hwf0 := hw0.arena.refs_wf cref.toNat href0
  have hal0 : h0.arena_len.toNat ≤ vs0.arena.length := by have := hb0.arena_len_le; omega
  have hm0_b := cc_carve_body (h0 := h0) (h := h0) rfl hm0
  unfold Func.wp
  rw [ccBodySlice_eq hp cref]
  refine cc_body_slice_wp (ar0 := vs0.arena)
    (R_hdr0 := array (t := i32) h0.flags vs0.flags ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
      array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆ array (t := i8) h0.values vs0.values ⋆
      array (t := i8) h0.lit_mark vs0.lit_mark ⋆ ArrSet h0 ccBodyRest vs0 ⋆ F hp h0 ⋆ R)
    (by omega) (by omega)
    (by unfold CcBodyMem at hm0_b; fperm hm0_b)
    (hQ' true h0 vs0 m0 hok0 (fun h => Bool.noConfusion h) hm0)
    fun hgr_zero hsz3_0 => ?_
  let hdr0 := vs0.arena[cref.toNat]'(by omega)
  let sz0 := vs0.arena[cref.toNat + 2]'(by omega)
  have hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat := by
    dsimp only [hdr0]; unfold arenaHdr
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat := by
    dsimp only [sz0]; unfold arenaClauseSize
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
    unfold arenaClauseGarb; rw [← hhdr0]
    simp only [hdr0, bv32_and_garb_red_eq_zero hgr_zero, bne_self_eq_false]
  have hbrk : wp Γ Q X
      (Expr.group (sig := [[.bool, i32, i32, i32]])
        (fun _ => Blocks.cons
          (fun p => ccPostBrkAst hp cref h0.arena h0.lit_mark h0.values h0.flags h0.tmp_lits
            hdr0 sz0 p.1 p.2.1 p.2.2.1) Blocks.nil)
        (fun Brk => ccNonFalseBodyAst hp h0.arena h0.lit_mark h0.values cref hdr0 sz0 Brk.1))
      m0 := by
    refine wp_join_state (ts := [.bool, i32, i32, i32]) (α := CcBrkSt)
      (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, ()))
      (ccBrkInv F F0 F_cur hp h0 refs0 vs0 R cref sz0)
      (fun _ st mb hinv_b => by
        rw [Blocks.get_here]; dsimp only
        exact cc_post_brk_wp Γ F hF hScan hMarkRem hDec hMarkAdd hUnit hFlush hAddBin
          hok0 hdm0 href0 hsz3_0 hhdr0 hng0 hsz0 hinv_b hQ')
      (fun _ hBrk =>
        cc_non_false_wp Γ F hF hMarkRem hDec hok0 hsz3_0 href0 hng0 hsz0 hhdr0 hm0
          fun sat nf unit i_end unass h' vs' m' h1 h2 h3 h4 h5 h6 =>
            hBrk (sat, nf, unit, i_end, unass, h', vs') m' ⟨h1, h2, h3, h4, h5, h6⟩)
  exact Eq.mp (congrFun (congrArg (wp Γ Q X) (by rfl)) m0) hbrk

/-- Unframed small-footprint WP soundness proof for `kissat_forward_check_clause`. -/
public theorem kissat_forward_check_clause_wp (Γ : Env)
    (hScan : Γ.Has "kissat_forward_scan_literal" forwardScanLiteralSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hFlush : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ a m Q X, forwardCheckClauseSpec a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href, hm, hQ⟩
  exact kissat_forward_check_clause_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardScanLiteralSpecWith_emp_of_spec hScan)
    (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec)
    (markAddedLiteralSpecWith_emp_of_spec hMarkAdd)
    (assignUnitSpecWith_emp_of_spec hUnit)
    (denseFlushUnitsSpecWithFwd_emp_of_spec hFlush)
    (addBinTopSpecWith_emp_of_spec hAddBin)
    (hp, cref, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23' hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
