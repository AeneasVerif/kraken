/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign_at_level
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Proofs.Watch

private def ScHdrBox (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop := Eq (h.At hp)

private theorem scHdrBox_eq (hp : BitVec 64) (h : FullHdr) : ScHdrBox hp h = Eq (h.At hp) := rfl

private theorem sc_lshr1_mul4_div4 (l : BitVec 32) :
    (BitVec.setWidth 64 (l >>> 1#32) * 4#64).toNat / 4 = l.toNat / 2 := by
  rw [Lib.BvIndex.bv64_mul4_div4 (by
      rw [Lib.BvIndex.bv32_zext64_toNat]; have := (l >>> 1#32).isLt; omega),
    Lib.BvIndex.bv32_zext64_toNat, lit_ushiftRight_one]

private theorem sc_dst_add3_mul4_div4 {dst : BitVec 64} {new_sz : Nat}
    (hnz32 : new_sz < 2 ^ 32) (hbd : dst.toNat + 3 + new_sz < 2 ^ 30) :
    ((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) * 4).toNat / 4 =
      dst.toNat + 3 + new_sz := by
  have hsum : (dst + 3#64 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)).toNat =
      dst.toNat + 3 + new_sz := by
    have hz : (BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)).toNat = new_sz := by
      rw [Lib.BvIndex.bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]
    have hd3 : (dst + 3#64).toNat = dst.toNat + 3 :=
      Lib.BvIndex.bv64_add_toNat (b := 3#64) (by change dst.toNat + 3 < 2 ^ 64; omega)
    rw [Lib.BvIndex.bv64_add_toNat (by rw [hd3, hz]; omega), hd3, hz]
  change ((dst + 3#64 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) * 4#64).toNat / 4 = _
  rw [Lib.BvIndex.bv64_mul4_div4 (by rw [hsum]; omega), hsum]

private theorem sc_step_drop_gen {P : Nat → Prop} {h : FullHdr} {vs : ArrVals}
    {src dst old_sz new_sz i : Nat} {arL : List (BitVec 32)}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hi_lt : i < old_sz)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨ P l)
    (hP : P (vs.arena[src + 3 + i]?.getD 0#32).toNat) :
    List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨ P l) := by
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have htake : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++
        [(vs.arena[src + 3 + i]'hs_lt).toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, List.map_append, List.map_singleton]
  refine ⟨by rw [htake]; simpa using hsub.append (List.nil_sublist _), fun l hl => ?_⟩
  rw [htake, List.mem_append, List.mem_singleton] at hl
  exact hl.elim (hdrop l) fun he => by
    subst he; rw [List.getElem?_eq_getElem hs_lt, Option.getD_some] at hP; exact Or.inr hP

private theorem sc_step_keep_gen {P : Nat → Prop} {h : FullHdr} {vs : ArrVals}
    {src dst old_sz new_sz i : Nat} {arL : List (BitVec 32)} {lit : BitVec 32}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hds : dst ≤ src) (hi_lt : i < old_sz)
    (hnz_i : new_sz ≤ i) (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst + 3 ∨ dst + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < new_sz, (arL[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨ P l)
    (hlit_eq : vs.arena[src + 3 + i]? = some lit) (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) :
    let ar' := arL.set (dst + 3 + new_sz) lit
    ar'.length = h.arena_cap.toNat ∧
    (∀ k, k < dst + 3 ∨ dst + 3 + (new_sz + 1) ≤ k → ar'[k]? = vs.arena[k]?) ∧
    (∀ j < new_sz + 1, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    List.Sublist (((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat ∨ P l) := by
  intro ar'; let pos := dst + 3 + new_sz
  have hpos_lt : pos < arL.length := by omega
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have hlit_get : vs.arena[src + 3 + i]'hs_lt = lit :=
    Option.some.inj ((List.getElem?_eq_getElem hs_lt).symm.trans hlit_eq)
  have hdrop_pre : (ar'.drop (dst + 3)).take new_sz = (arL.drop (dst + 3)).take new_sz :=
    List.ext_getElem (by simp [ar']) fun j hj1 _ => by
      simp only [List.getElem_take, List.getElem_drop, ar']
      have : j < new_sz := by simp [ar'] at hj1; omega
      rw [List.getElem_set_ne (by omega)]
  have hbd : pos < ar'.length := by simp [ar', pos]; omega
  have htake_ar' : ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat =
      ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hbd, hdrop_pre, List.map_append, List.map_singleton]
    have hel : ar'[pos]'hbd = lit := List.getElem_set_self hbd; simp only [pos] at hel; rw [hel]
  have htake_src : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, hlit_get, List.map_append, List.map_singleton]
  refine ⟨by simp [ar', harL], fun k hk => ?_, fun j hj => ?_,
    by rw [htake_ar', htake_src]; exact hsub.append (List.Sublist.refl _), fun l hl => ?_⟩
  · by_cases hke : k = pos
    · rw [hke] at hk; dsimp [pos] at hk; omega
    · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hke)]
      exact hout k (by dsimp [pos] at hke; omega)
  · by_cases hjn : j = new_sz
    · subst hjn; simpa [ar', pos, List.getElem?_set_self hpos_lt] using hlit_lt
    · simpa [ar', List.getElem?_set_ne (by omega : dst + 3 + new_sz ≠ dst + 3 + j)] using
        hlits j (by omega)
  · rw [htake_src, List.mem_append, List.mem_singleton] at hl
    rw [htake_ar', List.mem_append, List.mem_singleton]
    exact hl.elim (fun hp => (hdrop l hp).elim (Or.inl ∘ Or.inl) Or.inr) (Or.inl ∘ Or.inr)

private theorem sweepClauseCoreInv_set_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} {arL : List (BitVec 32)}
    (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    (hdst : dst ≤ h.arena_cap.toNat) (har : vs.arena.length = h.arena_cap.toNat)
    (harL : arL.length = h.arena_cap.toNat) (hpre : ∀ k < dst, arL[k]? = vs.arena[k]?) :
    SweepClauseCoreInv F0 F_cur dst h (vs.set .arena arL) :=
  have hrefs : arenaClauseRefs arL dst = arenaClauseRefs vs.arena dst :=
    arenaClauseRefs_congr fun r hr =>
      let hwf := hcore.arena.refs_wf r hr
      arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  sweepClauseCoreInv_with_ar_watch (vs' := vs.set .arena arL) hcore hdst har harL hpre
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcore.watch_layout
    (fun l hl => watchSliceLtOk_relocate (fun _ hr _ => hrefs ▸ hr) (fun _ _ => rfl)
      (hcore.watch_slices l hl))

private theorem sc_unw_watch {vs0 : ArrVals} {wv ws wso : List (BitVec 32)} {a : ArrayFieldTag}
    (ha : a ∉ collectSweepClauseArrs) :
    (((vs0.set .watch_vec wv).set .watch_stk ws).set .wsort wso) a = vs0 a :=
  (arrVals_get_set_ne_of_not_mem (b := .wsort) ha (by decide) wso).trans
    ((arrVals_get_set_ne_of_not_mem (b := .watch_stk) ha (by decide) ws).trans
      (arrVals_get_set_ne_of_not_mem (b := .watch_vec) ha (by decide) wv))

private def ScPost (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp src dst : BitVec 64) (old_sz : BitVec 32) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    sparseSweepPost src dst old_sz F0 F_cur r h vs h' vs' →
    (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' → Q (r, ()) m'

private def ScCtx (hp src dst : BitVec 64) (old_sz : BitVec 32) (h : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  DenseHdrBounds h ∧ ArrLensOk h collectSweepClauseArrs vs ∧
  dst.toNat ≤ src.toNat ∧ src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
  h.dense_mode = 0#64 ∧ SweepClauseCoreInv F0 F_cur dst.toNat h vs ∧
  (cnfOfClauses F_cur).EntailsClause
    (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)) ∧
  ScPost h F0 F_cur vs R hp src dst old_sz Q

private def ScLoopRel (h : FullHdr) (vs : ArrVals) (src dst : Nat)
    (arL : List (BitVec 32)) (new_sz i : Nat) : Prop :=
  arL.length = h.arena_cap.toNat ∧
  (∀ k, k < dst + 3 ∨ dst + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?) ∧
  (∀ j < new_sz, (arL[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
  List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
    (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ∧
  (∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
    l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
      (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8))

private theorem sc_entails_of_filter_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals} (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    {orig kept : List Nat} (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hdrop : ∀ l ∈ orig, l ∈ kept ∨
      (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs.values[l]?.getD 0#8 = 0xFF#8)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) :=
  entails_of_mem_or_false horig fun l hl =>
    match hdrop l hl with
    | Or.inl hmem => Or.inl hmem
    | Or.inr ⟨hlt, h0, hff⟩ => by
      have hx : litNeg l / 2 = l / 2 := Common.nat_xor1_div2 l
      have hlt_n : l ^^^ 1 < 2 * h.cur_vars.toNat := by
        change litNeg l < 2 * h.cur_vars.toNat; rw [litNeg_eq]; split <;> omega
      exact Or.inr (hcore.vals_level0_sound _ hlt_n
        ((hcore.trail_inv.vals_neg_iff l hlt).mp hff) (hx ▸ h0))

private def ScBt0Ok (F0 : CNF Nat) (F_cur : List (List Nat)) (dst : Nat)
    (hPre : FullHdr) (vsPre : ArrVals) (R : Mem 64 → Prop) (hp : BitVec 64)
    (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64) : Prop :=
  CollectSweepHdrFrame hPre h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' collectSweepClauseArrs vs' ∧
  (∀ a, a ∉ collectSweepClauseArrs → vs' a = vsPre a) ∧
  vs'.arena = vsPre.arena ∧ vs'.watch_vec = vsPre.watch_vec ∧ vs'.watch_stk = vsPre.watch_stk ∧
  h'.values = hPre.values ∧ SweepClauseCoreInv F0 F_cur dst h' vs' ∧
  h'.cur_level = 0#64 ∧ h'.oom = hPre.oom ∧
  (hPre.cur_level = 0#64 → hPre.trail_end.toNat ≤ h'.trail_end.toNat) ∧
  (∀ l < 2 * hPre.cur_vars.toNat, (vsPre.level[l / 2]?.getD 0#32).toNat = 0 →
    vs'.values[l]?.getD 0#8 = vsPre.values[l]?.getD 0#8) ∧
  (hPre.cur_level = 0#64 → vs'.values = vsPre.values) ∧
  (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m'

private theorem sc_bt0_ok_req {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
  have hcv := hb.cur_vars_le; have hmv := hb.max_vars_lt; have hte := hb.trail_end_le
  { cur_vars_le := hcv, max_vars_lt := by unfold dimacsBound at hmv; omega
    trail_end_le := hte, target_lvl_lt := fun hlt => by simp at hlt ⊢; omega
    vals_len := Nat.le_trans (Nat.mul_le_mul_left 2 hcv)
      (Nat.le_of_eq (hlen .values (by decide)).symm)
    ptgt_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .phases_target (by decide)).symm)
    pbst_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .phases_best (by decide)).symm)
    fl_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .flags (by decide)).symm)
    lvl_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .level (by decide)).symm)
    rsns_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .reason (by decide)).symm)
    trl_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .trail (by decide)).symm)
    tpos_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .trail_pos (by decide)).symm)
    qs_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .q_stamp (by decide)).symm)
    ftrl_len := by
      have : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide); omega
    hp_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .heap (by decide)).symm)
    ps_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .pos (by decide)).symm)
    sc_len := Nat.le_trans hcv (Nat.le_of_eq (hlen .score (by decide)).symm) }

private theorem sc_bt0_body_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hp : BitVec 64) (dst : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hPre : FullHdr) (vsPre : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost)
    {mL : Mem 64} (hb : DenseHdrBounds hPre) (hlen : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hcore : SweepClauseCoreInv F0 F_cur dst hPre vsPre)
    (hmPre : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mL) (Js : Cont [])
    (hJs : ∀ mBt, (∃ hB vsB, ScBt0Ok F0 F_cur dst hPre vsPre R hp hB vsB mBt) → Js () mBt) :
    wp Γ Q X (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 160, ()) }
        fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
              args := (Arg.var ld, Arg.imm 0, ()) }
            fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.jump Js (() : Tup (Arg Val) []))
              (Expr.jump Js (() : Tup (Arg Val) []))) mL := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpos : 0 < hPre.cur_level.toNat := by
          have hc : BitVec.toNat 0#64 < hPre.cur_level.toNat := by assumption
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        have h0_cl : hPre.cur_level = 0#64 → False := fun hz => by
          rw [hz] at hpos; exact absurd hpos (by decide)
        have hnot_le : ¬ hPre.cur_level.toNat ≤ (0#64 : BitVec 64).toNat := by
          change ¬ hPre.cur_level.toNat ≤ 0; omega
        simp only [wp]
        refine ⟨Js, X, backtrackSweepSpec_of_spec hBt (hp, 0#64, ()) mL Js X ?_,
          fun _ _ hx => hx, fun _ _ _ _ hx => hx⟩
        refine ⟨hPre, vsPre, R, sc_bt0_ok_req hb hlen hcore.cur_level_le, hlen, hmPre, ?_⟩
        rw [ite_eq_right hnot_le]; dsimp only
        intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos'
          hp' ps' m' hbt hm'
        let hB' := backtrackHdrSet hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64
        let vsB' := ((((((((vsPre.set .values vals').set .phases_target ptgt').set
          .phases_best pbst').set .level lvl').set .reason rsns').set .trail trl').set
          .trail_pos tpos').set .heap hp').set .pos ps'
        refine hJs m' ⟨hB', vsB', ?_⟩
        have hbt0 := hbt
        obtain ⟨hpt, hpb, hva, hlv, hrs, htrl, htp, hhp, hps, hte_le, hpr_le, _, _, _, _, _,
          hbt_all⟩ := hbt
        obtain ⟨_, _, _, hvals_fn, _, _⟩ := hbt_all hcore.trail_inv
        refine ⟨collectSweepHdrFrame_backtrack hPre ta' ba' hl' unass' qsi' qss' te' prop' 0#64,
          by cases hPre; exact { hb with
              trail_end_le := Nat.le_trans hte_le hb.trail_end_le, propagated_le := hpr_le },
          arrLensOk_sweep_of_backtrack hlen hva hpt hpb hlv hrs htrl htp hhp hps
            (by cases hPre; rfl),
          fun a ha => by
            have hm : a ∉ collectBacktrackArrs := fun hm =>
              ha (collectBacktrackArrs_sub_sweepClause hm)
            cases a <;> first | rfl | exact absurd (by decide) hm,
          rfl, rfl, rfl, by cases hPre; rfl,
          sweepClauseCoreInv_of_backtrack0 hcore hbt0, by cases hPre; rfl, by cases hPre; rfl,
          fun hz => absurd hz h0_cl, fun l hl hl0 => ?_, fun hz => absurd hz h0_cl, hm'⟩
        have hvf := hvals_fn l hl
        change vals'[l]?.getD 0#8 =
          (if (vsPre.level[l / 2]?.getD 0#32).toNat ≤ (0#64 : BitVec 64).toNat then
            vsPre.values[l]?.getD 0#8 else 0#8) at hvf
        change vals'[l]?.getD 0#8 = vsPre.values[l]?.getD 0#8; simpa [hl0] using hvf
    · ftactic =>
        have hcl0 : hPre.cur_level = 0#64 := by
          have hc : ¬ BitVec.toNat 0#64 < hPre.cur_level.toNat := by assumption
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          exact BitVec.eq_of_toNat_eq (by omega)
        exact ⟨hPre, vsPre, collectSweepHdrFrame_refl hPre, hb, hlen, fun _ _ => rfl,
          rfl, rfl, rfl, rfl, hcore, hcl0, rfl, fun _ => Nat.le_refl _,
          fun _ _ _ => rfl, fun _ => rfl, hmPre⟩

private theorem sc_q_sat_early {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hrsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
      ∃ j < old_sz.toNat,
        let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
        lit.toNat / 2 < h.cur_vars.toNat ∧
        (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vs.values[lit.toNat]?.getD 0#8 = 1#8)
    {new_sz i : Nat} (hnz : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL new_sz i) {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q (0xFFFFFFFF#64, ()) mL := by
  obtain ⟨hb, hlen, hds, hsro, _, hcore, _, hQ⟩ := hctx; obtain ⟨harL, hout, _⟩ := hrel
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le
  refine hQ 0xFFFFFFFF#64 h (vs.set .arena arL) mL ⟨rfl, collectSweepHdrFrame_refl h, hb,
    arrLensOk_set hlen .arena arL harL,
    fun _ ha => arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) arL,
    fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)),
    sweepClauseCoreInv_set_arena hcore (by omega) (hlen .arena (by decide)) harL
      (fun k hk => hout k (Or.inl (by omega))),
    Nat.le_refl _,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
      fun _ => Or.inl ⟨rfl, hrsn⟩⟩,
    fun _ => Nat.le_refl _, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide),
    fun _ => rfl, fun h0 => absurd h0 (by decide), fun _ _ _ _ => rfl,
    fun h0 => absurd h0 (by decide),
    fun ⟨_, hle⟩ => by
      change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega,
    fun _ _ => rfl⟩ hmL

private theorem sc_q_keep {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    {new_sz : Nat} (hnz3 : 3 ≤ new_sz) (hnz_le : new_sz ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL new_sz old_sz.toNat) {mL : Mem 64}
    (hmL : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL) :
    Q ((BitVec.ofNat 32 new_sz).setWidth 64, ()) mL := by
  obtain ⟨hb, hlen, hds, hsro, _, hcore, horig, hQ⟩ := hctx
  obtain ⟨harL, hout, hlits, hsub, hdrop⟩ := hrel
  have hac_lt := hb.arena_cap_lt; have hal_le := hb.arena_len_le; unfold dimacsBound at hac_lt
  have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_le old_sz.isLt
  have hsw : ((BitVec.ofNat 32 new_sz).setWidth 64).toNat = new_sz := by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]
  have hne : ∀ {k : BitVec 64}, k.toNat ≠ new_sz → (BitVec.ofNat 32 new_sz).setWidth 64 ≠ k :=
    fun hne h0 => hne (hsw ▸ (congrArg BitVec.toNat h0).symm)
  refine hQ ((BitVec.ofNat 32 new_sz).setWidth 64) h (vs.set .arena arL) mL
    ⟨rfl, collectSweepHdrFrame_refl h, hb, arrLensOk_set hlen .arena arL harL,
      fun _ ha => arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) arL,
      fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)),
      sweepClauseCoreInv_set_arena hcore (by omega) (hlen .arena (by decide)) harL
        (fun k hk => hout k (Or.inl (by omega))),
      Nat.le_refl _,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hne (by simp; omega),
        hne (by simp; omega), hne (by simp; omega), fun h0 => absurd h0 (hne (by simp; omega))⟩,
      fun _ => Nat.le_refl _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hsw]; exact hnz3, by rw [hsw]; exact hnz_le⟩))),
      fun h0 => absurd h0 (hne (by simp; omega)), fun h0 => absurd h0 (hne (by simp; omega)),
      fun _ => rfl, fun h0 => absurd h0 (hne (by simp; omega)),
      fun _ _ _ _ => rfl, fun h0 => absurd h0 (hne (by simp; omega)),
      fun _ => by
        rw [hsw]; exact ⟨rfl, fun _ ha => ArrVals.get_set_ne vs ha arL, hlits, hsub, hdrop,
          sc_entails_of_filter_core hcore horig hdrop⟩,
      fun _ _ => rfl⟩ hmL

private theorem sc_q_bt0_code {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h h' : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m' : Mem 64}
    (hb : DenseHdrBounds h) (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q)
    (hfr : CollectSweepHdrFrame h h') (hb' : DenseHdrBounds h')
    (hlen' : ArrLensOk h' collectSweepClauseArrs vs')
    (hunw : ∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a)
    (hout : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs'.arena[i]? = vs.arena[i]?)
    (hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vs') (hcl0 : h'.cur_level = 0#64)
    (hte : h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat)
    (hval_mono : h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?)
    (hwlp : ∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    (hrc : r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 0xFFFFFFFF#64)
    (huns : r = 0xFFFFFFFE#64 → F0.Unsat) (hoom1 : r = 0xFFFFFFFD#64 → h'.oom = 1#64)
    (hoom0 : r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m') :
    Q (r, ()) m' := by
  have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
    rw [hcl0, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
  have hr1 : r ≠ 1#64 := by rcases hrc with rfl | rfl | rfl <;> decide
  refine hQ r h' vs' m' ⟨hfr.cfg, hfr, hb', hlen', hunw, hout, hcore', hcl_le,
    fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (by decide), hte,
    hrc.elim Or.inl fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl),
    fun he => ⟨hcl0, huns he⟩, fun hd => ⟨hcl0, hoom1 hd⟩, hoom0,
    fun h1 => absurd h1 hr1, hval_mono, fun h1 => absurd h1 hr1,
    fun ⟨_, hle⟩ => by
      have hal_le := hb.arena_len_le; have hac_lt := hb.arena_cap_lt
      have : dimacsBound = 2 ^ 28 := rfl
      rcases hrc with rfl | rfl | rfl <;>
        (change (_ : BitVec 64).toNat ≤ _ at hle; simp at hle; omega),
    hwlp⟩ hm'

private theorem sc_unsat_of_bt0 {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h hBt : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vsBt : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {arL : List (BitVec 32)} {mBt : Mem 64}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL 0 old_sz.toNat)
    (hok : ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hBt vsBt mBt) :
    Q (0xFFFFFFFE#64, ()) mBt := by
  obtain ⟨hb, _, hds, hsro, hdm, _, horig, hQ⟩ := hctx; obtain ⟨_, hout, _, _, hdrop⟩ := hrel
  rcases hok with ⟨hfr_ok, hb_ok, hlen_ok, hunw_ok, harena_eq, hwvec_eq, hwstk_eq, _,
    hcore_ok, hcl0_ok, hoom_eq, hte_keep, hlvl0_val, hval_eq0, hmem_ok⟩
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have := hb_ok.max_vars_lt; have := hb_ok.arena_cap_lt; have := hb_ok.arena_len_le
  have := hb.arena_cap_lt; have := hb.arena_len_le
  have htl_bt : vsBt.trail.length = hBt.max_vars.toNat := hlen_ok .trail (by decide)
  have hw_bt := sweepClauseCoreInv_to_level0 hcore_ok hcl0_ok (hfr_ok.dense_mode.trans hdm)
    (by omega) (by have := hb_ok.trail_end_le; have := hb_ok.cur_vars_le; omega)
  have hdrop0' : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l < 2 * (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars.toNat ∧
      vsBt.values[l]?.getD 0#8 = 0xFF#8 := fun l hl => by
    rcases hdrop l hl with hin | ⟨hlt, hl0, hff⟩
    · simp at hin
    · have hcv_bt : (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars = h.cur_vars := by
        cases hBt; exact hfr_ok.cur_vars
      exact ⟨hcv_bt ▸ hlt, (hlvl0_val l hlt hl0).trans hff⟩
  exact sc_q_bt0_code hb hsro hQ hfr_ok hb_ok hlen_ok
    (fun a ha => (hunw_ok a ha).trans
      (arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) arL))
    (fun i hi => by rw [harena_eq]; exact hout i (hi.elim Or.inl fun h1 => Or.inr (by omega)))
    hcore_ok hcl0_ok hte_keep (fun h0 _ _ _ => by rw [hval_eq0 h0]; rfl)
    (fun _ _ => by rw [hwvec_eq, hwstk_eq]; rfl) (Or.inl rfl)
    (fun _ => sc_unsat_of_filter_nil hw_bt horig hdrop0')
    (fun h0 => absurd h0 (by decide)) (fun _ => hoom_eq) hmem_ok

private theorem sc_unit_of_bt0 {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h hBt : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vsBt : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {arL : List (BitVec 32)} {mBt : Mem 64}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hnz1 : 1 ≤ old_sz.toNat) (hrel : ScLoopRel h vs src.toNat dst.toNat arL 1 old_sz.toNat)
    (har_bd : dst.toNat + 3 < arL.length)
    (hok : ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hBt vsBt mBt) :
    let ulit := arL[dst.toNat + 3]'har_bd
    hBt.values = h.values ∧ (Eq (hBt.At hp) ⋆ ArrSet hBt collectSweepClauseArrs vsBt ⋆ R) mBt ∧
    Q (0xFFFFFFFF#64, ()) mBt ∧
    ∃ hval_bd : ulit.toNat < vsBt.values.length,
      (vsBt.values[ulit.toNat]'hval_bd = 0#8 ∨ vsBt.values[ulit.toNat]'hval_bd = 1#8 ∨
        vsBt.values[ulit.toNat]'hval_bd = 0xFF#8) ∧
      (vsBt.values[ulit.toNat]'hval_bd = 0xFF#8 → Q (0xFFFFFFFE#64, ()) mBt) ∧
      (vsBt.values[ulit.toNat]'hval_bd = 0#8 →
        assignAtLevelSweepSpec (hp, ulit, 0xFFFFFFFF#32, 0#32, ()) mBt
          (fun _ m' => Q (1#64, ()) m') X) := by
  intro ulit
  obtain ⟨hb, _, hds, hsro, hdm, _, horig, hQ⟩ := hctx; obtain ⟨_, hout, hlits, _, hdrop⟩ := hrel
  rcases hok with ⟨hfr_ok, hb_ok, hlen_ok, hunw_ok, harena_eq, hwvec_eq, hwstk_eq, hval_ptr,
    hcore_ok, hcl0_ok, hoom_eq, hte_keep, hlvl0_val, hval_eq0, hmem_ok⟩
  have hunw_bt : ∀ a, a ∉ collectSweepClauseArrs → vsBt a = vs a := fun a ha =>
    (hunw_ok a ha).trans (arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) arL)
  have hulit_lt' : ulit.toNat < 2 * h.cur_vars.toNat := by
    have h0 := hlits 0 (by omega); rwa [List.getElem?_eq_getElem har_bd, Option.getD_some] at h0
  have hdst_lt : dst.toNat < 2 ^ 64 := by
    have : dimacsBound = 2 ^ 28 := rfl; have := hb.arena_cap_lt; have := hb.arena_len_le; omega
  have htl_bt : vsBt.trail.length = hBt.max_vars.toNat := hlen_ok .trail (by decide)
  have hva_bt : vsBt.values.length = 2 * hBt.max_vars.toNat := hlen_ok .values (by decide)
  have hcv_bt : hBt.cur_vars = h.cur_vars := hfr_ok.cur_vars
  have hcv_le_bt := hb_ok.cur_vars_le
  have hulit_lt_bt : ulit.toNat < 2 * hBt.cur_vars.toNat := hcv_bt ▸ hulit_lt'
  have hval_bd : ulit.toNat < vsBt.values.length := by omega
  have hdom := hcore_ok.trail_inv.vals_domain ulit.toNat hulit_lt_bt
  rw [List.getElem?_eq_getElem hval_bd, Option.getD_some] at hdom
  have htake1 : ((arL.drop (dst.toNat + 3)).take 1).map BitVec.toNat = [ulit.toNat] := by
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem har_bd,
      Option.toList_some, List.map_singleton]
  have hdm_bt : hBt.dense_mode = 0#64 := hfr_ok.dense_mode.trans hdm
  have hw_bt := sweepClauseCoreInv_to_level0 hcore_ok hcl0_ok hdm_bt hdst_lt
    (by have := hb_ok.trail_end_le; omega)
  have hdrop1 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l ∈ [ulit.toNat] ∨
      (l < 2 * (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars.toNat ∧
        vsBt.values[l]?.getD 0#8 = 0xFF#8) := fun l hl => by
    rcases hdrop l hl with hin | ⟨hlt, hl0, hff⟩
    · exact Or.inl (htake1 ▸ hin)
    · have hcv_s : (hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)).cur_vars = h.cur_vars := by
        cases hBt; exact hcv_bt
      exact Or.inr ⟨hcv_s ▸ hlt, (hlvl0_val l hlt hl0).trans hff⟩
  have hent_u := sc_entails_of_filter hw_bt horig hdrop1
  have hout_bt : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsBt.arena[i]? = vs.arena[i]? := fun i hi => by
    rw [harena_eq]; exact hout i (hi.elim Or.inl fun h1 => Or.inr (by omega))
  have hbt0_exit := fun (r : BitVec 64) hrc (hne : r ≠ 0xFFFFFFFD#64) huns =>
    sc_q_bt0_code (r := r) hb hsro hQ hfr_ok hb_ok hlen_ok hunw_bt hout_bt hcore_ok hcl0_ok
      hte_keep (fun h0 _ _ _ => by rw [hval_eq0 h0]; rfl)
      (fun _ _ => by rw [hwvec_eq, hwstk_eq]; rfl) hrc huns (fun h0 => absurd h0 hne)
      (fun _ => hoom_eq) hmem_ok
  refine ⟨hval_ptr, hmem_ok,
    hbt0_exit 0xFFFFFFFF#64 (Or.inr (Or.inr rfl)) (by decide) (fun h0 => absurd h0 (by decide)),
    hval_bd, hdom, fun hff_g => ?_, fun h0_g => ?_⟩
  · have hff : vsBt.values[ulit.toNat]?.getD 0#8 = 0xFF#8 := by
      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]; exact hff_g
    exact hbt0_exit 0xFFFFFFFE#64 (Or.inl rfl) (by decide) fun _ =>
      sc_unsat_of_unit_false hw_bt (by cases hBt; exact hulit_lt_bt) hent_u hff
  · have hval0 : vsBt.values[ulit.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]; exact h0_g
    have hte_lt : hBt.trail_end.toNat < hBt.cur_vars.toNat :=
      level0WitnessInv_trail_end_lt_of_unassigned
        (h := hBt.set_arena_len (BitVec.ofNat 64 dst.toNat)) hw_bt
        (by cases hBt; exact hulit_lt_bt) hval0
    have hcond : ¬ (hBt.cur_vars.toNat ≤ ulit.toNat / 2 ∨ hBt.max_vars.toNat ≤ hBt.trail_end.toNat ∨
        vsBt.values[ulit.toNat]?.getD 0#8 ≠ 0#8) := by
      rintro (h1 | h2 | h3) <;> first | omega | exact h3 hval0
    refine ⟨hBt, vsBt, R, hb_ok, hlen_ok, hmem_ok, ?_⟩
    rw [ite_eq_right hcond]; dsimp only; simp only [↓reduceIte]
    intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm'
    have hdst_le : dst.toNat ≤ hBt.arena_cap.toNat := by
      have := congrArg BitVec.toNat hfr_ok.arena_len; have := hb_ok.arena_len_le; omega
    let v := ulit.toNat / 2
    let ph' := if hBt.probing = 0#64 then
        vsBt.phases.set v (if (ulit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8) else vsBt.phases
    have hph_len : ph'.length = hBt.max_vars.toNat := by
      have hpl : vsBt.phases.length = hBt.max_vars.toNat := hlen_ok .phases (by decide)
      dsimp only [ph']; split <;> simp [hpl]
    obtain ⟨hb', hlen', hcore'⟩ := sweepClauseCoreInv_assignLvl0 hb_ok hlen_ok hcore_ok
      hcl0_ok hdm_bt hdst_le hdst_lt hulit_lt_bt hval0 hent_u
      (hfl'.trans (hlen_ok .flags (by decide))) (hqp'.trans (hlen_ok .q_prev (by decide)))
      (hqn'.trans (hlen_ok .q_next (by decide))) (hhp'.trans (hlen_ok .heap (by decide)))
      (hps'.trans (hlen_ok .pos (by decide))) hph_len unass' qsi' qss' qf' ql' hl'
    let h' := assignHdrLvl0Set hBt unass' qsi' qss' qf' ql' hl'
    let vs' := (((((((((((vsBt.set .values ((vsBt.values.set ulit.toNat 1#8).set
      (ulit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
      .level (vsBt.level.set v 0#32)).set .reason (vsBt.reason.set v 0xFFFFFFFF#32)).set
      .trail (vsBt.trail.set hBt.trail_end.toNat ulit)).set
      .trail_pos (vsBt.trail_pos.set v (BitVec.ofNat 32 hBt.trail_end.toNat))).set
      .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
    have hcl' : h'.cur_level = 0#64 := by cases hBt; exact hcl0_ok
    have hoom' : h'.oom = h.oom := (by cases hBt; rfl : h'.oom = hBt.oom).trans hoom_eq
    have hte_inc : hBt.trail_end.toNat < h'.trail_end.toNat := by
      have hmv := hb_ok.max_vars_lt; have hte_le := hb_ok.trail_end_le
      unfold dimacsBound at hmv
      change hBt.trail_end.toNat < (hBt.trail_end + 1#64).toNat
      rw [Lib.BvIndex.bv64_add1_toNat (by omega)]; omega
    have hcl_le : h'.cur_level.toNat ≤ h.cur_level.toNat := by
      rw [hcl', show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _
    have hm_vm := sc_assign0_vals_mono hcore_ok.trail_inv hval_bd hulit_lt_bt hval0
      (fun h0 => (hval_eq0 h0).trans rfl)
    have hfr' := collectSweepHdrFrame_trans hfr_ok
      (collectSweepHdrFrame_assignLvl0 hBt unass' qsi' qss' qf' ql' hl')
    refine hQ 1#64 h' vs' m' ⟨hfr'.cfg, hfr', hb', hlen',
      fun a ha => (by
        have hm : a ∉ collectAssignLvl0Arrs := fun hm =>
          ha (collectAssignLvl0Arrs_sub_sweepClause hm)
        simp only [collectAssignLvl0Arrs, collectAssignArrs] at hm
        cases a <;> first | rfl | exact absurd (by decide) hm : vs' a = vsBt a).trans
        (hunw_bt a ha),
      hout_bt, hcore', hcl_le,
      fun hp0 => by rw [hcl'] at hp0; exact absurd hp0 (by decide),
      fun h0 => Nat.le_of_lt (Nat.lt_of_le_of_lt (hte_keep h0) hte_inc),
      Or.inr (Or.inr (Or.inl rfl)), fun h0 => absurd h0 (by decide),
      fun h0 => absurd h0 (by decide), fun _ => hoom',
      fun _ => ⟨hcl', fun h0 => Nat.lt_of_le_of_lt (hte_keep h0) hte_inc⟩,
      hm_vm.1, fun _ => by cases hBt; exact hm_vm.2,
      fun ⟨_, hle⟩ => by change (1#64 : BitVec 64).toNat ≤ _ at hle; contradiction,
      fun _ _ => by
        rw [show vs'.watch_vec = vsBt.watch_vec from rfl,
          show vs'.watch_stk = vsBt.watch_stk from rfl, hwvec_eq, hwstk_eq]; rfl⟩ hm'

private c0_subexpr! scUnitAfterBtLocal from kissat_sparse_sweep_clause_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_group 1, body 0]
private c0_subexpr! scBin2Local from kissat_sparse_sweep_clause_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT]
private c0_subexpr! scBinBranchLocal from kissat_sparse_sweep_clause_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT,
   to_group 1, body 0]
private c0_subexpr! scBt0OomGroup from scBinBranchLocal at [to_jnz 1, jnzF]
private c0_subexpr! scBinRsnLocal from scBin2Local at [to_group 1, entry, jnzT]
private c0_subexpr! scBinRsnAfterLd from scBinRsnLocal at [letSkip 1]

private theorem sc_unit_after_bt_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec) (hp : BitVec 64)
    (Q : Post [i64]) (X : XPost) (h hBt : FullHdr) (vsBt : ArrVals) (R : Mem 64 → Prop)
    (ulit : BitVec 32) {mBt : Mem 64}
    (hu : hBt.values = h.values ∧
      (Eq (hBt.At hp) ⋆ ArrSet hBt collectSweepClauseArrs vsBt ⋆ R) mBt ∧
      Q (0xFFFFFFFF#64, ()) mBt ∧
      ∃ hval_bd : ulit.toNat < vsBt.values.length,
        (vsBt.values[ulit.toNat]'hval_bd = 0#8 ∨ vsBt.values[ulit.toNat]'hval_bd = 1#8 ∨
          vsBt.values[ulit.toNat]'hval_bd = 0xFF#8) ∧
        (vsBt.values[ulit.toNat]'hval_bd = 0xFF#8 → Q (0xFFFFFFFE#64, ()) mBt) ∧
        (vsBt.values[ulit.toNat]'hval_bd = 0#8 →
          assignAtLevelSweepSpec (hp, ulit, 0xFFFFFFFF#32, 0#32, ()) mBt
            (fun _ m' => Q (1#64, ()) m') X)) :
    wp Γ Q X (scUnitAfterBtLocal hp h.values ulit) mBt := by
  obtain ⟨hval_ptr, hmem_ok, hsat_u, hval_bd, hdom, huns_u, hass_u⟩ := hu
  have hmBt_val : (array (t := i8) hBt.values vsBt.values ⋆
      (Eq (hBt.At hp) ⋆ ArrSet hBt (collectSweepClauseArrs.filter (· ≠ .values))
        vsBt ⋆ R)) mBt := by
    have hm0 := hmem_ok
    rw [ArrSet.extract_filter (a := .values) (by decide) collectSweepClauseArrs_nodup] at hm0
    simp only [arrset_simp] at hm0; framecalc using hm0
  dsimp only [scUnitAfterBtLocal]; rw [← hval_ptr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbv_lt : BitVec.slt (BitVec.signExtend 32 (vsBt.values[ulit.toNat]'hval_bd)) 0#32 =
            true := by assumption
        exact huns_u ((sc_bv8_dom_lt0 hdom).mp hbv_lt)
    · ftactic =>
        have heq0 : BitVec.signExtend 32 (vsBt.values[ulit.toNat]'hval_bd) = 0#32 := by assumption
        simp only [wp]
        exact ⟨fun _ m' => Q (1#64, ()) m', X,
          assignAtLevelSweepSpec_of_spec hAssign (hp, ulit, 0xFFFFFFFF#32, 0#32, ()) mBt
            (fun _ m' => Q (1#64, ()) m') X (hass_u ((sc_bv8_dom_eq0 hdom).mp heq0)),
          fun _ _ h => h, fun _ _ _ _ h => h⟩
    · ftactic => exact hsat_u

private noncomputable def scBinRsn (ar0 : List (BitVec 32)) (src : BitVec 64) (cv : Nat)
    (rsns0 : List (BitVec 32)) (l0 l1 : BitVec 32) : List (BitVec 32) :=
  if (ar0[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then rsns0
  else if l0.toNat / 2 < cv ∧ (rsns0[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else if l1.toNat / 2 < cv ∧ (rsns0[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
    rsns0.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
  else rsns0

private theorem sc_fold_bin_rsn_core {F0 : CNF Nat} {F_cur : List (List Nat)} {dst : Nat}
    {h : FullHdr} {vs : ArrVals} {src : BitVec 64} {old_sz : BitVec 32} {l0 l1 : BitVec 32}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hsro : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hcore : SweepClauseCoreInv F0 F_cur dst h vs)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) :
    let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
    rsnsBin.length = h.max_vars.toNat ∧
    SweepClauseCoreInv F0 F_cur dst h (vs.set .reason rsnsBin) := by
  intro rsnsBin
  have hmv := hb.max_vars_lt; have hac := hb.arena_cap_lt; have hal := hb.arena_len_le
  have hrs : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have hcv := hb.cur_vars_le; have hdb : dimacsBound = 2 ^ 28 := rfl
  have hsrc_ne_ff : src.toNat ≠ (0xFFFFFFFF#32 : BitVec 32).toNat := by
    rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl]; omega
  have hself : vs.set .reason vs.reason = vs := by cases vs; rfl
  have hnz_of : ∀ {v : Nat}, v < h.cur_vars.toNat →
      (vs.reason[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat →
      ¬ (0 = (vs.level[v]?.getD 0#32).toNat ∧
        (vs.values[2 * v]?.getD 0#8 = 1#8 ∨ vs.values[2 * v + 1]?.getD 0#8 = 1#8)) := by
    rintro v hv hsrc ⟨hz, h1 | h1⟩
    · have hr := hcore.vals_level0_rsn_none (2 * v) (by omega) h1
        (by simpa [show (2 * v) / 2 = v by omega] using hz.symm)
      rw [show (2 * v) / 2 = v by omega] at hr; exact hsrc_ne_ff (hr ▸ hsrc).symm
    · have hr := hcore.vals_level0_rsn_none (2 * v + 1) (by omega) h1
        (by simpa [show (2 * v + 1) / 2 = v by omega] using hz.symm)
      rw [show (2 * v + 1) / 2 = v by omega] at hr; exact hsrc_ne_ff (hr ▸ hsrc).symm
  dsimp only [rsnsBin, scBinRsn]; split
  · exact ⟨hrs, hself ▸ hcore⟩
  · split
    · next h0 =>
      have hb0 := sc_bv32_bin_watch_props (l := l1) (by unfold dimacsBound at hmv; omega)
      exact ⟨(List.length_set ..).trans hrs,
        sweepClauseCoreInv_fold_bin_rsn hcore (by omega) hb0.2.1 (hnz_of h0.1 h0.2)⟩
    · split
      · next h1 =>
        have hb1 := sc_bv32_bin_watch_props (l := l0) (by unfold dimacsBound at hmv; omega)
        exact ⟨(List.length_set ..).trans hrs,
          sweepClauseCoreInv_fold_bin_rsn hcore (by omega) hb1.2.1 (hnz_of h1.1 h1.2)⟩
      · exact ⟨hrs, hself ▸ hcore⟩

private theorem sc_bin_prepare_and_ok {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hnz2 : 2 ≤ old_sz.toNat) {arL : List (BitVec 32)}
    (hrel : ScLoopRel h vs src.toNat dst.toNat arL 2 old_sz.toNat) :
    let l0 := arL[dst.toNat + 3]?.getD 0#32
    let l1 := arL[dst.toNat + 4]?.getD 0#32
    let vs0 := (vs.set .arena arL).set .reason
      (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)
    dst.toNat + 3 < arL.length ∧ dst.toNat + 4 < arL.length ∧
    ArrLensOk h collectSweepClauseArrs vs0 ∧
    l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
    (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i → arL[i]? = vs.arena[i]?) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
    SweepClauseCoreInv F0 F_cur dst.toNat h vs0 ∧
    ∀ (wlen' wu' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (mL : Mem 64),
      let h' := (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)
      let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      DenseHdrBounds h' → ArrLensOk h' collectSweepClauseArrs vs' →
      SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l)) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) mL →
      Q (0xFFFFFFFF#64, ()) mL := by
  intro l0 l1 vs0
  obtain ⟨hb, hlen, hds, hsro, _, hcore, horig, hQ⟩ := hctx
  obtain ⟨harL, hout, hlits, hsub, hdrop⟩ := hrel
  have hal_le := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hbd0 : dst.toNat + 3 < arL.length := by omega
  have hbd1 : dst.toNat + 4 < arL.length := by omega
  have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := hlits 0 (by omega)
  have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := hlits 1 (by omega)
  have htake2 : ((arL.drop (dst.toNat + 3)).take 2).map BitVec.toNat = [l0.toNat, l1.toNat] := by
    rw [sc_drop_take_add_one arL (off := dst.toNat + 3) (n := 1) (by omega),
      List.take_one, List.head?_drop, List.getElem?_eq_getElem hbd0,
      Option.toList_some, List.map_append, List.map_singleton, List.map_singleton]
    have e0 : arL[dst.toNat + 3]'hbd0 = l0 := by
      dsimp only [l0]; rw [List.getElem?_eq_getElem hbd0, Option.getD_some]
    have e1 : arL[dst.toNat + 3 + 1]'hbd1 = l1 := by
      dsimp only [l1]; rw [List.getElem?_eq_getElem hbd1, Option.getD_some]
    rw [e0, e1]; rfl
  have hsub01 : List.Sublist [l0.toNat, l1.toNat]
      (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) := htake2 ▸ hsub
  have hdrop2 : ∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
      l = l0.toNat ∨ l = l1.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vs.values[l]?.getD 0#8 = 0xFF#8) := fun l hl => by
    rcases hdrop l hl with hin | hfl
    · rw [htake2] at hin
      rcases List.mem_cons.mp hin with rfl | hin2
      · exact Or.inl rfl
      · rw [List.mem_singleton] at hin2; exact Or.inr (Or.inl hin2)
    · exact Or.inr (Or.inr hfl)
  have hent01 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) :=
    sc_entails_of_filter_core hcore horig fun l hl => by
      rcases hdrop2 l hl with rfl | rfl | hfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr hfl
  have hfold := sc_fold_bin_rsn_core hb hlen hsro hcore hl0_lt hl1_lt
  have hcoreBin : SweepClauseCoreInv F0 F_cur dst.toNat h vs0 := by
    have hsw_v : vs0 = ((vs.set .reason
        (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)).set .arena arL) := by
      cases vs; rfl
    rw [hsw_v]
    exact sweepClauseCoreInv_set_arena hfold.2 (by omega) har_len harL
      (fun k hk => hout k (Or.inl (by omega)))
  have hmem0 := hsub01.subset (List.mem_cons_self ..)
  have hmem1 := hsub01.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine ⟨hbd0, hbd1, arrLensOk_set (arrLensOk_set hlen .arena arL harL) .reason _ hfold.1,
    hl0_lt, hl1_lt, fun i hi => hout i (hi.elim Or.inl fun h1 => Or.inr (by omega)),
    hent01, hcoreBin, fun wlen' wu' wvec' wstk' wsort' mL hb' hlen' hcore' hwlp hmL => ?_⟩
  let h' := (pushWatchHdr h wlen' wu').set_num_binary (h.num_binary + 1#64)
  let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hfr' := collectSweepHdrFrame_trans (collectSweepHdrFrame_pushWatch h wlen' wu')
    (collectSweepHdrFrame_set_num_binary _ (h.num_binary + 1#64))
  have hcl' : h'.cur_level = h.cur_level := by cases h; rfl
  have hte' : h'.trail_end = h.trail_end := by cases h; rfl
  have hunf' : h'.unflushed = h.unflushed := by cases h; rfl
  have hoom' : h'.oom = h.oom := by cases h; rfl
  refine hQ 0xFFFFFFFF#64 h' vs' mL ⟨hfr'.cfg, hfr', hb', hlen',
    fun a ha => (sc_unw_watch ha).trans
      ((arrVals_get_set_ne_of_not_mem (b := .reason) ha (by decide) _).trans
        (arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) _)),
    fun k hk => hout k (hk.elim Or.inl fun h1 => Or.inr (by omega)),
    hcore', by rw [hcl']; exact Nat.le_refl _,
    fun _ => ⟨hcl', rfl, rfl, rfl, rfl, rfl, hte', hunf', by decide, by decide, by decide,
      fun _ => Or.inr ⟨hl0_lt, hl1_lt, hsub01, hmem0, hmem1, hdrop2, hent01, rfl⟩⟩,
    fun _ => by rw [hte']; exact Nat.le_refl _,
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h0 => absurd h0 (by decide),
    fun h0 => absurd h0 (by decide), fun _ => hoom', fun h0 => absurd h0 (by decide),
    fun _ _ _ _ => rfl, fun h0 => absurd h0 (by decide),
    fun ⟨_, hle⟩ => by
      change (0xFFFFFFFF#64 : BitVec 64).toNat ≤ old_sz.toNat at hle
      have hac_lt := hb.arena_cap_lt; have : dimacsBound = 2 ^ 28 := rfl
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 from rfl] at hle; omega,
    fun l hl => by cases h; exact hwlp l hl⟩ hmL

private theorem sc_bt0_oom_group_wp (Γ : Env) (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    {hp src dst : BitVec 64} {old_sz : BitVec 32}
    {h hPre : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs vsPre : ArrVals} {R : Mem 64 → Prop} (Q : Post [i64]) (X : XPost) {mPre : Mem 64}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (hfrP : CollectSweepHdrFrame h hPre) (hbP : DenseHdrBounds hPre)
    (hlenP : ArrLensOk hPre collectSweepClauseArrs vsPre)
    (hunwP : ∀ a, a ∉ collectSweepClauseArrs → vsPre a = vs a)
    (houtP : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsPre.arena[i]? = vs.arena[i]?)
    (hcoreP : SweepClauseCoreInv F0 F_cur dst.toNat hPre vsPre)
    (hclP : hPre.cur_level = h.cur_level) (hteP : hPre.trail_end = h.trail_end)
    (hvalP : vsPre.values = vs.values)
    (hwlpP : ∀ l < 2 * hPre.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsPre.watch_stk (watchOff vsPre.watch_vec l)
        (watchSize vsPre.watch_vec l) =
      Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l))
    (hmPre : (Eq (hPre.At hp) ⋆ ArrSet hPre collectSweepClauseArrs vsPre ⋆ R) mPre) :
    wp Γ Q X (scBt0OomGroup hp) mPre := by
  obtain ⟨hb, _, hds, hsro, _, _, _, hQ⟩ := hctx; dsimp only [scBt0OomGroup]
  refine wp_join0
    (fun mBt => ∃ hB vsB, ScBt0Ok F0 F_cur dst.toNat hPre vsPre R hp hB vsB mBt) ?_ ?_
  · rintro Js mBt ⟨hB, vsB, hfrB, hbB, hlenB, hunwB, harB, hwvecB, hwstkB, _,
      hcoreB, hcl0B, _, hteB, _, hval0B, hmB⟩
    have hdone : ∀ m_oom,
        (Eq ((hB.set_oom 1#64).At hp) ⋆ ArrSet hB collectSweepClauseArrs vsB ⋆ R) m_oom →
        Q (0xFFFFFFFD#64, ()) m_oom := fun m_oom hm_oom => by
      let h' := hB.set_oom 1#64
      have hc : hB.CfgEq h' := by cases hB; rfl
      have hm_oom' : (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vsB ⋆ R) m_oom := by
        rwa [← ArrSet.congr_hdr hc (as := collectSweepClauseArrs) (vs := vsB)]
      have har_lenB : vsB.arena.length = hB.arena_cap.toNat := hlenB .arena (by decide)
      have hac_eq : hB.arena_cap = h.arena_cap := by
        have hfr0 := collectSweepHdrFrame_trans hfrP hfrB
        cases h; cases hB; exact congrArg FullHdrCfg.arena_cap hfr0.cfg
      have hal_le := hb.arena_len_le
      have hcore' : SweepClauseCoreInv F0 F_cur dst.toNat h' vsB :=
        sweepClauseCoreInv_with_ar_watch hcoreB
          (by rw [hac_eq]; omega) har_lenB har_lenB (fun _ _ => rfl)
          (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl) (by cases hB; rfl)
          rfl rfl rfl rfl rfl rfl (by cases hB; exact hcoreB.watch_layout)
          (by cases hB; exact hcoreB.watch_slices)
      exact sc_q_bt0_code hb hsro hQ
        (collectSweepHdrFrame_trans hfrP
          (collectSweepHdrFrame_trans hfrB (collectSweepHdrFrame_set_oom hB 1#64)))
        (denseHdrBounds_set_oom hbB 1#64)
        (arrLensOk_subset_congr_hdr hc (List.Subset.refl _) hlenB)
        (fun a ha => (hunwB a ha).trans (hunwP a ha))
        (fun i hi => by rw [harB]; exact houtP i hi) hcore' (by cases hB; exact hcl0B)
        (fun h0 => by
          have : h'.trail_end = hB.trail_end := by cases hB; rfl
          rw [this, ← hteP]; exact hteB (hclP.trans h0))
        (fun h0 _ _ _ => by rw [hval0B (hclP.trans h0), hvalP])
        (fun l hl => by
          have hcv : h'.cur_vars = hPre.cur_vars := by cases hB; exact hfrB.cur_vars
          rw [hwvecB, hwstkB]; exact hwlpP l (hcv ▸ hl))
        (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 (by decide))
        (fun _ => by cases hB; rfl) (fun hne => absurd rfl hne) hm_oom'
    rw [Blocks.get_here]
    sym =>
      fsteps
      ftactic => exact hdone _ (by framecalc)
  · intro Js hJs
    exact sc_bt0_body_wp Γ hBt hp dst.toNat F0 F_cur hPre vsPre R Q X hbP hlenP hcoreP hmPre Js hJs

private theorem sc_wlp_push_bin {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec0 wstk0 wvec1 wstk1 : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (_hlit : lit < 2 * cv) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hsz1 : watchSize wvec1 lit = watchSize wvec0 lit + 1)
    (hpre1 : ∀ k < watchSize wvec0 lit,
      wstk1[watchOff wvec1 lit + k]? = wstk0[watchOff wvec0 lit + k]?)
    (hw0 : wstk1[watchOff wvec1 lit + watchSize wvec0 lit]? = some w0)
    (hoth : ∀ l < 2 * cv, l ≠ lit → watchSize wvec1 l = watchSize wvec0 l ∧
      ∀ k < watchSize wvec0 l, wstk1[watchOff wvec1 l + k]? = wstk0[watchOff wvec0 l + k]?) :
    ∀ l < 2 * cv, Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
      Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 l) (watchSize wvec0 l) := fun l hl => by
  by_cases he : l = lit
  · subst he; rw [hsz1]; exact fb_wlp_append_bin hpre1 (hs0 l hl) hw0 hbin
  · have h := hoth l hl he; rw [h.1]; exact fb_wlp_congr h.2

private theorem sc_pop_watch_restore_core {keep : Nat} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec0 wstk0 wvec1 wstk1 wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {l0 l1 : Nat}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (hs2 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk2 l (watchOff wvec2 l) (watchSize wvec2 l))
    (hl0 : l0 < 2 * cv) (hl1 : l1 < 2 * cv) (hs1 : watchSize wvec1 l0 = watchSize wvec0 l0 + 1)
    (hp1 : ∀ k < watchSize wvec0 l0, wstk1[watchOff wvec1 l0 + k]? = wstk0[watchOff wvec0 l0 + k]?)
    (hoth2 : ∀ l < 2 * cv, l ≠ l1 → watchSize wvec2 l = watchSize wvec1 l ∧
      ∀ k < watchSize wvec1 l, wstk2[watchOff wvec2 l + k]? = wstk1[watchOff wvec1 l + k]?)
    (hf2 : l1 < 2 * cv → watchSize wvec2 l1 = watchSize wvec1 l1 ∧
      ∀ k < watchSize wvec1 l1, wstk2[watchOff wvec2 l1 + k]? = wstk1[watchOff wvec1 l1 + k]?)
    (hoth3 : ∀ l < 2 * cv, l ≠ l0 →
      watchOff wvec3 l = watchOff wvec2 l ∧ watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?)
    (hsz3 : watchSize wvec3 l0 = watchSize wvec2 l0 - 1)
    (hpre3 : ∀ k < watchSize wvec2 l0 - 1,
      wstk3[watchOff wvec3 l0 + k]? = wstk2[watchOff wvec2 l0 + k]?) :
    ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk3 l (watchOff wvec3 l) (watchSize wvec3 l) := by
  have h2_0 : watchSize wvec2 l0 = watchSize wvec1 l0 ∧
      ∀ k < watchSize wvec1 l0, wstk2[watchOff wvec2 l0 + k]? = wstk1[watchOff wvec1 l0 + k]? := by
    by_cases he : l0 = l1
    · rw [he] at hl0 ⊢; exact hf2 hl1
    · exact hoth2 l0 hl0 he
  exact sweep_watchSliceLtOk_pop_bin hs0 hs2 hl0 ⟨by omega, fun k hk =>
    ((hpre3 k (by omega)).trans (h2_0.2 k (by omega))).trans (hp1 k hk)⟩ hoth3

private theorem sc_bin_branch_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec)
    {hp src dst : BitVec 64} {old_sz : BitVec 32} {mR : Mem 64} (Q : Post [i64]) (X : XPost)
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q)
    (vs0 : ArrVals) (hlen0 : ArrLensOk h collectSweepClauseArrs vs0)
    (hunw0 : ∀ a, a ∉ collectSweepClauseArrs → vs0 a = vs a)
    (hout0 : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vs0.arena[i]? = vs.arena[i]?)
    (hval0 : vs0.values = vs.values)
    (hwlp0 : vs0.watch_vec = vs.watch_vec ∧ vs0.watch_stk = vs.watch_stk)
    (hcore0 : SweepClauseCoreInv F0 F_cur dst.toNat h vs0) (l0 l1 : BitVec 32)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hq_ok : ∀ (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32)) (m' : Mem 64),
      let h' := (pushWatchHdr h wlen2 wu2).set_num_binary (h.num_binary + 1#64)
      let vs' := ((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
      DenseHdrBounds h' → ArrLensOk h' collectSweepClauseArrs vs' →
      SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l) =
        Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l)) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' → Q (0xFFFFFFFF#64, ()) m')
    (hmR : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs0 ⋆ R) mR) :
    wp Γ Q X (scBinBranchLocal hp l0 l1) mR := by
  have ⟨hb, _, hds, hsro, _⟩ := hctx
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hcv_le := hb.cur_vars_le; have hcv_bd : 2 * h.cur_vars.toNat ≤ 2 ^ 30 := by omega
  have hdst_cap : dst.toNat ≤ h.arena_cap.toNat := by have := hb.arena_len_le; omega
  have har0 : vs0.arena.length = h.arena_cap.toNat := hlen0 .arena (by decide)
  have hb0_p := sc_bv32_bin_watch_props (l := l1) (by omega)
  have hb1_p := sc_bv32_bin_watch_props (l := l0) (by omega)
  have hsl0 := hcore0.watch_slices
  dsimp only [scBinBranchLocal]
  sym =>
    fsteps
    fcall (pushWatchSweepSpec_of_spec hPush)
    · ftactic =>
        rename_i ok1 wvec1 wstk1 wsort1 wlen1 wu1 m1 hwb1 hlen1 hlay1 hoth1 hok1t hok1f
        let h1 := pushWatchHdr h wlen1 wu1
        let vs1 := ((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
        have hsl1 := sweep_watchSliceLtOk_push_bin hsl0 hl0_lt hl1_lt hcv_bd hent hoth1
          (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok1t ht; ⟨ha, hb, hc, hd⟩)
          (fun hf hl => (hok1f hf).1 hl)
        have hcore1 : SweepClauseCoreInv F0 F_cur dst.toNat h1 vs1 :=
          sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0 (fun _ _ => rfl)
            (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
            rfl rfl rfl rfl rfl rfl (by cases h; exact hlay1) (by cases h; exact hsl1)
        have hwlp1 : ∀ l < 2 * h.cur_vars.toNat,
            Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l) =
            Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
              (watchSize vs0.watch_vec l) := fun l hl => by
          by_cases hok : ok1 = true
          · obtain ⟨_, _, hs1, hp1, hw1, _⟩ := hok1t hok
            exact sc_wlp_push_bin hsl0 hl0_lt hb0_p.1 hs1 hp1 hw1 hoth1 l hl
          · have hf : ok1 = false := Bool.eq_false_iff.mpr hok
            by_cases he : l = l0.toNat
            · subst he; have hs := (hok1f hf).1 hl0_lt; rw [hs.1]; exact fb_wlp_congr hs.2
            · have hs := hoth1 l hl he; rw [hs.1]; exact fb_wlp_congr hs.2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hok1_t : ok1 = true := by assumption
              sym =>
                fcall (pushWatchSweepSpec_of_spec hPush)
                · ftactic =>
                    rename_i ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2 hwb2 hlen2 hlay2 hoth2 hok2t hok2f
                    have hsl2 := sweep_watchSliceLtOk_push_bin hsl1 hl1_lt hl0_lt hcv_bd
                      (sc_entails_swap2 hent) hoth2
                      (fun ht => let ⟨ha, _, hb, hc, hd, _⟩ := hok2t ht; ⟨ha, hb, hc, hd⟩)
                      (fun hf hl => (hok2f hf).1 hl)
                    have hw12_len : pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2 =
                        pushWatchHdr h wlen2 wu2 := by cases h; rfl
                    have hvs12 :
                        ((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort
                          wsort1).set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) =
                        (((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2) := by
                      cases vs0; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok2_t : ok2 = true := by assumption
                          obtain ⟨_, _, hs2, hp2, hw2, _⟩ := hok2t hok2_t
                          have hwlp2 : ∀ l < 2 * h.cur_vars.toNat,
                              Arena.arenaWatchLargePairs wstk2 (watchOff wvec2 l)
                                (watchSize wvec2 l) =
                              Arena.arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
                                (watchSize vs0.watch_vec l) := fun l hl =>
                            (sc_wlp_push_bin hsl1 hl1_lt hb1_p.1 hs2 hp2 hw2 hoth2 l hl).trans
                              (hwlp1 l hl)
                          sym =>
                            fsteps
                            ftactic =>
                              rw [hw12_len, hvs12] at hlen2
                              have hnb_eq : (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2
                                  wu2).set_num_binary (h.num_binary + 1#64) =
                                (pushWatchHdr h wlen2 wu2).set_num_binary
                                  (h.num_binary + 1#64) := by cases h; rfl
                              have hcF : (pushWatchHdr h wlen2 wu2).CfgEq
                                  ((pushWatchHdr h wlen2 wu2).set_num_binary
                                    (h.num_binary + 1#64)) := by cases h; rfl
                              have hcoreF : SweepClauseCoreInv F0 F_cur dst.toNat
                                  ((pushWatchHdr h wlen2 wu2).set_num_binary (h.num_binary + 1#64))
                                  (((vs0.set .watch_vec wvec2).set .watch_stk wstk2).set
                                    .wsort wsort2) :=
                                sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0
                                  (fun _ _ => rfl) (by cases h; rfl) (by cases h; rfl)
                                  (by cases h; rfl) (by cases h; rfl) rfl rfl rfl rfl rfl rfl
                                  (by cases h; exact hlay2) (by cases h; exact hsl2)
                              exact hq_ok wlen2 wu2 wvec2 wstk2 wsort2 _
                                (denseHdrBounds_set_num_binary
                                  (denseHdrBounds_pushWatch hb (hw12_len ▸ hwb2))
                                  (h.num_binary + 1#64))
                                (arrLensOk_subset_congr_hdr hcF (List.Subset.refl _) hlen2)
                                hcoreF hwlp2
                                (by
                                  rw [← ArrSet.congr_hdr hcF (as := collectSweepClauseArrs),
                                    ← hvs12, ← hnb_eq]; framecalc)
                      · ftactic =>
                          have hok2_f : ok2 = false := by assumption
                          have hsz_l0 : 1 ≤ watchSize wvec2 l0.toNat := by
                            obtain ⟨_, _, hs1, _, _⟩ := hok1t hok1_t
                            have hs2 : watchSize wvec2 l0.toNat = watchSize wvec1 l0.toNat := by
                              by_cases h01 : l0.toNat = l1.toNat
                              · rw [h01] at hl0_lt ⊢; exact ((hok2f hok2_f).1 hl0_lt).1
                              · exact (hoth2 l0.toNat hl0_lt h01).1
                            rw [hs2, hs1]; omega
                          sym =>
                            fcall (popWatchSweepSpec_of_spec hPop)
                            · ftactic =>
                                rename_i wvec3 wstk3 wu3 m3 hlen3 hlay3 hoth3 _ hsz3 hpre3
                                have h2_3 : ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2
                                    wu2).set_wusable wu3) = pushWatchHdr h wlen2 wu3 := by
                                  cases h; rfl
                                have hvs23 :
                                    ((((((((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set
                                      .wsort wsort1).set .watch_vec wvec2).set .watch_stk
                                      wstk2).set .wsort wsort2).set .watch_vec wvec3).set
                                      .watch_stk wstk3) =
                                    (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                      .wsort wsort2) := by cases vs0; rfl
                                have hsl3 := sc_pop_watch_restore_core hsl0 hsl2 hl0_lt hl1_lt
                                  (hok1t hok1_t).2.2.1 (hok1t hok1_t).2.2.2.1 hoth2
                                  (hok2f hok2_f).1 hoth3 hsz3 hpre3
                                have hwlp3 : ∀ l < 2 * h.cur_vars.toNat,
                                    Arena.arenaWatchLargePairs wstk3 (watchOff wvec3 l)
                                      (watchSize wvec3 l) =
                                    Arena.arenaWatchLargePairs vs0.watch_stk
                                      (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) := by
                                  intro l hl
                                  have hs2_all : ∀ q < 2 * h.cur_vars.toNat,
                                      watchSize wvec2 q = watchSize wvec1 q ∧
                                      ∀ k < watchSize wvec1 q,
                                        wstk2[watchOff wvec2 q + k]? =
                                          wstk1[watchOff wvec1 q + k]? := fun q hq => by
                                    by_cases hq1 : q = l1.toNat
                                    · rw [hq1] at hq ⊢; exact (hok2f hok2_f).1 hq
                                    · exact hoth2 q hq hq1
                                  by_cases hl0' : l = l0.toNat
                                  · rw [hl0'] at hl ⊢
                                    obtain ⟨_, _, hs1, hp1, _⟩ := hok1t hok1_t
                                    have hsz2 : watchSize wvec2 l0.toNat =
                                        watchSize wvec1 l0.toNat := (hs2_all l0.toNat hl).1
                                    have hsz3_w : watchSize wvec3 l0.toNat =
                                        watchSize wvec2 l0.toNat - 1 := hsz3
                                    have hsz1_w : watchSize wvec1 l0.toNat =
                                        watchSize vs0.watch_vec l0.toNat + 1 := hs1
                                    rw [show watchSize wvec3 l0.toNat =
                                        watchSize vs0.watch_vec l0.toNat by omega]
                                    have hpre3_c : ∀ k < watchSize wvec2 l0.toNat - 1,
                                        wstk3[watchOff wvec3 l0.toNat + k]? =
                                          wstk2[watchOff wvec2 l0.toNat + k]? := hpre3
                                    exact fb_wlp_congr fun k hk =>
                                      ((hpre3_c k (by omega)).trans
                                        ((hs2_all l0.toNat hl).2 k (by omega))).trans (hp1 k hk)
                                  · obtain ⟨_, hsz3', hpre3'⟩ := hoth3 l hl hl0'
                                    have hsz3'' : watchSize wvec3 l = watchSize wvec2 l := hsz3'
                                    have hsz2'' : watchSize wvec2 l = watchSize wvec1 l :=
                                      (hs2_all l hl).1
                                    have hpre3'' : ∀ k < watchSize wvec2 l,
                                        wstk3[watchOff wvec3 l + k]? =
                                          wstk2[watchOff wvec2 l + k]? := hpre3'
                                    refine (?_ : Arena.arenaWatchLargePairs wstk3
                                        (watchOff wvec3 l) (watchSize wvec3 l) =
                                      Arena.arenaWatchLargePairs wstk1
                                        (watchOff wvec1 l) (watchSize wvec1 l)).trans (hwlp1 l hl)
                                    rw [hsz3'', hsz2'']
                                    exact fb_wlp_congr fun k hk =>
                                      (hpre3'' k (by rw [hsz2'']; exact hk)).trans
                                        ((hs2_all l hl).2 k hk)
                                have hwb3 : WatchHdrBounds (pushWatchHdr h wlen2 wu3) :=
                                  ⟨hwb2.max_vars_lt, hwb2.wcap_lt, hwb2.cur_vars_le, hwb2.wlen_le⟩
                                let vs3 := (((vs0.set .watch_vec wvec3).set .watch_stk wstk3).set
                                  .wsort wsort2)
                                have hcore3 : SweepClauseCoreInv F0 F_cur dst.toNat
                                    (pushWatchHdr h wlen2 wu3) vs3 :=
                                  sweepClauseCoreInv_with_ar_watch hcore0 hdst_cap har0 har0
                                    (fun _ _ => rfl) (by cases h; rfl) (by cases h; rfl)
                                    (by cases h; rfl) (by cases h; rfl) rfl rfl rfl rfl rfl rfl
                                    (by cases h; exact hlay3) (by cases h; exact hsl3)
                                rw [h2_3, hvs23] at hlen3
                                have hm3' : (Eq ((pushWatchHdr h wlen2 wu3).At hp) ⋆
                                    ArrSet (pushWatchHdr h wlen2 wu3) collectSweepClauseArrs vs3 ⋆
                                    R) m3 := by
                                  rw [← h2_3]; dsimp only [vs3]; rw [← hvs23]; framecalc using hm
                                exact sc_bt0_oom_group_wp Γ hBt Q X hctx
                                  (collectSweepHdrFrame_pushWatch h wlen2 wu3)
                                  (denseHdrBounds_pushWatch hb hwb3) hlen3
                                  (fun a ha => (sc_unw_watch ha).trans (hunw0 a ha))
                                  hout0 hcore3 (by cases h; rfl) (by cases h; rfl) hval0
                                  (fun l hl => by
                                    rw [← hwlp0.1, ← hwlp0.2]; cases h; exact hwlp3 l hl)
                                  hm3'
                            · ftactic => exact hlay2
                            · ftactic => exact hl0_lt
                            · ftactic => exact hsz_l0
                · ftactic => exact hlay1
          · ftactic =>
              have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 collectSweepClauseArrs vs1 ⋆ R) m1 := by
                framecalc
              exact sc_bt0_oom_group_wp Γ hBt Q X hctx
                (collectSweepHdrFrame_pushWatch h wlen1 wu1)
                (denseHdrBounds_pushWatch hb hwb1) hlen1
                (fun a ha => (sc_unw_watch ha).trans (hunw0 a ha))
                hout0 hcore1 (by cases h; rfl) (by cases h; rfl) hval0
                (fun l hl => by rw [← hwlp0.1, ← hwlp0.2]; cases h; exact hwlp1 l hl) hm1'
    · ftactic => exact denseHdrBounds_to_watch hb
    · ftactic => exact hcore0.watch_layout

private theorem sc_bin_rsn_wp (Γ : Env) (hp src : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) (hb : DenseHdrBounds h)
    (hlen : ArrLensOk h collectSweepClauseArrs vs) (arL : List (BitVec 32)) (l0 l1 : BitVec 32)
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (h_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32) (mL : Mem 64)
    (hm_ar : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mL)
    (Js : Cont [])
    (hJs : ∀ mR, (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason
          (scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1)) ⋆ R) mR → Js () mR) :
    wp Γ Q X (scBinRsnAfterLd src h.cur_vars l0 l1 (Js, ()) (hp + 88#64)) mL := by
  let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
  have hrs_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have hcv_le := hb.cur_vars_le
  have hv0_lt : (l0 >>> 1#32).toNat < h.cur_vars.toNat := by rw [lit_ushiftRight_one]; omega
  have hv1_lt : (l1 >>> 1#32).toNat < h.cur_vars.toNat := by rw [lit_ushiftRight_one]; omega
  have hrs0_lt : (l0 >>> 1#32).toNat < vs.reason.length := by omega
  have hrs1_lt : (l1 >>> 1#32).toNat < vs.reason.length := by omega
  have hmemR : (Eq (h.At hp) ⋆ array (t := i32) h.reason vs.reason ⋆
      (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mL := by
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup] at hm_ar
    simp only [arrset_simp] at hm_ar; framecalc using hm_ar
  have hpackR : ∀ (rsns' : List (BitVec 32)) (mX : Mem 64),
      (ScHdrBox hp h ⋆ array (t := i32) h.reason rsns' ⋆
        (ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
        ((vs.set .arena arL).set .reason rsns') ⋆ R) mX := fun rsns' mX hmX => by
    have hre : ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason)) (vs.set .arena arL) =
        ArrSet h (collectSweepClauseArrs.filter (· ≠ .reason))
          ((vs.set .arena arL).set .reason rsns') :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .reason := by
          simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
        exact (ArrVals.get_set_ne _ hne _).symm
    rw [ArrSet.extract_filter (a := .reason) (by decide) collectSweepClauseArrs_nodup, ← hre]
    simp only [arrset_simp]; rw [scHdrBox_eq] at hmX; framecalc using hmX
  clear hm_ar
  have hrs0_lt' : l0.toNat / 2 < vs.reason.length := by rw [← lit_ushiftRight_one]; exact hrs0_lt
  have hrs1_lt' : l1.toNat / 2 < vs.reason.length := by rw [← lit_ushiftRight_one]; exact hrs1_lt
  have h_iff : ∀ {v : Nat} (hv : v < vs.reason.length),
      (v < h.cur_vars.toNat ∧ (vs.reason[v]?.getD 0xFFFFFFFF#32).toNat = src.toNat) ↔
      (v < h.cur_vars.toNat ∧ BitVec.setWidth 64 (vs.reason[v]'hv) = src) := fun {v} hv => by
    rw [List.getElem?_eq_getElem hv, Option.getD_some]
    have hlt64 : (vs.reason[v]'hv).toNat < 2 ^ 64 :=
      Nat.lt_trans (vs.reason[v]'hv).isLt (by decide)
    exact ⟨fun ⟨a, b⟩ => ⟨a, BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]; exact b)⟩,
      fun ⟨a, b⟩ => ⟨a, by
        have ht := congrArg BitVec.toNat b
        rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at ht⟩⟩
  have hc0_iff := h_iff hrs0_lt'; have hc1_iff := h_iff hrs1_lt'
  have hv0_div : l0.toNat / 2 < h.cur_vars.toNat := by rw [← lit_ushiftRight_one]; exact hv0_lt
  have hv1_div : l1.toNat / 2 < h.cur_vars.toNat := by rw [← lit_ushiftRight_one]; exact hv1_lt
  dsimp only [scBinRsnAfterLd]
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← scHdrBox_eq] at hmemR
      refine wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
          ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) ?_ ?_
      · intro _ mR hmR; rw [Blocks.get_here]; sym => fsteps; ftactic => exact hmR
      · intro Js_mid _
        refine wp_join0 (fun mE => mE = mL ∧
            ¬ (l0.toNat / 2 < h.cur_vars.toNat ∧
              (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat)) ?_ ?_
        · rintro Js_1 mE ⟨rfl, hcond0⟩
          rw [Blocks.get_here]
          refine wp_join0 (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs
              ((vs.set .arena arL).set .reason rsnsBin) ⋆ R) mR) ?_ ?_
          · intro _ mR hmR; rw [Blocks.get_here]; sym => fsteps; ftactic => exact hmR
          · intro Js_fin _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcond1 := hc1_iff.mpr ⟨hv1_div, by assumption⟩
                  have hbin_eq : rsnsBin = vs.reason.set (l1.toNat / 2)
                      ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
                    dsimp only [rsnsBin, scBinRsn]
                    rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_left hcond1]
                  have hidx1 : (BitVec.setWidth 64 (l1 >>> 1#32) * 4#64).toNat / 4 =
                      l1.toNat / 2 := sc_lshr1_mul4_div4 l1
                  rw [hbin_eq]; refine hpackR _ _ ?_; rw [← hidx1]; framecalc
              · ftactic =>
                  have hcond1 : ¬ (l1.toNat / 2 < h.cur_vars.toNat ∧
                      (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
                    fun h => absurd (hc1_iff.mp h).2 (by assumption)
                  have hbin_eq : rsnsBin = vs.reason := by
                    dsimp only [rsnsBin, scBinRsn]
                    rw [ite_eq_right h_rsn, ite_eq_right hcond0, ite_eq_right hcond1]
                  rw [hbin_eq]; exact hpackR _ _ hmemR
        · intro Js_1 _
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hcond0 := hc0_iff.mpr ⟨hv0_div, by assumption⟩
                have hbin_eq : rsnsBin = vs.reason.set (l0.toNat / 2)
                    ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
                  dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_right h_rsn, ite_eq_left hcond0]
                have hidx0 : (BitVec.setWidth 64 (l0 >>> 1#32) * 4#64).toNat / 4 =
                    l0.toNat / 2 := sc_lshr1_mul4_div4 l0
                rw [hbin_eq]; refine hpackR _ _ ?_; rw [← hidx0]; framecalc
            · ftactic => exact ⟨rfl, fun h => absurd (hc0_iff.mp h).2 (by assumption)⟩

private theorem sc_loop_end_eq {i : Nat} {old_sz : BitVec 32}
    (hle : i ≤ old_sz.toNat) (hnlt : ¬ i % 2 ^ 32 < old_sz.toNat) : i = old_sz.toNat := by
  have hm := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle old_sz.isLt); omega

private theorem sc_bv32_ofNat_eq {n k : Nat} {old_sz : BitVec 32}
    (hle : n ≤ old_sz.toNat) (hk : k < 2 ^ 32) (he : BitVec.ofNat 32 n = BitVec.ofNat 32 k) :
    n = k := by
  have h32 := Nat.lt_of_le_of_lt hle old_sz.isLt
  simpa [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt hk] using congrArg BitVec.toNat he

public theorem kissat_sparse_sweep_clause_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec) :
    ∀ xs m Q X, sparseSweepClauseSpec xs m Q X →
      Func.wp Γ kissat_sparse_sweep_clause_body xs m Q X := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hlen, hds, _hsz3, hsro, hdm, hlits0, hcore, horig, hm, hQ0⟩
  have hQ : ScPost h F0 F_cur vs R hp src dst old_sz Q :=
    fun r h' vs' m' ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18⟩ hm' =>
      hQ0 r h' vs' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hm'
  have hctx : ScCtx hp src dst old_sz h F0 F_cur vs R Q :=
    ⟨hb, hlen, hds, hsro, hdm, hcore, horig, hQ⟩
  have hdb : dimacsBound = 2 ^ 28 := rfl; have hcv_le := hb.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 ^ 29 := by have := hb.max_vars_lt; omega
  have hac_lt : h.arena_cap.toNat < 2 ^ 29 := by have := hb.arena_cap_lt; omega
  have hal_le := hb.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hlv_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hva_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  let sweepRoot4 : List ArrayFieldTag := [.arena, .flags, .level, .values]
  let sweepRootRest : List ArrayFieldTag := collectSweepClauseArrs.filter (· ∉ sweepRoot4)
  have hsub4 : sweepRoot4 ⊆ collectSweepClauseArrs := by decide
  have hnd4 : sweepRoot4.Nodup := by decide
  have pack4 : ∀ (arL : List (BitVec 32)) (mX : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mX →
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs (vs.set .arena arL) ⋆ R) mX :=
    fun arL mX hmX => by
      have hrest_eq : ArrSet h sweepRootRest vs = ArrSet h sweepRootRest (vs.set .arena arL) :=
        ArrSet.congr_vals fun a ha => by
          have hmem : a ∉ sweepRoot4 := by
            simpa only [sweepRootRest, List.mem_filter, decide_eq_true_eq] using
              (List.mem_filter.mp ha).2
          exact (ArrVals.get_set_ne vs (fun e : a = .arena => hmem (by rw [e]; decide)) arL).symm
      rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4, ← hrest_eq]
      simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrset_simp]; framecalc using hmX
  have hm_carve : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i8) h.values vs.values ⋆ (ArrSet h sweepRootRest vs ⋆ R)) m := by
    rw [ArrSet.carve sweepRoot4 hsub4 collectSweepClauseArrs_nodup hnd4] at hm
    simp only [sweepRoot4, ArrSet.cons, ArrSet.nil, arrset_simp] at hm; framecalc using hm
  clear hm hQ0
  let SweepInv : (Nat × Nat) → Mem 64 → Prop := fun (new_sz, i) mL =>
    new_sz ≤ i ∧ i ≤ old_sz.toNat ∧
    ∃ arL : List (BitVec 32), ScLoopRel h vs src.toNat dst.toNat arL new_sz i ∧
      (ScHdrBox hp h ⋆ array (t := i32) h.arena arL ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i8) h.values vs.values ⋆
        (ArrSet h sweepRootRest vs ⋆ R)) mL
  have hsrc_lt : src.toNat < vs.arena.length := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← scHdrBox_eq] at hm_carve
      refine wp_while_state (ts := [i32, i32])
        (fun (new_sz, i) => (BitVec.ofNat 32 new_sz, BitVec.ofNat 32 i, ()))
        (fun (_, i) => old_sz.toNat - i) SweepInv ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            exact hJ (0, 0) m ⟨Nat.zero_le _, Nat.zero_le _, vs.arena,
              ⟨har_len, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
                List.nil_sublist _, fun _ hm => by simp at hm⟩, hm_carve⟩
      · intro J ⟨new_sz, i⟩ mL ⟨hnz_i, hi_le, arL, hrel, hmL⟩ hJ
        have harL := hrel.1
        have hs_ag : arL[src.toNat + 3 + i]? = vs.arena[src.toNat + 3 + i]? :=
          hrel.2.1 _ (Or.inr (by omega))
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i < old_sz.toNat := by
                have hm := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le old_sz.isLt)
                have hc : i % 2 ^ 32 < old_sz.toNat := by assumption
                omega
              have hi32 : i < 2 ^ 32 := Nat.lt_trans hi_lt old_sz.isLt
              have hnz32 : new_sz < 2 ^ 32 := Nat.lt_of_le_of_lt hnz_i hi32
              have hs_orig_lt : src.toNat + 3 + i < vs.arena.length := by omega
              have hs_eq : arL[src.toNat + 3 + i]'(by omega) =
                  vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                rw [List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem hs_orig_lt] at hs_ag
                exact Option.some.inj hs_ag
              have hs_eq' : arL[src.toNat + i + 3]'(by omega) =
                  vs.arena[src.toNat + 3 + i]'hs_orig_lt := by
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs_eq
              have hlit_lt := hlits0 i hi_lt
              rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some] at hlit_lt
              have hv_lt' : (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat <
                  h.cur_vars.toNat := by rw [hs_eq', lit_ushiftRight_one]; omega
              have hlvl_lt :
                  (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat < vs.level.length := by
                rw [hlv_len]; omega
              have hfl_lt :
                  (arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat < vs.flags.length := by
                rw [hfl_len]; omega
              have hval_lt : (arL[src.toNat + i + 3]'(by omega)).toNat < vs.values.length := by
                rw [hva_len, hs_eq']; omega
              have hs_lit_eq : (arL[src.toNat + i + 3]'(by omega)).toNat =
                  (vs.arena[src.toNat + 3 + i]'hs_orig_lt).toNat := congrArg BitVec.toNat hs_eq'
              have hlit_lt' :
                  (vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some]; exact hlit_lt
              have hdom := hcore.trail_inv.vals_domain (arL[src.toNat + i + 3]'(by omega)).toNat
                (by rw [hs_lit_eq]; exact hlit_lt)
              rw [List.getElem?_eq_getElem hval_lt, Option.getD_some] at hdom
              have hval_get :
                  vs.values[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat]?.getD 0#8 =
                    vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt := by
                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some, ← hs_lit_eq,
                  List.getElem?_eq_getElem hval_lt, Option.getD_some]
              have hlvl_get :
                  vs.level[(vs.arena[src.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32 =
                    vs.level[(arL[src.toNat + i + 3]'(by omega) >>> 1#32).toNat]'hlvl_lt := by
                rw [List.getElem?_eq_getElem hs_orig_lt, Option.getD_some, ← hs_lit_eq,
                  ← lit_ushiftRight_one, List.getElem?_eq_getElem hlvl_lt, Option.getD_some]
              refine wp_join_state1 (t := i32) (fun nsz => BitVec.ofNat 32 nsz)
                (fun nsz m2 => SweepInv (nsz, i + 1) m2) ?_ ?_
              · intro Js_next nsz m2 hInv2; rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps
                  ftactic =>
                    rw [show BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) from
                      (BitVec.ofNat_add _ _).symm]
                    exact hJ (nsz, i + 1) m2 (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i)) hInv2
              · intro Js_next _
                refine wp_join0 (fun m1 => m1 = mL) ?_ ?_
                · intro Js_else m1 hm1; subst m1; rw [Blocks.get_here]; dsimp only
                  refine wp_join0 (fun m2 => m2 = mL) ?_ ?_
                  · intro Js_keep m2 hm2; subst m2; rw [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        let lit := vs.arena[src.toNat + 3 + i]'hs_orig_lt
                        have hstep := sc_step_keep_gen hsro har_len hal_le hds hi_lt hnz_i
                          hrel.1 hrel.2.1 hrel.2.2.1 hrel.2.2.2.1 hrel.2.2.2.2
                          (List.getElem?_eq_getElem hs_orig_lt) hlit_lt
                        let ar' := arL.set (dst.toNat + 3 + new_sz) lit
                        have h_idx :
                            ((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) * 4).toNat /
                              4 = dst.toNat + 3 + new_sz :=
                          sc_dst_add3_mul4_div4 hnz32 (by omega)
                        have har'_eq :
                            arL.set (((dst + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 new_sz)) *
                              4).toNat / 4) (arL[src.toNat + i + 3]'(by omega)) = ar' := by
                          dsimp only [ar', lit]; rw [h_idx, hs_eq']
                        rw [show (BitVec.ofNat 32 new_sz).toNat + BitVec.toNat (1 : BitVec 32) =
                            new_sz + 1 by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnz32]; rfl]
                        refine ⟨by omega, by omega, ar', hstep, ?_⟩; rw [← har'_eq]; framecalc
                  · intro Js_keep _
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic =>
                          have hn_rsn : vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                          exact sc_q_sat_early hctx (Or.inl (by
                            rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]; exact hn_rsn))
                            (by omega) hrel (pack4 arL mL hmL)
                      · ftactic => rfl
                      · ftactic => rfl
                · intro Js_else _
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlvl0 : vs.level[(arL[src.toNat + i + 3]'(by omega) >>>
                            1#32).toNat]'hlvl_lt = 0#32 := by assumption
                        have hc : BitVec.slt 0#32 (BitVec.signExtend 32
                            vs.values[arL[src.toNat + i + 3].toNat]) = true := by assumption
                        have hval1 := (sc_bv8_dom_gt0 hdom).mp (by simpa only using hc)
                        exact sc_q_sat_early hctx (Or.inr ⟨i, hi_lt, by omega,
                          by rw [hlvl_get, hlvl0]; rfl, hval_get.trans hval1⟩)
                          (by omega) hrel (pack4 arL mL hmL)
                    · ftactic =>
                        have hlvl0 : vs.level[(arL[src.toNat + i + 3]'(by omega) >>>
                            1#32).toNat]'hlvl_lt = 0#32 := by assumption
                        have hc_f : BitVec.slt 0#32 (BitVec.signExtend 32
                            vs.values[arL[src.toNat + i + 3].toNat]) = false := by assumption
                        have hc_ne : ¬ BitVec.signExtend 32
                            (vs.values[arL[src.toNat + i + 3].toNat]) = 0#32 := by assumption
                        have hbv_gt : BitVec.slt 0#32 (BitVec.signExtend 32
                            (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt)) ≠
                            true := fun ht =>
                          Bool.false_ne_true ((by simpa only using hc_f : _ = false).symm.trans ht)
                        have hbv_ne : BitVec.signExtend 32
                            (vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt) ≠
                            0#32 := fun he => hc_ne (by simpa only using he)
                        have hval_ff :
                            vs.values[(arL[src.toNat + i + 3]'(by omega)).toNat]'hval_lt =
                              0xFF#8 := by
                          rcases hdom with h0 | h1 | hff
                          · exact absurd (h0 ▸ rfl) hbv_ne
                          · exact absurd (h1 ▸ rfl) hbv_gt
                          · exact hff
                        have hsd := sc_step_drop_gen hsro har_len hal_le hi_lt hrel.2.2.2.1
                          hrel.2.2.2.2 ⟨hlit_lt', by rw [hlvl_get, hlvl0]; rfl,
                            hval_get.trans hval_ff⟩
                        exact ⟨by omega, by omega, arL,
                          ⟨hrel.1, hrel.2.1, hrel.2.2.1, hsd.1, hsd.2⟩, hmL⟩
                    · ftactic => rfl
                    · ftactic => rfl
          · ftactic =>
              have hi_eq := sc_loop_end_eq hi_le (by assumption); subst hi_eq
              have hnz0 := sc_bv32_ofNat_eq (k := 0) hnz_i (by decide) (by assumption); subst hnz0
              refine wp_join0 (fun mBt => ∃ hB vsB,
                ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hB vsB mBt) ?_ ?_
              · rintro Js mBt ⟨hB, vsB, hok⟩
                rw [Blocks.get_here]; sym => fsteps; ftactic => exact sc_unsat_of_bt0 hctx hrel hok
              · intro Js hJs
                exact sc_bt0_body_wp Γ hBt hp dst.toNat F0 F_cur h (vs.set .arena arL) R Q X hb
                  (arrLensOk_set hlen .arena arL hrel.1)
                  (sweepClauseCoreInv_set_arena hcore (by omega) har_len hrel.1
                    (fun k hk => hrel.2.1 k (Or.inl (by omega))))
                  (pack4 arL mL hmL) Js hJs
          · ftactic =>
              have hi_eq := sc_loop_end_eq hi_le (by assumption); subst hi_eq
              have hnz1 := sc_bv32_ofNat_eq (k := 1) hnz_i (by decide) (by assumption); subst hnz1
              have har_bd : dst.toNat + 3 < arL.length := by omega
              refine wp_join0 (fun mBt => ∃ hB vsB,
                ScBt0Ok F0 F_cur dst.toNat h (vs.set .arena arL) R hp hB vsB mBt) ?_ ?_
              · rintro Js mBt ⟨hB, vsB, hok⟩; rw [Blocks.get_here]
                exact sc_unit_after_bt_wp Γ hAssign hp Q X h hB vsB R (arL[dst.toNat + 3]'har_bd)
                  (sc_unit_of_bt0 hctx hnz_i hrel har_bd hok)
              · intro Js hJs
                exact sc_bt0_body_wp Γ hBt hp dst.toNat F0 F_cur h (vs.set .arena arL) R Q X hb
                  (arrLensOk_set hlen .arena arL hrel.1)
                  (sweepClauseCoreInv_set_arena hcore (by omega) har_len hrel.1
                    (fun k hk => hrel.2.1 k (Or.inl (by omega))))
                  (pack4 arL mL hmL) Js hJs
          · ftactic =>
              have hi_eq := sc_loop_end_eq hi_le (by assumption); subst hi_eq
              have hnz2 := sc_bv32_ofNat_eq (k := 2) hnz_i (by decide) (by assumption); subst hnz2
              obtain ⟨har_bd0, har_bd1, hlen0, hl0_lt, hl1_lt, hout0, hent01, hcoreBin, hbin_ok⟩ :=
                sc_bin_prepare_and_ok hctx hnz_i hrel
              let l0 := arL[dst.toNat + 3]?.getD 0#32; let l1 := arL[dst.toNat + 4]?.getD 0#32
              have hl0_eq_g : l0 = arL[dst.toNat + 3]'har_bd0 := by
                dsimp only [l0]; rw [List.getElem?_eq_getElem har_bd0, Option.getD_some]
              have hl1_eq_g : l1 = arL[dst.toNat + 4]'har_bd1 := by
                dsimp only [l1]; rw [List.getElem?_eq_getElem har_bd1, Option.getD_some]
              let rsnsBin := scBinRsn vs.arena src h.cur_vars.toNat vs.reason l0 l1
              let vs0 := (vs.set .arena arL).set .reason rsnsBin
              refine wp_join0
                (fun mR => (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs0 ⋆ R) mR) ?_ ?_
              · intro Js mR hmR; rw [Blocks.get_here]
                have hcall := sc_bin_branch_wp Γ hBt hPush hPop Q X hctx vs0 hlen0
                  (fun a ha =>
                    (arrVals_get_set_ne_of_not_mem (b := .reason) ha (by decide) _).trans
                      (arrVals_get_set_ne_of_not_mem (b := .arena) ha (by decide) _))
                  hout0 rfl ⟨rfl, rfl⟩ hcoreBin l0 l1 hl0_lt hl1_lt hent01 hbin_ok hmR
                rw [hl0_eq_g, hl1_eq_g] at hcall; exact hcall
              · intro Js hJs
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
                        have hc : ¬ vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                        rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]; exact hc
                      have hcall := sc_bin_rsn_wp Γ hp src h vs R Q X hb hlen arL l0 l1 hl0_lt
                        hl1_lt h_rsn mL (pack4 arL mL hmL) Js hJs
                      rw [hl0_eq_g, hl1_eq_g] at hcall; exact hcall
                  · ftactic =>
                      have hn_rsn : (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 := by
                        have hc : vs.arena[src.toNat] &&& 2097152#32 = 0#32 := by assumption
                        rw [List.getElem?_eq_getElem hsrc_lt, Option.getD_some]; exact hc
                      have hbin_eq : rsnsBin = vs.reason := by
                        dsimp only [rsnsBin, scBinRsn]; rw [ite_eq_left hn_rsn]
                      dsimp only [vs0]; rw [hbin_eq]; exact pack4 arL mL hmL
          · ftactic =>
              have hi_eq := sc_loop_end_eq hi_le (by assumption); subst hi_eq
              have hnz3 : 3 ≤ new_sz := by
                have h0 : BitVec.ofNat 32 new_sz ≠ 0#32 := by assumption
                have h1 : BitVec.ofNat 32 new_sz ≠ 1#32 := by assumption
                have h2 : BitVec.ofNat 32 new_sz ≠ 2#32 := by assumption
                match new_sz, h0, h1, h2 with
                | 0, h, _, _ => exact absurd rfl h
                | 1, _, h, _ => exact absurd rfl h
                | 2, _, _, h => exact absurd rfl h
                | n + 3, _, _, _ => exact Nat.le_add_left 3 n
              exact sc_q_keep hctx hnz3 hnz_i hrel (pack4 arL mL hmL)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
