/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitPost
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitBfs
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduce_literal
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.kissat_transitive_reduce_literal`)

Proves `kissat_transitive_reduce_literal_wp_ctx` (`TransLitCtxOk Ctx` ->
`transitiveReduceLiteralCtxSpec Ctx`) and `kissat_transitive_reduce_literal_wp` (`EmpCtx` ->
`Spec.Transitive.transitiveReduceLiteralSpec`) for
`Src.Transitive.kissat_transitive_reduce_literal_body` via FrameCalc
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

private theorem litMem_hdr_ant_sz (hp : BitVec 64) (h : FullHdr) (as' : BitVec 64)
    (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    LitMem hp (h.set_ant_sz as') vs R_ctx R =
      (Eq ((h.set_ant_sz as').toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  unfold LitMem
  have hr : ArrSet (h.set_ant_sz as') transLitRestArrs vs = ArrSet h transLitRestArrs vs := by
    cases h; rfl
  rw [hr]; rfl

private theorem litMem_set_flags (hp : BitVec 64) (h h_u : FullHdr)
    (wu' tc' : BitVec 64) (heq : h = (h_u.set_wusable wu').set_trans_cnt tc')
    (vs : ArrVals) (fl' : List (BitVec 32)) (R_ctx R : Mem 64 → Prop) :
    LitMem hp h (vs.set .flags fl') R_ctx R =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_u.values vs.values ⋆
        array (t := i32) h_u.flags fl' ⋆ array (t := i32) h_u.trail vs.trail ⋆
        array (t := i32) h_u.watch_vec vs.watch_vec ⋆
        array (t := i32) h_u.watch_stk vs.watch_stk ⋆
        ArrSet h_u transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  unfold LitMem
  have hr : ArrSet h transLitRestArrs (vs.set .flags fl') = ArrSet h_u transLitRestArrs vs := by
    rw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs)
      (a := .flags) (by decide) fl']
    rw [heq]; cases h_u; rfl
  have h1 : h.values = h_u.values := by rw [heq]; rfl
  have h2 : h.flags = h_u.flags := by rw [heq]; rfl
  have h3 : h.trail = h_u.trail := by rw [heq]; rfl
  have h4 : h.watch_vec = h_u.watch_vec := by rw [heq]; rfl
  have h5 : h.watch_stk = h_u.watch_stk := by rw [heq]; rfl
  rw [h1, h2, h3, h4, h5, hr]; rfl

private theorem arrVals_set_del_comm (vs : ArrVals)
    (wvec' wstk' fl' wstk'' : List (BitVec 32)) :
    (((vs.set .watch_vec wvec').set .watch_stk wstk').set .flags fl').set .watch_stk wstk'' =
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .watch_stk wstk'').set .flags fl' := by
  apply ArrVals.ext; intro a; cases a <;> rfl

private theorem litMem_eq_outer (hp : BitVec 64) {h0 h_l : FullHdr}
    (hst : TransLitHdrStep h0 h_l) (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    LitMem hp h_l vs R_ctx R =
      (Eq (h_l.toBytes.At hp) ⋆ array (t := i8) h0.values vs.values ⋆
        array (t := i32) h0.flags vs.flags ⋆ array (t := i32) h0.trail vs.trail ⋆
        array (t := i32) h0.watch_vec vs.watch_vec ⋆
        array (t := i32) h0.watch_stk vs.watch_stk ⋆
        ArrSet h0 transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  unfold LitMem
  rw [TransLitHdrStep] at hst
  have hc : h_l.CfgEq h0 := by rw [hst]; cases h0; rfl
  have h1 : h_l.values = h0.values := by rw [hst]; rfl
  have h2 : h_l.flags = h0.flags := by rw [hst]; rfl
  have h3 : h_l.trail = h0.trail := by rw [hst]; rfl
  have h4 : h_l.watch_vec = h0.watch_vec := by rw [hst]; rfl
  have h5 : h_l.watch_stk = h0.watch_stk := by rw [hst]; rfl
  rw [ArrSet.congr_hdr hc, h1, h2, h3, h4, h5]

private theorem litMem_eq_unroll (hp : BitVec 64) {h_l h : FullHdr}
    (heq : h = h_l.set_trail_end h.trail_end) (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx R =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h_l.values vs.values ⋆
        array (t := i32) h_l.flags vs.flags ⋆ array (t := i32) h_l.trail vs.trail ⋆
        array (t := i32) h_l.watch_vec vs.watch_vec ⋆
        array (t := i32) h_l.watch_stk vs.watch_stk ⋆
        ArrSet h_l transLitRestArrs vs ⋆ R_ctx ⋆ R) := by
  unfold LitMem
  have h1 : h.values = h_l.values := by rw [heq]; rfl
  have h2 : h.flags = h_l.flags := by rw [heq]; rfl
  have h3 : h.trail = h_l.trail := by rw [heq]; rfl
  have h4 : h.watch_vec = h_l.watch_vec := by rw [heq]; rfl
  have h5 : h.watch_stk = h_l.watch_stk := by rw [heq]; rfl
  have hr : ArrSet h transLitRestArrs vs = ArrSet h_l transLitRestArrs vs := by
    rw [heq]; cases h_l; rfl
  rw [h1, h2, h3, h4, h5, hr]

private theorem tr_unroll_done_arrVals_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved : Nat}
    (ho_len : ArrLensOk h_pre transLitArrs vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hte : h.trail_end = h_pre.trail_end) :
    vs = vs_pre.set .trail vs.trail := by
  have hvals_eq : vs.values = vs_pre.values := List.ext_getElem? fun l => by
    by_cases hl : l < 2 * h_pre.cur_vars.toNat
    · have hl1 : l < vs.values.length := by
        change l < (vs.get .values).length
        rw [hu.lens .values (by decide)]
        have h1 : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
        have h2 : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
        have h3 : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := h1 ▸ h2 ▸ hu.bounds.cur_vars_le
        simp only [expectedArrLen, h2]; omega
      have hl2 : l < vs_pre.values.length := by
        change l < (vs_pre.get .values).length
        rw [ho_len .values (by decide)]
        have h1 : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
        have h2 : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
        have h3 : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := h1 ▸ h2 ▸ hu.bounds.cur_vars_le
        simp only [expectedArrLen]; omega
      have hgd : vs.values[l]?.getD 0#8 = vs_pre.values[l]?.getD 0#8 := by
        by_cases h0v : vs_pre.values[l]?.getD 0#8 = 0#8
        · rw [h0v]; exact Classical.byContradiction fun hnz => by
            obtain ⟨i, hi1, hi2, _⟩ := hu.vals_only_trl l hl h0v hnz
            have hte_nat : h.trail_end.toNat = saved := by rw [hte, hu.saved_eq]
            omega
        · exact hu.vals_pres l hl h0v
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hgd ⊢
      exact congrArg some hgd
    · exact hu.vals_hi_pres l (by omega)
  apply ArrVals.ext; intro a
  by_cases ha_tr : a = .trail
  · subst ha_tr; rfl
  · rw [ArrVals.get_set_ne vs_pre ha_tr vs.trail]
    by_cases ha_va : a = .values
    · subst ha_va; exact hvals_eq
    · exact hu.arrs_eq a ha_va ha_tr

private theorem tr_lit_init_bounds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {src : BitVec 32}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hb0 : DenseHdrBounds h0)
    (hl0 : ArrLensOk h0 transLitArrs vs0) (hdm0 : h0.dense_mode = 0#64)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hsz_nz : (BitVec.setWidth 64 (vs0.watch_vec[2 * src.toNat + 1]'(by
      have := hb0.cur_vars_le
      have hwl : (vs0.get .watch_vec).length = expectedArrLen h0 .watch_vec :=
        hl0 .watch_vec (by decide)
      change _ < (vs0.get .watch_vec).length; rw [hwl]; simp [expectedArrLen]; omega)) == 0#64) =
      false) :
    let off := watchOff vs0.watch_vec src.toNat
    let sz := watchSize vs0.watch_vec src.toNat
    let off64 := BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat)).toNat]'(by
      have := hb0.cur_vars_le
      have hwl : (vs0.get .watch_vec).length = expectedArrLen h0 .watch_vec :=
        hl0 .watch_vec (by decide)
      have : (BitVec.setWidth 64 src <<< (1 : Nat)).toNat = 2 * src.toNat := by bv_omega
      change _ < (vs0.get .watch_vec).length; rw [hwl]; simp [expectedArrLen]; omega))
    let sz64 := BitVec.setWidth 64 (vs0.watch_vec[2 * src.toNat + 1]'(by
      have := hb0.cur_vars_le
      have hwl : (vs0.get .watch_vec).length = expectedArrLen h0 .watch_vec :=
        hl0 .watch_vec (by decide)
      change _ < (vs0.get .watch_vec).length; rw [hwl]; simp [expectedArrLen]; omega))
    0 < sz ∧ off + sz ≤ h0.wlen.toNat ∧ off64.toNat = off ∧ sz64.toNat = sz ∧
    (off64 + sz64).toNat = off + sz := by
  have hwm : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm; simp only [hdm0, ↓reduceIte] at hm
    exact hm
  have hbnd := hwm.layout.bounds src.toNat hsrc_lt
  have hwl := hb0.wlen_le
  have hwc := hb0.wcap_lt; unfold dimacsBound at hwc
  have hcv := hb0.cur_vars_le
  have hwvl : vs0.watch_vec.length = 4 * h0.max_vars.toNat := by
    change (vs0.get .watch_vec).length = _; rw [hl0 .watch_vec (by decide)]; simp [expectedArrLen]
  have hshl : (BitVec.setWidth 64 src <<< (1 : Nat)).toNat = 2 * src.toNat := by bv_omega
  have hoff_eq :
      (BitVec.setWidth 64
        (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat)).toNat]'(by rw [hshl]; omega))).toNat =
      watchOff vs0.watch_vec src.toNat := by
    rw [tr_bv32_setWidth64]
    simp only [watchOff, hshl,
      List.getElem?_eq_getElem (by omega : 2 * src.toNat < vs0.watch_vec.length), Option.getD_some]
  have hsz_eq : (BitVec.setWidth 64 (vs0.watch_vec[2 * src.toNat + 1]'(by omega))).toNat =
      watchSize vs0.watch_vec src.toNat := by
    rw [tr_bv32_setWidth64]
    simp only [watchSize,
      List.getElem?_eq_getElem (by omega : 2 * src.toNat + 1 < vs0.watch_vec.length),
      Option.getD_some]
  have hsz_pos : 0 < watchSize vs0.watch_vec src.toNat := by
    rw [← hsz_eq]
    by_cases h0v : BitVec.setWidth 64 (vs0.watch_vec[2 * src.toNat + 1]'(by omega)) = 0#64
    · rw [h0v] at hsz_nz; contradiction
    · exact Nat.pos_of_ne_zero (fun h => h0v (BitVec.eq_of_toNat_eq h))
  exact ⟨hsz_pos, hbnd, hoff_eq, hsz_eq, by bv_omega⟩

private theorem tr_lit_unroll_step_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h_r : FullHdr} {vs0 vs_pre vs_r : ArrVals} {src saved : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars) (hb_pre : DenseHdrBounds h_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h_r vs_r)
    (hgt : saved < h_r.trail_end.toNat) :
    let te' := (h_r.trail_end - 1#64).toNat
    ∃ hidx : te' < vs_r.trail.length,
      let ul := vs_r.trail[te']'hidx
      ul.toNat < vs_r.values.length ∧
      (ul ^^^ 1#32).toNat < vs_r.values.length ∧
      te' = h_r.trail_end.toNat - 1 ∧
      TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved
        (h_r.set_trail_end (h_r.trail_end - 1#64))
        (vs_r.set .values ((vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8)) := by
  have hmv_lt := hu.bounds.max_vars_lt; unfold dimacsBound at hmv_lt
  have hte_le := hu.bounds.trail_end_le; have hcv_le := hu.bounds.cur_vars_le
  have hte1 : (h_r.trail_end - 1#64).toNat = h_r.trail_end.toNat - 1 := by bv_omega
  obtain ⟨ul, hget, hult, hu'⟩ := hu.unroll_step hw0 hpre_vals hpre_cv hb_pre hgt
  have hcv : h_r.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv : h_r.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv ▸ hmv ▸ hcv_le
  have htrl_l : vs_r.trail.length = h_pre.max_vars.toNat := by
    change (vs_r.get .trail).length = _; rw [hu.lens .trail (by decide)]
    simp only [expectedArrLen, hmv]
  have hval_l : vs_r.values.length = 2 * h_pre.max_vars.toNat := by
    change (vs_r.get .values).length = _; rw [hu.lens .values (by decide)]
    simp only [expectedArrLen, hmv]
  have hidx : (h_r.trail_end - 1#64).toNat < vs_r.trail.length := by
    rw [hte1, htrl_l, ← hmv]; omega
  have hul_eq : vs_r.trail[(h_r.trail_end - 1#64).toNat]'hidx = ul :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans (by rw [hte1]; exact hget))
  have hnot_lt : (ul ^^^ 1#32).toNat < 2 * h_pre.cur_vars.toNat := by
    rw [tr_bv32_xor1]; exact litNeg_lt_two_mul hult
  refine ⟨hidx, by rw [hul_eq, hval_l]; omega,
    by rw [hul_eq, hval_l]; have := hnot_lt; omega, hte1, ?_⟩
  rw [hul_eq]
  exact hu'

private theorem tr_lit_del_side_and_tomb_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h_u : FullHdr} {vs0 vs_pre vs_u : ArrVals} {src off p end_v red dst : Nat}
    {w0 : BitVec 32} {wvec' wstk' fl' : List (BitVec 32)} {wu' tc' : BitVec 64}
    (hp_lt : p < end_v) (hp_wc : p < h_u.wcap.toNat)
    (hs_lt : src < 2 * h_u.cur_vars.toNat) (hd_lt : dst < 2 * h_u.cur_vars.toNat)
    (hd_ne : dst ≠ src)
    (hpre_eq : vs_u.watch_stk = vs_pre.watch_stk ∧ h_u.cur_vars = h_pre.cur_vars)
    (hget : vs_pre.watch_stk[p]? = some w0) (hfl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hto_u : TransOuterInv F0 F_cur h0 vs0 src off p end_v red h_u vs_u)
    (hl' : ArrLensOk (h_u.set_wusable wu') transLitArrs
      ((vs_u.set .watch_vec wvec').set .watch_stk wstk'))
    (hfl_len : fl'.length = vs_u.flags.length)
    (hws : watchOff wvec' dst = watchOff vs_u.watch_vec dst ∧
      watchSize wvec' dst ≤ watchSize vs_u.watch_vec dst)
    (hows : ∀ l < 2 * h_u.cur_vars.toNat, l ≠ dst →
      watchOff wvec' l = watchOff vs_u.watch_vec l ∧
      watchSize wvec' l = watchSize vs_u.watch_vec l)
    (hout : ∀ i < h_u.wcap.toNat, (i < watchOff vs_u.watch_vec dst ∨
      watchOff vs_u.watch_vec dst + watchSize vs_u.watch_vec dst ≤ i) →
      wstk'[i]? = vs_u.watch_stk[i]?)
    (hsl : WatchSliceOk F_cur h_u.cur_vars.toNat h_u.arena_len.toNat vs_u.arena vs_u.watch_stk dst
        (watchOff vs_u.watch_vec dst) (watchSize vs_u.watch_vec dst) →
      WatchSliceOk F_cur h_u.cur_vars.toNat h_u.arena_len.toNat vs_u.arena wstk' dst
        (watchOff wvec' dst) (watchSize wvec' dst))
    (hsub_l : WatchSliceOk F_cur h_u.cur_vars.toNat h_u.arena_len.toNat vs_u.arena vs_u.watch_stk dst
        (watchOff vs_u.watch_vec dst) (watchSize vs_u.watch_vec dst) →
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' dst) (watchSize wvec' dst)).Sublist
        (Spec.Arena.arenaWatchLargePairs vs_u.watch_stk (watchOff vs_u.watch_vec dst)
          (watchSize vs_u.watch_vec dst))) :
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v (red + 1)
      ((h_u.set_wusable wu').set_trans_cnt tc')
      ((((vs_u.set .watch_vec wvec').set .watch_stk wstk').set .flags fl').set .watch_stk
        (wstk'.set p 0xFFFFFFFF#32)) := by
  rw [arrVals_set_del_comm]
  have h1 := hto_u.del_side_and_tomb (wu' := wu') (tc' := tc') hp_lt hp_wc hs_lt hd_lt hd_ne
    (by rw [hpre_eq.1]; exact hget) hfl hl' hws hows hout hsl hsub_l
  refine h1.with_flags ?_
  change fl'.length = (((vs_u.set .watch_vec wvec').set .watch_stk wstk').set .watch_stk
    (wstk'.set p 0xFFFFFFFF#32)).flags.length
  exact hfl_len

private theorem transUnrollInv_set_ant_sz {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_c : FullHdr} {vs0 vs_l vs_c : ArrVals} {src saved : Nat} (as' : BitVec 64)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src saved h_c vs_c) :
    TransUnrollInv F0 F_cur h0 vs0 (h_l.set_ant_sz as') vs_l src saved
      (h_c.set_ant_sz as') vs_c :=
  { hu with
    hdr_eq := by have heq := hu.hdr_eq; rw [heq]; cases h_l; rfl
    bounds := { hu.bounds with }
    lens := arrLensOk_congr_hdr (by cases h_c; rfl) hu.lens }

private abbrev trLitUnrollDelExpr (V : Ty → Type) (L : List Ty → Type)
    (L_out : L [.bool, i64, i64])
    (hp h0_trail h0_values h0_watch_stk : V i64)
    (src dst_v : V i32) (p_out red_v saved_v : V i64)
    (p_24 : Tup V [.bool, i64, i64, .bool]) : Expr V L [.bool] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
    fun p_26 => Expr.store (Arg.var p_24.snd.fst) (Arg.var p_26.fst)
    (Expr.group (fun (Js : Tup L [[]]) => Blocks.cons (fun (_p_27 : Tup V []) =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 144, ()) }
        fun p_28 => Expr.load i64 (Arg.var p_28.fst) fun ld_1 =>
      Expr.let_
        { sig := [i64, i64]
          code := OpCode.cmp CmpOp.ugt i64 .bool rfl
          args := (Arg.var ld_1, Arg.var saved_v, ()) }
        fun p_29 => Expr.jnz (Arg.var p_29.fst) (
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var hp, Arg.imm 144, ()) }
            fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64
              args := (Arg.var ld, Arg.imm 1, ()) }
            fun p => Expr.let_
              { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 144, ()) }
              fun p_30 =>
          Expr.store (Arg.var p.fst) (Arg.var p_30.fst) (
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var hp, Arg.imm 144, ()) }
            fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64
              args := (Arg.var ld, Arg.imm 4, ()) }
            fun p => Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var h0_trail, Arg.var p.fst, ()) }
              fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var h0_values, Arg.var p.fst, ()) }
            fun p =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
            fun p_31 =>
          Expr.store (Arg.var p_31.fst) (Arg.var p.fst) (
          Expr.let_
            { sig := [i32, i32], code := OpCode.xor i32
              args := (Arg.var ld, Arg.imm 1, ()) }
            fun p => Expr.let_
              { sig := [i32], code := OpCode.zext 32 64
                args := (Arg.var p.fst, ()) }
            fun p => Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var h0_values, Arg.var p.fst, ()) }
              fun p =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
            fun p_32 =>
          Expr.store (Arg.var p_32.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))) (
      Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (p_30 : Tup V [i64]) =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_out, Arg.imm 1, ()) }
          fun p =>
        Expr.jump L_out (Arg.var p_24.fst, Arg.var p_30.fst, Arg.var p.fst, ())) Blocks.nil)
      fun Js => Expr.jnz (Arg.var p_24.snd.snd.snd.fst) (
        Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch"
          (Arg.var hp, Arg.var dst_v, Arg.var src, ()) fun _p_30 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var hp, Arg.imm 800, ()) }
          fun p_31 => Expr.load i64 (Arg.var p_31.fst) fun ld =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32
            args := (Arg.var src, Arg.imm 1, ()) }
          fun p_32 => Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_32.fst, ()) }
            fun p_33 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64
            args := (Arg.var p_33.fst, Arg.imm 4, ()) }
          fun p_34 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld, Arg.var p_34.fst, ()) }
            fun p_35 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32
            args := (Arg.var src, Arg.imm 1, ()) }
          fun p_36 => Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_36.fst, ()) }
            fun p_37 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64
            args := (Arg.var p_37.fst, Arg.imm 4, ()) }
          fun p_38 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld, Arg.var p_38.fst, ()) }
            fun p_39 =>
        Expr.load i32 (Arg.var p_39.fst) fun ld_2 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.or i32
            args := (Arg.var ld_2, Arg.imm 16, ()) }
          fun p_40 => Expr.store (Arg.var p_40.fst) (Arg.var p_35.fst) (
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32
            args := (Arg.var dst_v, Arg.imm 1, ()) }
          fun p_41 => Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_41.fst, ()) }
            fun p_42 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64
            args := (Arg.var p_42.fst, Arg.imm 4, ()) }
          fun p_43 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld, Arg.var p_43.fst, ()) }
            fun p_44 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32
            args := (Arg.var dst_v, Arg.imm 1, ()) }
          fun p_45 => Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_45.fst, ()) }
            fun p_46 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64
            args := (Arg.var p_46.fst, Arg.imm 4, ()) }
          fun p_47 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64
              args := (Arg.var ld, Arg.var p_47.fst, ()) }
            fun p_48 =>
        Expr.load i32 (Arg.var p_48.fst) fun ld =>
        Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld, Arg.imm 16, ()) }
          fun p_49 => Expr.store (Arg.var p_49.fst) (Arg.var p_44.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_out, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var h0_watch_stk, Arg.var p.fst, ()) }
          fun p =>
        Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var red_v, Arg.imm 1, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var hp, Arg.imm 1048, ()) }
          fun p_50 => Expr.load i64 (Arg.var p_50.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
          fun p_51 => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1048, ()) }
            fun p_52 =>
        Expr.store (Arg.var p_51.fst) (Arg.var p_52.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))))))
        (Expr.jump Js.fst (Arg.var red_v, ())))) Blocks.nil)
      fun (Js : Tup L [[]]) => Expr.jump Js.fst ())

private theorem tr_lit_unroll_del_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_c : FullHdr} {vs0 vs_l vs_c : ArrVals}
    {src dst w0 : BitVec 32} {off p_v end_v red : Nat} {p_bv ticks_c qhead_c : BitVec 64}
    {fail_c hit_c : Bool} {L_out : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mc : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (_hdm0 : h0.dense_mode = 0#64)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat) (hdst_lt : dst.toNat < 2 * h0.cur_vars.toNat)
    (hdst_gt : src.toNat < dst.toNat) (hp_lt : p_v < end_v) (hp_bv_eq : p_bv.toNat = p_v)
    (hp1_bv : (p_bv + 1#64).toNat = p_v + 1)
    (hw0_get : vs_l.watch_stk[p_v]? = some w0) (hw0_fl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (_hdst_eq : dst = w0 &&& 0x7FFFFFFF#32)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hto_skip : TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_l vs_l)
    (hu_c : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat h_l.trail_end.toNat h_c vs_c)
    (hsaved_le : h_l.trail_end.toNat ≤ h_c.trail_end.toNat)
    (hfail_c : fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_l : Ctx hp h_l vs_l R_ctx_l) (hmc : LitMem hp h_c vs_c R_ctx_l R mc)
    (hL : ∀ red' h' vs' R_ctx' m',
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' → LitMem hp h' vs' R_ctx' R m' →
      L_out (fail_c, BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitUnrollDelExpr Val Cont L_out hp h0.trail h0.values h0.watch_stk src dst
      p_bv (BitVec.ofNat 64 red) h_l.trail_end (fail_c, ticks_c, qhead_c, hit_c, ())) mc := by
  have hb_l := hto_l.base
  have hst_l := hb_l.hdr_step
  have hmv := hb_l.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hwc := hb_l.bounds.wcap_lt; unfold dimacsBound at hwc
  have hcv_l : h_l.cur_vars = h0.cur_vars := hb_l.cur_vars_eq
  have hmv_l : h_l.max_vars = h0.max_vars := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_trl : h_l.trail = h0.trail := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_val : h_l.values = h0.values := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_stk : h_l.watch_stk = h0.watch_stk := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_flg : h_l.flags = h0.flags := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_wcap : h_l.wcap = h0.wcap := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  let h_l' := h_l.set_ant_sz ticks_c
  have h_l'_val : h_l'.values = h0.values := h_l_val
  have h_l'_trl : h_l'.trail = h0.trail := h_l_trl
  have h_l'_stk : h_l'.watch_stk = h0.watch_stk := h_l_stk
  have h_l'_flg : h_l'.flags = h0.flags := h_l_flg
  have hto_l' := hto_l.with_ant_sz ticks_c
  have hto_skip' := hto_skip.with_ant_sz ticks_c
  have hu_u := transUnrollInv_set_ant_sz ticks_c hu_c
  have hcx_l' : Ctx hp h_l' vs_l R_ctx_l :=
    hCtx.hdr_step (by rw [TransLitHdrStep]; cases h_l; rfl) hcx_l
  dsimp only [trLitUnrollDelExpr]
  sym =>
    fsteps
    ftactic =>
      rename_i m_u hm_u
      have hm_u' : LitMem hp (h_c.set_ant_sz ticks_c) vs_c R_ctx_l R m_u := by
        rw [litMem_hdr_ant_sz]; framecalc
      refine wp_while_state0 (α := FullHdr × ArrVals)
        (fun (h_r, _) => h_r.trail_end.toNat - h_l.trail_end.toNat)
        (fun (h_r, vs_r) mr =>
          h_l.trail_end.toNat ≤ h_r.trail_end.toNat ∧
          TransUnrollInv F0 F_cur h0 vs0 h_l' vs_l src.toNat h_l.trail_end.toNat h_r vs_r ∧
          LitMem hp h_r vs_r R_ctx_l R mr)
        ?_ ?_
      · intro Ju hJu
        sym =>
          fsteps
          ftactic => exact hJu (h_c.set_ant_sz ticks_c, vs_c) m_u ⟨hsaved_le, hu_u, hm_u'⟩
      · rintro Ju ⟨h_r, vs_r⟩ mr ⟨hle, hu_r, hmr⟩ ihu
        rw [Blocks.get_here]
        have h_r_val : h_r.values = h0.values := by rw [hu_r.hdr_eq]; exact h_l'_val
        have h_r_trl : h_r.trail = h0.trail := by rw [hu_r.hdr_eq]; exact h_l'_trl
        rw [litMem_eq_unroll hp hu_r.hdr_eq, h_l'_val, h_l'_trl] at hmr
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← h_l'_val, ← h_l'_trl, ← litMem_eq_unroll hp hu_r.hdr_eq] at hmr
              have hgt : h_l.trail_end.toNat < h_r.trail_end.toNat := by
                have h1 : h_l.trail_end.toNat < h_r.trail_end.toNat := by assumption
                exact h1
              let hb_l' := hto_l'.base
              obtain ⟨hidx, hul_lt, hnot_lt, hte1, hu_r'⟩ :=
                tr_lit_unroll_step_eq (h_pre := h_l') hw0 hb_l'.values_eq hcv_l hb_l'.bounds
                  hu_r hgt
              let ul := vs_r.trail[(h_r.trail_end - 1#64).toNat]'hidx
              have hul_bv : (BitVec.setWidth 64 ul).toNat = ul.toNat := tr_bv32_setWidth64 ul
              have hnot_bv : (BitVec.setWidth 64 (ul ^^^ 1#32)).toNat = (ul ^^^ 1#32).toNat :=
                tr_bv32_setWidth64 _
              have hte_mul : ((h_r.trail_end - 1#64) * 4#64).toNat / 4 =
                  (h_r.trail_end - 1#64).toNat := by
                have := hu_r.bounds.trail_end_le; have := hu_r.bounds.cur_vars_le
                have hmv_r : h_r.max_vars.toNat = h0.max_vars.toNat := by
                  rw [hu_r.hdr_eq]; exact congrArg BitVec.toNat hmv_l
                bv_omega
              rw [litMem_eq_unroll hp hu_r.hdr_eq, h_l'_val, h_l'_trl] at hmr
              dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ hm_cur
                  have hul_ld : ∀ pf,
                      vs_r.trail[((h_r.trail_end - 1#64) * 4#64).toNat / 4]'pf = ul := fun pf =>
                    Option.some.inj ((List.getElem?_eq_getElem pf).symm.trans (by
                      rw [hte_mul]; exact List.getElem?_eq_getElem hidx))
                  have hpk2_eq : pk2 = (vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8 := by
                    rw [hpk2, hpk1, hul_ld, tr_bv32_xor1]
                  have h_te_r' : (h_r.set_trail_end (h_r.trail_end - 1#64)).trail_end.toNat =
                      h_r.trail_end.toNat - 1 := hte1
                  refine ihu (h_r.set_trail_end (h_r.trail_end - 1#64),
                    vs_r.set .values ((vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8)) _
                    (by dsimp only; rw [h_te_r']; omega)
                    ⟨by rw [h_te_r']; omega, hu_r', ?_⟩
                  have hlm := litMem_eq_unroll hp hu_r'.hdr_eq
                    (vs_r.set .values ((vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8))
                    R_ctx_l R
                  unfold LitMem at hlm
                  rw [hlm, h_l'_val, h_l'_trl]
                  erw [ArrSet.set_of_not_mem (h := h_l') (as := transLitRestArrs)
                    (vs := vs_r) (a := .values) (by decide)]
                  dsimp only [ArrVals.set]
                  rw [hpk2_eq] at hm_cur
                  framecalc
          · ftactic =>
              rw [← h_l'_val, ← h_l'_trl, ← litMem_eq_unroll hp hu_r.hdr_eq] at hmr
              have hte_eq : h_r.trail_end = h_l.trail_end := by
                have hnot : ¬ h_l.trail_end.toNat < h_r.trail_end.toNat := by assumption
                exact BitVec.eq_of_toNat_eq (by omega)
              have hr_eq : h_r = h_l' := by
                have heq := hu_r.hdr_eq
                rw [heq, hte_eq]; cases h_l; rfl
              let hb_l' := hto_l'.base
              have hvs_r_eq := tr_unroll_done_arrVals_eq hb_l'.lens hu_r hte_eq
              have htrl_r_len : vs_r.trail.length = vs_l.trail.length := by
                change (vs_r.get .trail).length = (vs_l.get .trail).length
                rw [hu_r.lens .trail (by decide), hb_l.lens .trail (by decide)]
                simp only [expectedArrLen]; rw [hu_r.hdr_eq]; rfl
              have hto_r : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_r vs_r :=
                hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_l' hte_eq
              have hto_skip_r :
                  TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_r vs_r :=
                hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_skip' hte_eq
              have hcx_r : Ctx hp h_r vs_r R_ctx_l :=
                hr_eq ▸ hvs_r_eq ▸ hCtx.set_trail htrl_r_len hcx_l'
              refine wp_join_state1 (t := i64) (α := Nat × FullHdr × ArrVals × (Mem 64 → Prop))
                (fun (r', _, _, _) => BitVec.ofNat 64 r')
                (fun (r', h_f, vs_f, R_ctx_f) mf =>
                  TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v r' h_f vs_f ∧
                  Ctx hp h_f vs_f R_ctx_f ∧ LitMem hp h_f vs_f R_ctx_f R mf) ?_ ?_
              · rintro _ ⟨r', h_f, vs_f, R_ctx_f⟩ mf ⟨hto_f, hcx_f, hmf⟩
                rw [Blocks.get_here]
                dsimp only
                sym =>
                  fsteps
                  ftactic =>
                    exact hL r' h_f vs_f R_ctx_f mf hto_f hfail_c hcx_f hmf
              · intro Jfin hJfin
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hmr' :
                          (Eq (h_r.At hp) ⋆ ArrSet h_r transLitArrs vs_r ⋆ R_ctx_l ⋆ R) mr := by
                        rw [← litMem_eq_arrSet]; unfold LitMem; framecalc
                      apply wp_call_of_spec
                      refine hDel (hp, dst, src, ()) mr _ _ ⟨h_r, vs_r, R_ctx_l, R,
                        hto_r.base.bounds, hto_r.base.lens, fun hdl => ?_, hcx_r, hmr',
                        fun wvec' wstk' wu' R_ctx' m_del hl_del hws hows hout hsl _ hsub_l hcx_del
                          hm_del => ?_⟩
                      · exact hto_r.base.other_bounds dst.toNat hdl (by omega)
                      · let h_del := h_r.set_wusable wu'
                        let vs_del := (vs_r.set .watch_vec wvec').set .watch_stk wstk'
                        have h_del_flg : h_del.flags = h0.flags := by
                          dsimp only [h_del]; rw [hr_eq]; exact h_l'_flg
                        have h_del_stk : h_del.watch_stk = h0.watch_stk := by
                          dsimp only [h_del]; rw [hr_eq]; exact h_l'_stk
                        have h_del_cv : h_del.cur_vars = h0.cur_vars := by
                          dsimp only [h_del]; rw [hr_eq]; exact hcv_l
                        have h_del_mv : h_del.max_vars = h0.max_vars := by
                          dsimp only [h_del]; rw [hr_eq]; exact hmv_l
                        have h_del_wc : h_del.wcap = h0.wcap := by
                          dsimp only [h_del]; rw [hr_eq]; exact h_l_wcap
                        have h_flg_len : vs_del.flags.length = h0.max_vars.toNat := by
                          change (vs_del.get .flags).length = _
                          rw [hl_del .flags (by decide)]; simp only [expectedArrLen]
                          change (h_r.set_wusable wu').max_vars.toNat = _
                          rw [show (h_r.set_wusable wu').max_vars = h_del.max_vars from rfl,
                            h_del_mv]
                        have h_wstk_len : vs_del.watch_stk.length = h0.wcap.toNat := by
                          change (vs_del.get .watch_stk).length = _
                          rw [hl_del .watch_stk (by decide)]; simp only [expectedArrLen]
                          change (h_r.set_wusable wu').wcap.toNat = _
                          rw [show (h_r.set_wusable wu').wcap = h_del.wcap from rfl, h_del_wc]
                        have hcv_le_0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
                          have := hto_r.base.bounds.cur_vars_le
                          rw [hto_r.base.cur_vars_eq, hr_eq] at this
                          change h0.cur_vars.toNat ≤ h_l'.max_vars.toNat at this
                          rwa [show h_l'.max_vars = h0.max_vars from hmv_l] at this
                        have h_src_sh : (src >>> 1#32).toNat < vs_del.flags.length := by
                          rw [h_flg_len]
                          have hsh : (src >>> 1#32).toNat = src.toNat / 2 := by
                            simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                          rw [hsh]; omega
                        have h_dst_sh : (dst >>> 1#32).toNat < vs_del.flags.length := by
                          rw [h_flg_len]
                          have hsh : (dst >>> 1#32).toNat = dst.toNat / 2 := by
                            simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                          rw [hsh]; omega
                        have h_s_idx : (BitVec.setWidth 64 (src >>> 1#32) * 4#64).toNat / 4 =
                            (src >>> 1#32).toNat := by bv_omega
                        have h_d_idx : (BitVec.setWidth 64 (dst >>> 1#32) * 4#64).toNat / 4 =
                            (dst >>> 1#32).toNat := by bv_omega
                        have hp_lt_wcap0 : p_v < h0.wcap.toNat := by
                          have h1 := hto_r.base.end_le_wlen
                          have h2 := hto_r.base.bounds.wlen_le
                          rw [hr_eq] at h2
                          change h_l'.wlen.toNat ≤ h_l'.wcap.toNat at h2
                          have h2' : h_l'.wcap = h0.wcap := h_l_wcap
                          rw [h2'] at h2; rw [hr_eq] at h1
                          change end_v ≤ h_l'.wlen.toNat at h1; omega
                        have hp_idx_del : (p_bv * 4#64).toNat / 4 = p_v := by
                          have : p_bv.toNat = p_v := hp_bv_eq
                          bv_omega
                        have hp_wlen_del : p_v < vs_del.watch_stk.length := by
                          rw [h_wstk_len]; exact hp_lt_wcap0
                        rw [← litMem_eq_arrSet] at hm_del
                        dsimp only [LitMem] at hm_del
                        rw [h_del_flg] at hm_del
                        dsimp only
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i pk_f1 hpk_f1 _ _ _ pk_f2 hpk_f2 _ _ _ pk_ws hpk_ws _ _
                              m_fin hm_f
                            let tc' := h_del.trans_cnt + 1#64
                            let h_fin := (h_r.set_wusable wu').set_trans_cnt tc'
                            have hred1_eq :
                                BitVec.ofNat 64 red + 1 = BitVec.ofNat 64 (red + 1) := by
                              have := hto_r.red_le; have := hto_r.p_le_end
                              have := hto_r.base.end_le_wlen; have := hto_r.base.bounds.wlen_le
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega : red < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : red + 1 < 2 ^ 64)]
                            have hpk_ws_eq : pk_ws = wstk'.set p_v 0xFFFFFFFF#32 := by
                              rw [hpk_ws, hp_idx_del]; rfl
                            have hto_fin := tr_lit_del_side_and_tomb_eq (wu' := wu') (tc' := tc')
                              hp_lt (by
                                have : h_r.wcap = h0.wcap := by rw [hr_eq]; exact h_l_wcap
                                rw [this]; exact hp_lt_wcap0)
                              (by rw [hto_r.base.cur_vars_eq]; exact hsrc_lt)
                              (by rw [hto_r.base.cur_vars_eq]; exact hdst_lt)
                              (by omega)
                              ⟨rfl, rfl⟩
                              (by change vs_l.watch_stk[p_v]? = some w0 at hw0_get
                                  have hs : vs_r.watch_stk = vs_l.watch_stk := by
                                    rw [hvs_r_eq]; rfl
                                  rw [hs]; exact hw0_get)
                              hw0_fl hto_r hl_del
                              (by change pk_f2.length = vs_r.flags.length
                                  have hrf : vs_r.flags.length = h0.max_vars.toNat := by
                                    change (vs_r.get .flags).length = _
                                    rw [hto_r.base.lens .flags (by decide)]
                                    simp only [expectedArrLen]
                                    rw [hr_eq]
                                    have hmv' : h_l'.max_vars = h0.max_vars := hmv_l
                                    change h_l'.max_vars.toNat = _
                                    rw [hmv']
                                  rw [hpk_f2]; rw [List.length_set, hpk_f1, List.length_set]
                                  exact h_flg_len.trans hrf.symm)
                              (hws (by rw [hto_r.base.cur_vars_eq]; exact hdst_lt))
                              hows
                              (fun i hi h_out => hout i hi fun _ => h_out)
                              (hsl F_cur) (hsub_l F_cur)
                            have hcx_f1 := hCtx.set_flags
                              (fl' := pk_f2)
                              (by change pk_f2.length = vs_del.flags.length
                                  rw [hpk_f2]; rw [List.length_set, hpk_f1, List.length_set])
                              hcx_del
                            have hcx_f2 := hCtx.set_watch_stk
                              (ws' := wstk'.set p_v 0xFFFFFFFF#32)
                              List.length_set hcx_f1
                            have hcx_fin := hCtx.hdr_step (h' := h_fin)
                              (by rw [TransLitHdrStep]; cases h_r; cases h_del; rfl) hcx_f2
                            rw [hred1_eq]
                            refine hJfin (red + 1, h_fin,
                              (vs_del.set .flags pk_f2).set .watch_stk
                                (wstk'.set p_v 0xFFFFFFFF#32),
                              R_ctx') _ ⟨hto_fin, hcx_fin, ?_⟩
                            rw [hpk_ws_eq] at hm_f
                            have h_rest_del :
                                ArrSet (h_r.set_wusable wu') transLitRestArrs
                                  ((vs_r.set .watch_vec wvec').set .watch_stk wstk') =
                                ArrSet (h_r.set_wusable wu') transLitRestArrs vs_r := by
                              rw [ArrSet.set_of_not_mem (h := h_r.set_wusable wu')
                                (as := transLitRestArrs) (vs := vs_r.set .watch_vec wvec')
                                (a := .watch_stk) (by decide) wstk',
                                ArrSet.set_of_not_mem (h := h_r.set_wusable wu')
                                  (as := transLitRestArrs) (vs := vs_r)
                                  (a := .watch_vec) (by decide) wvec']
                            have h_rest_tgt :
                                ArrSet h_fin transLitRestArrs
                                  ((((vs_r.set .watch_vec wvec').set .watch_stk wstk').set .flags
                                    pk_f2).set .watch_stk (wstk'.set p_v 0xFFFFFFFF#32)) =
                                ArrSet (h_r.set_wusable wu') transLitRestArrs vs_r := by
                              rw [ArrSet.congr_hdr (h := h_fin) (h' := h_r.set_wusable wu')
                                (by cases h_r; rfl)]
                              erw [ArrSet.set_of_not_mem (h := h_r.set_wusable wu')
                                (as := transLitRestArrs)
                                (vs := ((vs_r.set .watch_vec wvec').set .watch_stk wstk').set
                                  .flags pk_f2)
                                (a := .watch_stk) (by decide) (wstk'.set p_v 0xFFFFFFFF#32),
                                ArrSet.set_of_not_mem (h := h_r.set_wusable wu')
                                  (as := transLitRestArrs)
                                  (vs := (vs_r.set .watch_vec wvec').set .watch_stk wstk')
                                  (a := .flags) (by decide) pk_f2,
                                h_rest_del]
                            have h_fin_v : h_fin.values = (h_r.set_wusable wu').values := rfl
                            have h_fin_t : h_fin.trail = (h_r.set_wusable wu').trail := rfl
                            have h_fin_wv : h_fin.watch_vec = (h_r.set_wusable wu').watch_vec := rfl
                            have h_fin_ws : h_fin.watch_stk = (h_r.set_wusable wu').watch_stk := rfl
                            have h_flg_eq : h_fin.flags = h0.flags := by
                              change h_r.flags = h0.flags; rw [hr_eq]; exact h_l'_flg
                            dsimp only [vs_del, LitMem]
                            rw [h_rest_tgt, h_fin_v, h_fin_t, h_fin_wv, h_fin_ws, h_flg_eq]
                            rw [h_rest_del] at hm_f
                            dsimp only [h_fin, tc', h_del, ArrVals.set] at hm_f ⊢
                            simp only [sep_assoc] at hm_f ⊢
                            exact hm_f
                  · ftactic =>
                      exact hJfin (red, h_r, vs_r, R_ctx_l) mr ⟨hto_skip_r, hcx_r, hmr⟩

private abbrev trLitBfsLoopExpr (V : Ty → Type) (L : List Ty → Type)
    (L_out : L [.bool, i64, i64])
    (hp h0_values h0_trail h0_watch_vec h0_watch_stk : V i64)
    (src : V i32) (stop_early : V .bool)
    (p_13 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_38 : Tup V [i32]) (p_11 : Tup V [i64]) (ld : V i64) : Expr V L [.bool] :=
  Expr.group (fun (Js_lp : Tup L [[.bool, i64, i64, .bool]]) => Blocks.cons
    (fun (p_24 : Tup V [.bool, i64, i64, .bool]) =>
      Expr.group (fun (_Js_1 : Tup L [[]]) => Blocks.cons (fun (_p_25 : Tup V []) =>
        trLitUnrollDelExpr V L L_out hp h0_trail h0_values h0_watch_stk src p_38.fst
          p_30.snd.snd.fst p_30.snd.fst ld p_24) Blocks.nil)
      fun Js_1 => trLitBfsExpr V L Js_lp Js_1 (hp, src, stop_early, ()) h0_values
        h0_watch_vec h0_watch_stk h0_trail p_13 p_30 p_38 p_24) Blocks.nil)
  fun Js_lp => Expr.jump Js_lp.fst
    (Arg.var p_30.fst, Arg.var p_11.fst, Arg.var ld, Arg.imm false, ())

private abbrev trLitBinStepExpr (V : Ty → Type) (L : List Ty → Type)
    (L_out : L [.bool, i64, i64])
    (hp h0_values h0_trail h0_watch_vec h0_watch_stk : V i64)
    (src : V i32) (stop_early : V .bool)
    (p_13 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_38 p_not_src : Tup V [i32]) : Expr V L [.bool] :=
  Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p_1 : Tup V []) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64
        args := (Arg.var p_30.snd.snd.fst, Arg.imm 1, ()) } fun p =>
    Expr.jump L_out (Arg.var p_30.fst, Arg.var p_30.snd.fst, Arg.var p.fst, ())) Blocks.nil)
  fun Js =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 .bool rfl
      args := (Arg.var p_1.fst, Arg.var p_13.fst, ()) } fun p_2 =>
  Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst ()) (
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 .bool rfl
      args := (Arg.var p_38.fst, Arg.var src, ()) } fun p_3 =>
  Expr.jnz (Arg.var p_3.fst) (Expr.jump Js.fst ()) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) } fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var h0_values, Arg.var p_4.fst, ()) } fun p_5 =>
  Expr.load i8 (Arg.var p_5.fst) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p_7 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl
      args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_9 =>
  Expr.jnz (Arg.var p_9.fst) (Expr.jump Js.fst ()) (
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var hp, Arg.imm 1136, ()) } fun p_10 =>
  Expr.load i64 (Arg.var p_10.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64
      args := (Arg.var ld, Arg.imm 1, ()) } fun p_11 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var hp, Arg.imm 144, ()) } fun p_12 =>
  Expr.load i64 (Arg.var p_12.fst) fun ld =>
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64
      args := (Arg.var p_not_src.fst, ()) } fun p_13b =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var h0_values, Arg.var p_13b.fst, ()) } fun p_14 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_15 =>
  Expr.store (Arg.var p_15.fst) (Arg.var p_14.fst) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var src, ()) } fun p_16 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var h0_values, Arg.var p_16.fst, ()) } fun p_17 =>
  Expr.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) } fun p_18 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_18.fst, ()) } fun p_19 =>
  Expr.store (Arg.var p_19.fst) (Arg.var p_17.fst) (
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 4, ()) }
    fun p_20 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var h0_trail, Arg.var p_20.fst, ()) } fun p_21 =>
  Expr.store (Arg.var p_not_src.fst) (Arg.var p_21.fst) (
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
    fun p_22 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64
      args := (Arg.var hp, Arg.imm 144, ()) } fun p_23 =>
  Expr.store (Arg.var p_22.fst) (Arg.var p_23.fst) (
  trLitBfsLoopExpr V L L_out hp h0_values h0_trail h0_watch_vec h0_watch_stk src stop_early
    p_13 p_30 p_38 p_11 ld)))))))

private theorem tr_lit_bfs_loop_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_b0 : FullHdr} {vs0 vs_l vs_b0 : ArrVals}
    {src dst w0 : BitVec 32} {stop_early failed : Bool}
    {off p_v end_v red : Nat} {p_bv : BitVec 64}
    {L_out : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hdm0 : h0.dense_mode = 0#64)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hdst_lt0 : dst.toNat < 2 * h0.cur_vars.toNat)
    (hdst_gt : src.toNat < dst.toNat)
    (hp_lt : p_v < end_v) (hp_bv_eq : p_bv.toNat = p_v) (hp1_bv : (p_bv + 1#64).toNat = p_v + 1)
    (hw0_get : vs_l.watch_stk[p_v]? = some w0) (hw0_fl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hdst_eq : dst = w0 &&& 0x7FFFFFFF#32)
    (h_nlits_u64 : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hto_skip : TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_l vs_l)
    (hu_init : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat h_l.trail_end.toNat h_b0 vs_b0)
    (hte_gt_init : h_l.trail_end.toNat < h_b0.trail_end.toNat)
    (hfail_l : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_l : Ctx hp h_l vs_l R_ctx_l) (hm0 : LitMem hp h_b0 vs_b0 R_ctx_l R m0)
    (hL : ∀ fail' red' h' vs' R_ctx' m',
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' → LitMem hp h' vs' R_ctx' R m' →
      L_out (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitBfsLoopExpr Val Cont L_out hp h0.values h0.trail h0.watch_vec h0.watch_stk
      src stop_early (h0.cur_vars <<< 1#64, ()) (failed, BitVec.ofNat 64 red, p_bv, ())
      (dst, ()) (h_l.ant_sz - 1#64, ()) h_l.trail_end) m0 := by
  have hb_l := hto_l.base
  have hst_l := hb_l.hdr_step
  have h_l_val : h_l.values = h0.values := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_trl : h_l.trail = h0.trail := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_wv : h_l.watch_vec = h0.watch_vec := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_ws : h_l.watch_stk = h0.watch_stk := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  dsimp only [trLitBfsLoopExpr]
  refine wp_while_state
    (α := Bool × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals)
    (fun (fb, tb, qhb, hb, _, _) => (fb, tb, qhb, hb, ()))
    (fun (_, _, qhb, _, _, _) => h_l.cur_vars.toNat - qhb.toNat)
    (fun (fb, _, qhb, _, h_b, vs_b) mb =>
      TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat h_l.trail_end.toNat h_b vs_b ∧
      h_l.trail_end.toNat ≤ qhb.toNat ∧ qhb.toNat ≤ h_b.trail_end.toNat ∧
      h_l.trail_end.toNat < h_b.trail_end.toNat ∧
      (fb = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
      LitMem hp h_b vs_b R_ctx_l R mb)
    ?_ ?_
  · intro Jlp hJlp
    sym =>
      fsteps
      ftactic =>
        exact hJlp (failed, h_l.ant_sz - 1#64, h_l.trail_end, false, h_b0, vs_b0) m0
          ⟨hu_init, Nat.le_refl _, Nat.le_of_lt hte_gt_init, hte_gt_init, hfail_l, hm0⟩
  · rintro Jlp ⟨fb, tb, qhb, hb, h_b, vs_b⟩ mb
      ⟨hu_b, hqh_ge, hqh_le, hte_gt, hfail_b, hm_b⟩ ihbfs
    rw [Blocks.get_here]
    refine wp_join0 (fun mc => LitMem hp h_b vs_b R_ctx_l R mc) ?_ ?_
    · intro _ mc hmc
      rw [Blocks.get_here]
      exact tr_lit_unroll_del_wp hCtx hDel hw0 hdm0 hsrc_lt hdst_lt0 hdst_gt hp_lt
        hp_bv_eq hp1_bv hw0_get hw0_fl hdst_eq hto_l hto_skip hu_b
        (Nat.le_of_lt hte_gt) hfail_b hcx_l hmc (hL fb)
    · intro Jex hJex
      rw [← h_l_val, ← h_l_wv, ← h_l_ws, ← h_l_trl]
      exact tr_lit_bfs_wp (stop_early := stop_early) (ticks_b := tb) (qhead_b := qhb)
        (hit_b := hb) hw0 hcl0 hsrc_lt hto_l h_nlits_u64 hu_b hqh_ge hqh_le hte_gt
        hfail_b hm_b (fun _ => hJex) (fun fb' tb' qhb' hb' mc hdec
          ⟨h_b', vs_b', hu_b', hqh_ge', hqh_le', hte_gt', hfail_b', hm_b'⟩ =>
          ihbfs (fb', tb', qhb', hb', h_b', vs_b') mc hdec
            ⟨hu_b', hqh_ge', hqh_le', hte_gt', hfail_b', hm_b'⟩)

private theorem tr_lit_bin_step_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l : FullHdr} {vs0 vs_l : ArrVals}
    {src w0 : BitVec 32} {stop_early failed : Bool}
    {off p_v end_v red : Nat} {p_bv : BitVec 64}
    {L_out : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hdm0 : h0.dense_mode = 0#64)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8)
    (hp_lt : p_v < end_v) (hp_bv_eq : p_bv.toNat = p_v) (hp1_bv : (p_bv + 1#64).toNat = p_v + 1)
    (hw0_get : vs_l.watch_stk[p_v]? = some w0) (hw0_fl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (h_ant_gt : 0 < h_l.ant_sz.toNat)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hfail_l : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_l : Ctx hp h_l vs_l R_ctx_l) (hml : LitMem hp h_l vs_l R_ctx_l R ml)
    (hL : ∀ fail' red' h' vs' R_ctx' m',
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' → LitMem hp h' vs' R_ctx' R m' →
      L_out (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitBinStepExpr Val Cont L_out hp h0.values h0.trail h0.watch_vec h0.watch_stk
      src stop_early (h0.cur_vars <<< 1#64, ()) (failed, BitVec.ofNat 64 red, p_bv, ())
      (w0 &&& 0x7FFFFFFF#32, ()) (src ^^^ 1#32, ())) ml := by
  have hb_l := hto_l.base
  have hst_l := hb_l.hdr_step
  have hcv_l : h_l.cur_vars = h0.cur_vars := hb_l.cur_vars_eq
  have hmv_l : h_l.max_vars = h0.max_vars := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_val : h_l.values = h0.values := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_trl : h_l.trail = h0.trail := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_wv : h_l.watch_vec = h0.watch_vec := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_l_ws : h_l.watch_stk = h0.watch_stk := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have hmv := hb_l.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hmv0 : h0.max_vars.toNat < 2 * 2 ^ 28 := hmv_l ▸ hmv
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    have := hb_l.bounds.cur_vars_le; rwa [hcv_l, hmv_l] at this
  have h_nlits_u64 : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat := by bv_omega
  let dst := w0 &&& 0x7FFFFFFF#32
  obtain ⟨_, hdst_lt, _, hto_skip⟩ := hto_l.skip_bin hp_lt hw0_get hw0_fl
  have hdst_lt0 : dst.toNat < 2 * h0.cur_vars.toNat := by rw [← hcv_l]; exact hdst_lt
  have hdst_vlen : (BitVec.setWidth 64 dst).toNat < vs_l.values.length := by
    change (BitVec.setWidth 64 dst).toNat < (vs_l.get .values).length
    rw [hb_l.lens .values (by decide)]; simp only [expectedArrLen]
    have hdw := tr_bv32_setWidth64 dst
    have hmv_eq : h_l.max_vars.toNat = h0.max_vars.toNat := congrArg BitVec.toNat hmv_l
    omega
  dsimp only [trLitBinStepExpr]
  refine wp_join0 (fun mj => mj = ml) ?_ ?_
  · intro _ mj hmj
    subst hmj
    rw [Blocks.get_here]
    sym =>
      fsteps
      ftactic => exact hL failed red h_l vs_l R_ctx_l mj hto_skip hfail_l hcx_l hml
  · intro Jsk hJsk
    rw [litMem_eq_outer hp hst_l] at hml
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso
          have h1 : (h0.cur_vars <<< 1#64).toNat ≤ dst.toNat % 2 ^ 64 := by assumption
          have h2 : dst.toNat % 2 ^ 64 = dst.toNat := Nat.mod_eq_of_lt (by omega)
          rw [h2, show (h0.cur_vars <<< 1#64).toNat = (h0.cur_vars <<< (1 : Nat)).toNat from rfl,
            h_nlits_u64] at h1
          omega
      · ftactic => rfl
      · ftactic => rfl
      · ftactic =>
          rw [← litMem_eq_outer hp hst_l] at hml
          have hdst_gt : src.toNat < dst.toNat := by
            have h1 : ¬ dst ≤ src := by assumption
            exact Nat.lt_of_not_le (fun hle => h1 (BitVec.le_def.mpr hle))
          have hdst_z_sxt : (vs_l.values[(BitVec.setWidth 64 dst).toNat]'hdst_vlen).signExtend 32 =
              0#32 := by
            have hidx_s : (BitVec.setWidth 64 dst).toNat = dst.toNat := tr_bv32_setWidth64 dst
            simpa only [hidx_s, dst] using (by assumption :
              BitVec.signExtend 32 vs_l.values[(w0 &&& 0x7FFFFFFF#32).toNat] = 0#32)
          have hdst_z : vs_l.values[dst.toNat]?.getD 0#8 = 0#8 := by
            have hd_len : dst.toNat < vs_l.values.length := by
              rwa [tr_bv32_setWidth64] at hdst_vlen
            have hg : vs_l.values[dst.toNat]?.getD 0#8 = vs_l.values[dst.toNat]'hd_len := by
              simp [List.getElem?_eq_getElem hd_len]
            have hdom := hw0.vals_domain dst.toNat hdst_lt0
            rw [← hb_l.values_eq] at hdom
            have hsz : (vs_l.values[dst.toNat]'hd_len).signExtend 32 = 0#32 := by
              have hidx_s : (BitVec.setWidth 64 dst).toNat = dst.toNat := tr_bv32_setWidth64 dst
              simpa only [hidx_s] using hdst_z_sxt
            exact hg ▸ tr_vals_zero_of_domain (hg ▸ hdom) rfl hsz
          have hsrc_z : vs_l.values[src.toNat]?.getD 0#8 = 0#8 := hb_l.values_eq ▸ hsrc0
          have hinit := TransUnrollInv.init hw0 hb_l.bounds hb_l.lens hb_l.values_eq
            hb_l.trail_end_eq hcv_l (hcv_l.symm ▸ hsrc_lt) hsrc_z
          dsimp only at hinit
          obtain ⟨hsaved_lt, hu_init, hte_gt_init⟩ := hinit
          have hte_bv_l : h_l.trail_end.toNat < 2 ^ 64 := by
            have := hb_l.bounds.trail_end_le; have := hb_l.bounds.cur_vars_le; omega
          have hnot_src_lt0 : (src ^^^ 1#32).toNat < vs_l.values.length := by
            rw [tr_bv32_xor1]
            change src.toNat ^^^ 1 < (vs_l.get .values).length
            rw [hb_l.lens .values (by decide)]; simp only [expectedArrLen]
            have hmv_eq : h_l.max_vars.toNat = h0.max_vars.toNat := congrArg BitVec.toNat hmv_l
            have := litNeg_lt_two_mul hsrc_lt; omega
          have hsrc_lt0 : src.toNat < vs_l.values.length := by
            change src.toNat < (vs_l.get .values).length
            rw [hb_l.lens .values (by decide)]; simp only [expectedArrLen]
            have hmv_eq : h_l.max_vars.toNat = h0.max_vars.toNat := congrArg BitVec.toNat hmv_l
            omega
          have hsaved_trl : h_l.trail_end.toNat < vs_l.trail.length := by
            change h_l.trail_end.toNat < (vs_l.get .trail).length
            rw [hb_l.lens .trail (by decide)]; simp only [expectedArrLen]
            have := hb_l.bounds.cur_vars_le; omega
          have htrl_mul : (h_l.trail_end * 4#64).toNat / 4 = h_l.trail_end.toNat := by
            have := hb_l.bounds.trail_end_le; have := hb_l.bounds.cur_vars_le; bv_omega
          have hte1_bv : h_l.trail_end + 1#64 = h_l.trail_end + 1#64 := rfl
          have hsrc_bv : (BitVec.setWidth 64 src).toNat = src.toNat := tr_bv32_setWidth64 src
          have hnot_bv : (BitVec.setWidth 64 (src ^^^ 1#32)).toNat = src.toNat ^^^ 1 := by
            rw [tr_bv32_setWidth64, tr_bv32_xor1]
          rw [litMem_eq_outer hp hst_l] at hml
          dsimp only
          sym =>
            fsteps
            ftactic =>
              rename_i pk_v1 hpk_v1 _ _ _ pk_v2 hpk_v2 _ _ _ pk_t hpk_t _ _ m' hm_init
              have hpk_v2_eq : pk_v2 = (vs_l.values.set (src.toNat ^^^ 1) 1#8).set
                  src.toNat 0xFF#8 := by
                rw [hpk_v2, hpk_v1, tr_bv32_xor1]
              have hpk_t_eq : pk_t = vs_l.trail.set h_l.trail_end.toNat
                  (BitVec.ofNat 32 (src.toNat ^^^ 1)) := by
                rw [hpk_t, htrl_mul]
                congr 1
                apply BitVec.eq_of_toNat_eq
                rw [tr_bv32_xor1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := litNeg_lt_two_mul hsrc_lt; omega)]
              let h_b0 := h_l.set_trail_end (h_l.trail_end + 1#64)
              let vs_b0 := (vs_l.set .values ((vs_l.values.set (src.toNat ^^^ 1) 1#8).set
                src.toNat 0xFF#8)).set .trail (vs_l.trail.set h_l.trail_end.toNat
                  (BitVec.ofNat 32 (src.toNat ^^^ 1)))
              have hm_b0 : LitMem hp h_b0 vs_b0 R_ctx_l R m' := by
                rw [litMem_eq_unroll hp hu_init.hdr_eq]
                erw [ArrSet.set_of_not_mem (h := h_l) (as := transLitRestArrs)
                  (vs := vs_l.set .values _) (a := .trail) (by decide),
                  ArrSet.set_of_not_mem (h := h_l) (as := transLitRestArrs)
                    (vs := vs_l) (a := .values) (by decide)]
                rw [h_l_val, h_l_trl, h_l_wv, h_l_ws]
                rw [hpk_v2_eq, hpk_t_eq] at hm_init
                have hfl_l : h_l.flags = h0.flags := by
                  rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
                have hrest_l : ArrSet h_l transLitRestArrs vs_l =
                    ArrSet h0 transLitRestArrs vs_l :=
                  ArrSet.congr_hdr (by
                    rw [TransLitHdrStep] at hst_l; rw [hst_l]; cases h_l; cases h0; rfl)
                rw [hfl_l, hrest_l]
                dsimp only [vs_b0, ArrVals.set]
                simp only [sep_assoc] at hm_init ⊢
                exact hm_init
              exact tr_lit_bfs_loop_wp hCtx hDel hw0 hcl0 hdm0 hsrc_lt hdst_lt0 hdst_gt hp_lt
                hp_bv_eq hp1_bv hw0_get hw0_fl rfl h_nlits_u64 hto_l hto_skip hu_init
                hte_gt_init hfail_l hcx_l hm_b0 hL

/-- Context-parameterized soundness proof for `kissat_transitive_reduce_literal`. -/
public theorem kissat_transitive_reduce_literal_wp_ctx {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec Ctx)) :
    ∀ a m Q X, transitiveReduceLiteralCtxSpec Ctx a m Q X →
      Func.wp Γ kissat_transitive_reduce_literal_body a m Q X := by
  rintro ⟨hp, src, stop_early, ⟨⟩⟩ m0 Q X
    ⟨h0, F0, F_cur, vs0, R_ctx0, R, hb0, hl0, hw0, hwat0, hcl0, hdm0, hsrc_lt, hcx0, hm0, hQ⟩
  have hmv := hb0.max_vars_lt; have hwc := hb0.wcap_lt; unfold dimacsBound at hmv hwc
  have hcv0 := hb0.cur_vars_le
  have hsrc_vlen : src.toNat < vs0.values.length := by
    change src.toNat < (vs0.get .values).length
    rw [hl0 .values (by decide)]; simp [expectedArrLen]; omega
  have hshl_eq : (BitVec.setWidth 64 src <<< (1 : Nat)).toNat = 2 * src.toNat := by bv_omega
  have hwv_len0 : vs0.watch_vec.length = 4 * h0.max_vars.toNat := by
    change (vs0.get .watch_vec).length = _; rw [hl0 .watch_vec (by decide)]; simp [expectedArrLen]
  have hw0_b : (BitVec.setWidth 64 src <<< (1 : Nat)).toNat < vs0.watch_vec.length := by
    rw [hshl_eq, hwv_len0]; omega
  have hwv_b : 2 * src.toNat + 1 < vs0.watch_vec.length := by rw [hwv_len0]; omega
  have hsrc_idx : (BitVec.setWidth 64 src).toNat = src.toNat := tr_bv32_setWidth64 src
  rw [← litMem_eq_arrSet hp h0 vs0 R_ctx0 R] at hm0
  unfold Func.wp kissat_transitive_reduce_literal_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 vs0 R_ctx0 m0
          (transLitFrame_of_hdrStep (by rw [TransLitHdrStep]; cases h0; rfl) hdm0 hcl0)
          rfl hb0 hl0 hw0 hwat0 (fun h => by cases h) hcx0 (by
            rw [← litMem_eq_arrSet hp h0 vs0 R_ctx0 R]; exact hm0)
    · ftactic =>
        exact hQ true h0 vs0 R_ctx0 m0
          (transLitFrame_of_hdrStep (by rw [TransLitHdrStep]; cases h0; rfl) hdm0 hcl0)
          rfl hb0 hl0 hw0 hwat0 (fun h => by cases h) hcx0 (by
            rw [← litMem_eq_arrSet hp h0 vs0 R_ctx0 R]; exact hm0)
    · ftactic =>
        have hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8 := by
          have hg : vs0.values[src.toNat]?.getD 0#8 = vs0.values[src.toNat]'hsrc_vlen := by
            simp [List.getElem?_eq_getElem hsrc_vlen]
          have hdom := hw0.vals_domain src.toNat hsrc_lt
          exact hg ▸ tr_vals_zero_of_domain (hg ▸ hdom) rfl (by assumption)
        have h_idx1 :
            ((BitVec.setWidth 64 src <<< (1 : Nat)).toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
              2 ^ 64 / 4 = 2 * src.toNat + 1 := by bv_omega
        have hsz_nz : (BitVec.setWidth 64 (vs0.watch_vec[2 * src.toNat + 1]'hwv_b) == 0#64) =
            false := by
          rw [beq_eq_false_iff_ne]; intro h0v
          apply hc
          simp only [h_idx1]
          exact h0v
        obtain ⟨hsz_pos, hend_le_wlen, hoff_nat, hsz_nat, hend_nat⟩ :=
          tr_lit_init_bounds hw0 hb0 hl0 hdm0 hsrc_lt hsz_nz
        let off := watchOff vs0.watch_vec src.toNat
        let sz := watchSize vs0.watch_vec src.toNat
        let end_v := off + sz
        let not_src := src ^^^ 1#32
        have hnot_src_lt : not_src.toNat < 2 * h0.cur_vars.toNat := by
          rw [show not_src = src ^^^ 1#32 from rfl, tr_bv32_xor1]
          exact litNeg_lt_two_mul hsrc_lt
        have hidx0 : (BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat / 4 =
            (BitVec.setWidth 64 src <<< (1 : Nat)).toNat := by bv_omega
        have hidx1_mul :
            ((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
              2 * src.toNat + 1 := by bv_omega
        have hw0_b' : (BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat / 4 <
            vs0.watch_vec.length := by rw [hidx0]; exact hw0_b
        have hoff_nat' :
            (BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat
              / 4]'hw0_b')).toNat = watchOff vs0.watch_vec src.toNat := by
          simp only [hidx0]; exact hoff_nat
        have hend_nat' :
            (BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat
                / 4]'hw0_b') +
              BitVec.setWidth 64 (vs0.watch_vec[((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64) *
                4#64).toNat / 4]'(by rw [hidx1_mul]; exact hwv_b))).toNat =
              watchOff vs0.watch_vec src.toNat + watchSize vs0.watch_vec src.toNat := by
          simp only [hidx0, hidx1_mul]; exact hend_nat
        refine wp_while_break_state
          (α := Val i64 × Nat × FullHdr × ArrVals × (Mem 64 → Prop) × Bool)
          (β := Bool × BitVec 64 × Nat × FullHdr × ArrVals × (Mem 64 → Prop))
          (fun (failed, p_fin, red, _, _, _) => (failed, BitVec.ofNat 64 red, p_fin, ()))
          (fun (failed, p_fin, red, h_c, vs_c, R_ctx_c) mb =>
            red ≤ end_v - off ∧
            TransOuterInv F0 F_cur h0 vs0 src.toNat off p_fin.toNat end_v red h_c vs_c ∧
            (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
            Ctx hp h_c vs_c R_ctx_c ∧ LitMem hp h_c vs_c R_ctx_c R mb)
          (fun (p, red, _, _, _, failed) => (failed, BitVec.ofNat 64 red, p, ()))
          (fun (p, _, _, _, _, _) => end_v - p.toNat)
          (fun (p, red, h_l, vs_l, R_ctx_l, failed) ml =>
            TransOuterInv F0 F_cur h0 vs0 src.toNat off p.toNat end_v red h_l vs_l ∧
            (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
            Ctx hp h_l vs_l R_ctx_l ∧ LitMem hp h_l vs_l R_ctx_l R ml)
          ?_ ?_ ?_
        · rintro B ⟨failed, p_fin, red, h_c, vs_c, R_ctx_c⟩ mb
            ⟨hred_le, hto_c, hfail_c, hcx_c, hmb⟩
          rw [Blocks.get_here]
          have h_wv_c : h0.watch_vec = h_c.watch_vec := by
            rw [hto_c.base.hdr_step]; cases h0; rfl
          have h_ws_c : h0.watch_stk = h_c.watch_stk := by
            rw [hto_c.base.hdr_step]; cases h0; rfl
          rw [h_wv_c, h_ws_c]
          exact tr_lit_post_wp hCtx hAu hw0 hwat0 hdm0 hcl0 hsrc_lt rfl rfl rfl hend_le_wlen
            hoff_nat' hend_nat' hred_le hto_c hfail_c hcx_c hmb hQ
        · rintro B L ⟨p, red, h_l, vs_l, R_ctx_l, failed⟩ ml hB hL
            ⟨hto_l, hfail_l, hcx_l, hml⟩
          rw [Blocks.get_here]
          have hb_l := hto_l.base
          have hst_l := hb_l.hdr_step
          have hcv_l : h_l.cur_vars = h0.cur_vars := hb_l.cur_vars_eq
          have hmv_l : h_l.max_vars = h0.max_vars := by
            rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
          have h_nlits_u64 : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat := by
            bv_omega
          have h_wcap_l : h_l.wcap.toNat = h0.wcap.toNat := by
            rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
          have h_wstk_len_l : vs_l.watch_stk.length = h0.wcap.toNat := by
            change (vs_l.get .watch_stk).length = _
            rw [hb_l.lens .watch_stk (by decide)]; simp [expectedArrLen, h_wcap_l]
          have h_p_bnd : p.toNat < 2 ^ 64 := p.isLt
          have h_red_end : red ≤ end_v - off :=
            Nat.le_trans hto_l.red_le (by have := hto_l.p_le_end; omega)
          rw [litMem_eq_outer hp hst_l] at hml
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [← litMem_eq_outer hp hst_l] at hml
                exact hB (failed, p, red, h_l, vs_l, R_ctx_l) ml
                  ⟨h_red_end, hto_l, hfail_l, hcx_l, hml⟩
            · ftactic =>
                have hp_lt : p.toNat < end_v := by
                  have h1 : p.toNat <
                      (BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) *
                        4#64).toNat / 4]'hw0_b') +
                        BitVec.setWidth 64 (vs0.watch_vec[((BitVec.setWidth 64 src <<< (1 : Nat) +
                          1#64) * 4#64).toNat / 4]'(by rw [hidx1_mul]; exact hwv_b))).toNat := by
                    assumption
                  omega
                have hp_wc : p.toNat < vs_l.watch_stk.length := by
                  have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                  rw [h_wstk_len_l, ← h_wcap_l]; omega
                have hp_idx : (p * 4#64).toNat / 4 = p.toNat := by
                  have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                  rw [← h_wcap_l] at hwc; bv_omega
                have hp_idx' : p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p.toNat := by
                  have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                  rw [← h_wcap_l] at hwc; bv_omega
                have hp_idx_wc : p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs_l.watch_stk.length := by
                  rw [hp_idx']; exact hp_wc
                let w0 := vs_l.watch_stk[p.toNat]'hp_wc
                have hw0_get : vs_l.watch_stk[p.toNat]? = some w0 :=
                  List.getElem?_eq_getElem hp_wc
                have hw0_ld : ∀ pf, vs_l.watch_stk[(p * 4#64).toNat / 4]'pf = w0 := fun pf =>
                  Option.some.inj
                    ((List.getElem?_eq_getElem pf).symm.trans (by rw [hp_idx]; exact hw0_get))
                have hw0_ld' : ∀ pf,
                    vs_l.watch_stk[p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'pf = w0 := fun pf =>
                  Option.some.inj
                    ((List.getElem?_eq_getElem pf).symm.trans (by rw [hp_idx']; exact hw0_get))
                have h_ant_gt : 0 < h_l.ant_sz.toNat := by assumption
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [← litMem_eq_outer hp hst_l] at hml
                      exact hB (failed, p, red, h_l, vs_l, R_ctx_l) ml
                        ⟨h_red_end, hto_l, hfail_l, hcx_l, hml⟩
                  · ftactic =>
                      rw [← litMem_eq_outer hp hst_l] at hml
                      have hfl_0 : (w0 &&& 0x80000000#32) = 0#32 := by
                        rw [← hw0_ld' hp_idx_wc]; assumption
                      obtain ⟨hp2_le, hto_lg⟩ := hto_l.skip_large hp_lt hw0_get hfl_0
                      have hp2_bv : (p + 2#64).toNat = p.toNat + 2 := by
                        have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                        rw [← h_wcap_l] at hwc; bv_omega
                      exact hL (p + 2#64, red, h_l, vs_l, R_ctx_l, failed) ml
                        (by dsimp only; rw [hp2_bv]; omega)
                        ⟨by rw [hp2_bv]; exact hto_lg, hfail_l, hcx_l, hml⟩
                  · ftactic =>
                      rw [← litMem_eq_outer hp hst_l] at hml
                      have hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                        intro h
                        apply (by assumption : ¬ (vs_l.watch_stk[p.toNat * (4 % 2 ^ 64) % 2 ^ 64
                          / 4]'hp_idx_wc &&& 0x80000000#32) = 0#32)
                        rw [hw0_ld']; exact h
                      have hp1_bv : (p + 1#64).toNat = p.toNat + 1 := by
                        have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                        rw [← h_wcap_l] at hwc; bv_omega
                      rw [hw0_ld]
                      exact tr_lit_bin_step_wp hCtx hDel hw0 hcl0 hdm0 hsrc_lt hsrc0 hp_lt rfl
                        hp1_bv hw0_get hfl_ne h_ant_gt hto_l hfail_l hcx_l hml
                        (fun fail' red' h' vs' R_ctx' m' hto' hfail' hcx' hm' =>
                          hL (p + 1#64, red', h', vs', R_ctx', fail') m'
                            (by dsimp only; rw [hp1_bv]; omega)
                            ⟨by rw [hp1_bv]; exact hto', hfail', hcx', hm'⟩)
            · ftactic =>
                rw [← litMem_eq_outer hp hst_l] at hml
                exact hB (failed, p, red, h_l, vs_l, R_ctx_l) ml
                  ⟨h_red_end, hto_l, hfail_l, hcx_l, hml⟩
            · ftactic =>
                rw [← litMem_eq_outer hp hst_l] at hml
                exact hB (failed, p, red, h_l, vs_l, R_ctx_l) ml
                  ⟨h_red_end, hto_l, hfail_l, hcx_l, hml⟩
        · intro B L hB hL
          sym =>
            fsteps
            ftactic =>
              have h_p_off :
                  (BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) *
                    4#64).toNat / 4]'hw0_b')).toNat = off := hoff_nat'
              refine hL (_, 0, h0, vs0, R_ctx0, false) m0 ?_
              refine ⟨?_, (fun h => by cases h), hcx0, hm0⟩
              · rw [h_p_off]
                exact TransOuterInv.init hb0 hl0 hw0 hwat0 hdm0 hsrc_lt hsz_pos

/-- Standalone soundness proof for `kissat_transitive_reduce_literal` against
`Spec.Transitive.transitiveReduceLiteralSpec`. -/
public theorem kissat_transitive_reduce_literal_wp (Γ : Env)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec EmpCtx))
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec EmpCtx)) :
    ∀ a m Q X, transitiveReduceLiteralSpec a m Q X →
      Func.wp Γ kissat_transitive_reduce_literal_body a m Q X := by
  rintro a m Q X ⟨h, F0, F_cur, vs, R, hb, hl, hw, hwat, hcl0, hdm0, hsrc_lt, hm, hQ⟩
  refine kissat_transitive_reduce_literal_wp_ctx transLitCtxOk_emp hDel hAu a m Q X
    ⟨h, F0, F_cur, vs, emp, R, hb, hl, hw, hwat, hcl0, hdm0, hsrc_lt, rfl,
      by framecalc, fun ok h' vs' R' m' hf ha hb' hl' hw' hwat' hu hc' hm' => ?_⟩
  rw [hc'] at hm'
  exact hQ ok h' vs' m' hf ha hb' hl' hw' hwat' hu (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
