/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitPost
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitBfs
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduce_literal
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem litMem_folded_to_arrSet {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}
    (hm : LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m := by
  rw [litMem_eq_arrSet] at hm
  rwa [show (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆
      R_ctx ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) from by ac_rfl]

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
  have hshl : (BitVec.setWidth 64 src <<< (1 : Nat)).toNat = 2 * src.toNat := by grind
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
    rw [← hsz_eq]; grind
  exact ⟨hsz_pos, hbnd, hoff_eq, hsz_eq, by grind⟩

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
    (hsub_l : WatchSliceOk F_cur h_u.cur_vars.toNat h_u.arena_len.toNat vs_u.arena vs_u.watch_stk
      dst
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

private theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

private theorem m6ExtW2aRel_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRel e1 e2) (h23 : M6ExtW2aRel e2 e3) : M6ExtW2aRel e1 e3 := fun h1 =>
  let ⟨hi2, hw12⟩ := h12 h1
  let ⟨hi3, hw23⟩ := h23 hi2
  ⟨hi3, fun k hk1 hk8 => (hw23 k hk1 hk8).trans (hw12 k hk1 hk8)⟩

private theorem transLitHdrStep_ant_sz (h : FullHdr) (as' : BitVec 64) :
    TransLitHdrStep h (h.set_ant_sz as') := by
  rw [TransLitHdrStep]; cases h; rfl

private theorem transUnrollInv_addTicks_ant_sz {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_c : FullHdr} {vs0 vs_l vs_c : ArrVals} {src saved : Nat}
    (ticks as' : BitVec 64)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src saved h_c vs_c) :
    TransUnrollInv F0 F_cur h0 vs0
      ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as') vs_l src saved
      ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') vs_c := by
  have heq := hu.hdr_eq
  have hpr : h_c.probing = h_l.probing := by rw [heq]; rfl
  have hst : h_c.search_ticks = h_l.search_ticks := by rw [heq]; rfl
  have h_tick_eq :
      (Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as' =
        ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').set_trail_end h_c.trail_end := by
    unfold Spec.Tiers.addTicksHdr
    rw [hpr]
    split
    · rw [heq]; cases h_l; rfl
    · rw [hst, heq]; cases h_l; rfl
  have h_cfg_c : h_c.CfgEq ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') := by
    unfold Spec.Tiers.addTicksHdr; split <;> (cases h_c; rfl)
  have h_l_te : ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').trail_end = h_l.trail_end := by
    unfold Spec.Tiers.addTicksHdr; split <;> rfl
  have h_c_te : ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as').trail_end = h_c.trail_end := by
    unfold Spec.Tiers.addTicksHdr; split <;> rfl
  have h_l_cv : ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').cur_vars = h_l.cur_vars := by
    unfold Spec.Tiers.addTicksHdr; split <;> rfl
  have hb_u : DenseHdrBounds ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') :=
    denseHdrBounds_of_transLitHdrStep
      (transLitHdrStep_trans (transLitHdrStep_addTicksHdr h_c ticks)
        (transLitHdrStep_ant_sz _ as')) hu.bounds
  exact
    { hu with
      saved_eq := h_l_te ▸ hu.saved_eq
      saved_le_te := h_c_te ▸ hu.saved_le_te
      vals_pres := h_l_cv ▸ hu.vals_pres
      vals_hi_pres := h_l_cv ▸ hu.vals_hi_pres
      bfs_trl_inv := h_l_cv ▸ h_c_te ▸ hu.bfs_trl_inv
      bfs_vars_nodup := h_c_te ▸ hu.bfs_vars_nodup
      vals_only_trl := h_l_cv ▸ h_c_te ▸ hu.vals_only_trl
      hdr_eq := by rw [h_tick_eq]; rfl
      bounds := hb_u
      lens := arrLensOk_congr_hdr h_cfg_c hu.lens }

private theorem transOuterBase_hdrStep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h1 h2 : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hst0 : TransLitHdrStep h0 h1) (h12 : TransLitHdrStep h1 h2)
    (hb : TransOuterBase F0 F_cur h_pre vs0 src off end_v h1 vs) :
    TransOuterBase F0 F_cur h0 vs0 src off end_v h2 vs := by
  have hcv : h2.cur_vars = h1.cur_vars := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have hal : h2.arena_len = h1.arena_len := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have hwl : h2.wlen = h1.wlen := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have hoom : h2.oom = h1.oom := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have hdm : h2.dense_mode = h1.dense_mode := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have h01 : h0.trail_end = h_pre.trail_end := by
    have : h0.trail_end = h1.trail_end := by rw [TransLitHdrStep] at hst0; rw [hst0]; rfl
    exact this.trans hb.trail_end_eq
  exact
    { hdr_step := transLitHdrStep_trans hst0 h12
      bounds := { denseHdrBounds_of_transLitHdrStep h12 hb.bounds with }
      lens := arrLensOk_congr_hdr (transLitHdrStep_cfgEq h12) hb.lens
      nonactive_eq := hb.nonactive_eq
      values_eq := hb.values_eq
      trail_pref := fun i hi => hb.trail_pref i (h01 ▸ hi)
      off_le_end := hb.off_le_end
      src_off := hb.src_off
      src_sz := hb.src_sz
      end_le_wlen := hwl ▸ hb.end_le_wlen
      off_pos := hb.off_pos
      other_bounds := fun l hl hls => hwl ▸ hb.other_bounds l (hcv ▸ hl) hls
      other_pos_off := fun l hl hls => hb.other_pos_off l (hcv ▸ hl) hls
      disjoint_all := fun l1 l2 h1l h2l => hb.disjoint_all l1 l2 (hcv ▸ h1l) (hcv ▸ h2l)
      other_no_sent := fun l hl hls => hb.other_no_sent l (hcv ▸ hl) hls
      other_slices := fun l hl => hcv ▸ hal ▸ hb.other_slices l (hcv ▸ hl)
      other_watch_ok := fun hdm2 l hl =>
        hcv ▸ hal ▸ hoom ▸ hb.other_watch_ok (hdm ▸ hdm2) l (hcv ▸ hl) }

private theorem transOuterInv_hdrStep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h1 h2 : FullHdr} {vs0 vs : ArrVals} {src off p end_v red : Nat}
    (hst0 : TransLitHdrStep h0 h1) (h12 : TransLitHdrStep h1 h2)
    (hi : TransOuterInv F0 F_cur h_pre vs0 src off p end_v red h1 vs) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v red h2 vs := by
  have hcv : h2.cur_vars = h1.cur_vars := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  have hal : h2.arena_len = h1.arena_len := by rw [TransLitHdrStep] at h12; rw [h12]; rfl
  exact
    { base := transOuterBase_hdrStep hst0 h12 hi.base
      off_le_p := hi.off_le_p
      p_le_end := hi.p_le_end
      red_le := hi.red_le
      src_pref := hcv ▸ hal ▸ hi.src_pref
      src_rem := hcv ▸ hal ▸ hi.src_rem
      src_pairs_eq := hi.src_pairs_eq }

private theorem litMem_eq_addTicks (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R_ctx R : Mem 64 → Prop) :
    LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
          array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆
          ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R)) := by
  unfold LitMem; ac_rfl

private abbrev trLitDelPhaseExpr (V : Ty → Type) (L : List Ty → Type)
    (L_brk L_lp : L [.bool, i64, i64])
    (hp h0_watch_stk : V i64) (src dst_v : V i32) (p_out red_v : V i64)
    (p_65 : Tup V [.bool, i64, i64, .bool]) : Expr V L [.bool] :=
  Expr.group (fun (_Js_7 : Tup L [[i64]]) => Blocks.cons (fun (p_73 : Tup V [i64]) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_out, Arg.imm 1, ()) }
      fun p_74 =>
    Expr.jnz (Arg.var p_65.fst)
      (Expr.jump L_brk (Arg.var p_65.fst, Arg.var p_73.fst, Arg.var p_74.fst, ())) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
      fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl
        args := (Arg.var ld, Arg.imm 0, ()) }
      fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.jump L_brk (Arg.var p_65.fst, Arg.var p_73.fst, Arg.var p_74.fst, ()))
      (Expr.jump L_lp (Arg.var p_65.fst, Arg.var p_73.fst, Arg.var p_74.fst, ()))))
    Blocks.nil)
  fun Js => Expr.jnz (Arg.var p_65.snd.snd.snd.fst) (
    Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch"
      (Arg.var hp, Arg.var dst_v, Arg.var src, ()) fun _p_73 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64
        args := (Arg.var hp, Arg.imm 800, ()) }
      fun p_74 => Expr.load i64 (Arg.var p_74.fst) fun ld =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.lshr i32
        args := (Arg.var src, Arg.imm 1, ()) }
      fun p_75 => Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_75.fst, ()) }
        fun p_76 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64
        args := (Arg.var p_76.fst, Arg.imm 4, ()) }
      fun p_77 => Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var ld, Arg.var p_77.fst, ()) }
        fun p_78 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.lshr i32
        args := (Arg.var src, Arg.imm 1, ()) }
      fun p_79 => Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_79.fst, ()) }
        fun p_80 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64
        args := (Arg.var p_80.fst, Arg.imm 4, ()) }
      fun p_81 => Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var ld, Arg.var p_81.fst, ()) }
        fun p_82 =>
    Expr.load i32 (Arg.var p_82.fst) fun ld_12 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.or i32
        args := (Arg.var ld_12, Arg.imm 16, ()) }
      fun p_83 => Expr.store (Arg.var p_83.fst) (Arg.var p_78.fst) (
    Expr.let_
      { sig := [i32, i32], code := OpCode.lshr i32
        args := (Arg.var dst_v, Arg.imm 1, ()) }
      fun p_84 => Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_84.fst, ()) }
        fun p_85 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64
        args := (Arg.var p_85.fst, Arg.imm 4, ()) }
      fun p_86 => Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var ld, Arg.var p_86.fst, ()) }
        fun p_87 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.lshr i32
        args := (Arg.var dst_v, Arg.imm 1, ()) }
      fun p_88 => Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_88.fst, ()) }
        fun p_89 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64
        args := (Arg.var p_89.fst, Arg.imm 4, ()) }
      fun p_90 => Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var ld, Arg.var p_90.fst, ()) }
        fun p_91 =>
    Expr.load i32 (Arg.var p_91.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld, Arg.imm 16, ()) }
      fun p_92 => Expr.store (Arg.var p_92.fst) (Arg.var p_87.fst) (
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
      fun p_93 => Expr.load i64 (Arg.var p_93.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
      fun p_94 => Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1048, ()) }
        fun p_95 =>
    Expr.store (Arg.var p_94.fst) (Arg.var p_95.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))))))
    (Expr.jump Js.fst (Arg.var red_v, ()))

private abbrev trLitUnrollDelExpr (V : Ty → Type) (L : List Ty → Type)
    (L_brk L_lp : L [.bool, i64, i64])
    (hp h0_trail h0_values h0_watch_stk : V i64)
    (src dst_v : V i32) (p_out red_v saved_v : V i64)
    (p_65 : Tup V [.bool, i64, i64, .bool]) : Expr V L [.bool] :=
  Expr.call (as := [i64, i64]) (bs := []) "kissat_add_ticks"
    (Arg.var hp, Arg.var p_65.snd.fst, ()) (fun _p_67 =>
  Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (p_68 : Tup V [i64]) =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
      fun p_69 => Expr.store (Arg.var p_68.fst) (Arg.var p_69.fst)
      (Expr.group (fun (Js_6 : Tup L [[]]) => Blocks.cons (fun (_p_70 : Tup V []) =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 144, ()) }
          fun p_71 => Expr.load i64 (Arg.var p_71.fst) fun ld_11 =>
        Expr.let_
          { sig := [i64, i64]
            code := OpCode.cmp CmpOp.ugt i64 .bool rfl
            args := (Arg.var ld_11, Arg.var saved_v, ()) }
          fun p_72 => Expr.jnz (Arg.var p_72.fst) (
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64
                args := (Arg.var hp, Arg.imm 144, ()) }
              fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64
                args := (Arg.var ld, Arg.imm 1, ()) }
              fun p => Expr.let_
                { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 144, ()) }
                fun p_73 =>
            Expr.store (Arg.var p.fst) (Arg.var p_73.fst) (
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
              fun p_76 =>
            Expr.store (Arg.var p_76.fst) (Arg.var p.fst) (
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
              fun p_77 =>
            Expr.store (Arg.var p_77.fst) (Arg.var p.fst) (Expr.jump Js_6.fst ())))) (
        trLitDelPhaseExpr V L L_brk L_lp hp h0_watch_stk src dst_v p_out red_v p_65)) Blocks.nil)
      fun (Js : Tup L [[]]) => Expr.jump Js.fst ())) Blocks.nil)
  fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
    fun p_68 => Expr.load i64 (Arg.var p_68.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
      args := (Arg.var ld, Arg.var p_65.snd.fst, ()) } fun p_69 =>
  Expr.jnz (Arg.var p_69.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
      fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ld, Arg.var p_65.snd.fst, ()) }
      fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.imm 0, ())))

private theorem tr_lit_del_phase_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_r : FullHdr} {ext_tk : List (BitVec 64)} {vs0 vs_r : ArrVals}
    {src dst w0 : BitVec 32} {off p_v end_v red : Nat} {p_bv ticks_c qhead_c : BitVec 64}
    {fail_c hit_c : Bool} {L_brk L_lp : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mr : Mem 64}
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat) (hdst_lt : dst.toNat < 2 * h0.cur_vars.toNat)
    (hdst_gt : src.toNat < dst.toNat) (hp_lt : p_v < end_v) (hp_bv_eq : p_bv.toNat = p_v)
    (hp1_bv : (p_bv + 1#64).toNat = p_v + 1)
    (hw0_get : vs_r.watch_stk[p_v]? = some w0) (hw0_fl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (_hdst_eq : dst = w0 &&& 0x7FFFFFFF#32)
    (hto_r : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_r vs_r)
    (hto_skip_r : TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_r vs_r)
    (h_r_stk : h_r.watch_stk = h0.watch_stk) (h_r_flg : h_r.flags = h0.flags)
    (h_r_wc : h_r.wcap = h0.wcap)
    (hfail_c : fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_r : Ctx hp h_r vs_r R_ctx_l)
    (hmr : LitMem hp h_r vs_r R_ctx_l (array64 (hp - 2304#64) ext_tk ⋆ R) mr)
    (hBrk : ∀ red' h' vs' R_ctx' m',
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext_tk ⋆ R) m' →
      L_brk (fail_c, BitVec.ofNat 64 red', p_bv + 1#64, ()) m')
    (hLp : ∀ red' h' vs' R_ctx' m',
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext_tk ⋆ R) m' →
      L_lp (fail_c, BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitDelPhaseExpr Val Cont L_brk L_lp hp h0.watch_stk src dst p_bv
      (BitVec.ofNat 64 red) (fail_c, ticks_c, qhead_c, hit_c, ())) mr := by
  dsimp only [trLitDelPhaseExpr]
  refine wp_join_state1 (t := i64)
    (α := Nat × FullHdr × ArrVals × (Mem 64 → Prop))
    (fun (r', _, _, _) => BitVec.ofNat 64 r')
    (fun (r', h_f, vs_f, R_ctx_f) mf =>
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v r' h_f vs_f ∧
      Ctx hp h_f vs_f R_ctx_f ∧
      LitMem hp h_f vs_f R_ctx_f (array64 (hp - 2304#64) ext_tk ⋆ R) mf) ?_ ?_
  · rintro _ ⟨r', h_f, vs_f, R_ctx_f⟩ mf ⟨hto_f, hcx_f, hmf⟩
    rw [Blocks.get_here]
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic => exact hBrk r' h_f vs_f R_ctx_f mf hto_f hfail_c hcx_f hmf
      · ftactic => exact hBrk r' h_f vs_f R_ctx_f mf hto_f hfail_c hcx_f hmf
      · ftactic => exact hLp r' h_f vs_f R_ctx_f mf hto_f hfail_c hcx_f hmf
  · intro Jfin hJfin
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmr' :
              (Eq (h_r.At hp) ⋆ ArrSet h_r transLitArrs vs_r ⋆ R_ctx_l ⋆
                (array64 (hp - 2304#64) ext_tk ⋆ R)) mr := by
            rw [← litMem_eq_arrSet]; exact hmr
          apply wp_call_of_spec
          refine hDel (hp, dst, src, ()) mr _ _ ⟨h_r, vs_r, R_ctx_l,
            array64 (hp - 2304#64) ext_tk ⋆ R,
            hto_r.base.bounds, hto_r.base.lens, fun hdl => ?_, hcx_r, hmr',
            fun wvec' wstk' wu' R_ctx' m_del hl_del hws hows hout hsl _ hsub_l
              hcx_del hm_del => ?_⟩
          · exact hto_r.base.other_bounds dst.toNat hdl (by omega)
          · let h_del := h_r.set_wusable wu'
            let vs_del := (vs_r.set .watch_vec wvec').set .watch_stk wstk'
            have h_del_flg : h_del.flags = h0.flags := h_r_flg
            have h_del_stk : h_del.watch_stk = h0.watch_stk := h_r_stk
            have h_del_mv : h_del.max_vars = h_r.max_vars := rfl
            have h_del_wc : h_del.wcap = h0.wcap := h_r_wc
            have hmv_r := hto_r.base.bounds.max_vars_lt; unfold dimacsBound at hmv_r
            have hwc_r := hto_r.base.bounds.wcap_lt; unfold dimacsBound at hwc_r
            have h_flg_len : vs_del.flags.length = h_r.max_vars.toNat := by
              change (vs_del.get .flags).length = _
              rw [hl_del .flags (by decide)]; simp only [expectedArrLen]
              change (h_r.set_wusable wu').max_vars.toNat = _
              rw [show (h_r.set_wusable wu').max_vars = h_del.max_vars from rfl, h_del_mv]
            have h_wstk_len : vs_del.watch_stk.length = h0.wcap.toNat := by
              change (vs_del.get .watch_stk).length = _
              rw [hl_del .watch_stk (by decide)]; simp only [expectedArrLen]
              change (h_r.set_wusable wu').wcap.toNat = _
              rw [show (h_r.set_wusable wu').wcap = h_del.wcap from rfl, h_del_wc]
            have hcv_le_r : h_r.cur_vars.toNat ≤ h_r.max_vars.toNat :=
              hto_r.base.bounds.cur_vars_le
            have h_r_cv : h_r.cur_vars = h0.cur_vars := hto_r.base.cur_vars_eq
            have h_src_sh : (src >>> 1#32).toNat < vs_del.flags.length := by
              rw [h_flg_len]; rw [← h_r_cv] at hsrc_lt; grind (instances := 0)
            have h_dst_sh : (dst >>> 1#32).toNat < vs_del.flags.length := by
              rw [h_flg_len]; rw [← h_r_cv] at hdst_lt; grind (instances := 0)
            have h_s_idx : (BitVec.setWidth 64 (src >>> 1#32) * 4#64).toNat / 4 =
                (src >>> 1#32).toNat := by bv_omega
            have h_d_idx : (BitVec.setWidth 64 (dst >>> 1#32) * 4#64).toNat / 4 =
                (dst >>> 1#32).toNat := by bv_omega
            have hp_lt_wcap0 : p_v < h0.wcap.toNat := by
              have h1 := hto_r.base.end_le_wlen
              have h2 := hto_r.base.bounds.wlen_le
              rw [h_r_wc] at h2; omega
            have hp_idx_del : (p_bv * 4#64).toNat / 4 = p_v := by
              have : p_bv.toNat = p_v := hp_bv_eq; bv_omega
            have hp_wlen_del : p_v < vs_del.watch_stk.length := by
              rw [h_wstk_len]; exact hp_lt_wcap0
            rw [← litMem_eq_arrSet] at hm_del
            dsimp only [LitMem] at hm_del
            rw [h_del_flg] at hm_del
            dsimp only
            sym =>
              fsteps
              ftactic =>
                rename_i pk_f1 hpk_f1 _ _ _ pk_f2 hpk_f2 _ _ _ pk_ws hpk_ws _ _ m_fin hm_f
                let tc' := h_del.trans_cnt + 1#64
                let h_fin := (h_r.set_wusable wu').set_trans_cnt tc'
                have hred1_eq : BitVec.ofNat 64 red + 1 = BitVec.ofNat 64 (red + 1) := by
                  have := hto_r.red_le; have := hto_r.p_le_end
                  have := hto_r.base.end_le_wlen; have := hto_r.base.bounds.wlen_le
                  rw [h_r_wc] at hwc_r; apply BitVec.eq_of_toNat_eq; grind (instances := 0)
                have hpk_ws_eq : pk_ws = wstk'.set p_v 0xFFFFFFFF#32 := by
                  rw [hpk_ws, hp_idx_del]; rfl
                have hto_fin := tr_lit_del_side_and_tomb_eq (wu' := wu') (tc' := tc')
                  hp_lt (by rw [h_r_wc]; exact hp_lt_wcap0)
                  (by rw [hto_r.base.cur_vars_eq]; exact hsrc_lt)
                  (by rw [hto_r.base.cur_vars_eq]; exact hdst_lt)
                  (by omega) ⟨rfl, rfl⟩ hw0_get hw0_fl hto_r hl_del
                  (by change pk_f2.length = vs_r.flags.length
                      have hrf : vs_r.flags.length = h_r.max_vars.toNat := by
                        change (vs_r.get .flags).length = _
                        rw [hto_r.base.lens .flags (by decide)]; simp only [expectedArrLen]
                      rw [hpk_f2, List.length_set, hpk_f1, List.length_set]
                      exact h_flg_len.trans hrf.symm)
                  (hws (by rw [hto_r.base.cur_vars_eq]; exact hdst_lt))
                  hows (fun i hi h_out => hout i hi fun _ => h_out)
                  (hsl F_cur) (hsub_l F_cur)
                have hcx_f1 := hCtx.set_flags (fl' := pk_f2)
                  (by change pk_f2.length = vs_del.flags.length
                      rw [hpk_f2, List.length_set, hpk_f1, List.length_set])
                  hcx_del
                have hcx_f2 := hCtx.set_watch_stk
                  (ws' := wstk'.set p_v 0xFFFFFFFF#32) List.length_set hcx_f1
                have hcx_fin := hCtx.hdr_step (h' := h_fin)
                  (by rw [TransLitHdrStep]; cases h_r; cases h_del; rfl) hcx_f2
                rw [hred1_eq]
                refine hJfin (red + 1, h_fin,
                  (vs_del.set .flags pk_f2).set .watch_stk (wstk'.set p_v 0xFFFFFFFF#32),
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
                      ((((vs_r.set .watch_vec wvec').set .watch_stk wstk').set
                        .flags pk_f2).set .watch_stk (wstk'.set p_v 0xFFFFFFFF#32)) =
                    ArrSet (h_r.set_wusable wu') transLitRestArrs vs_r := by
                  rw [ArrSet.congr_hdr (h := h_fin) (h' := h_r.set_wusable wu')
                    (by cases h_r; rfl)]
                  erw [ArrSet.set_of_not_mem (h := h_r.set_wusable wu')
                    (as := transLitRestArrs)
                    (vs := ((vs_r.set .watch_vec wvec').set .watch_stk wstk').set .flags pk_f2)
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
                have h_flg_eq : h_fin.flags = h0.flags := h_r_flg
                dsimp only [vs_del, LitMem]
                rw [h_rest_tgt, h_fin_v, h_fin_t, h_fin_wv, h_fin_ws, h_flg_eq]
                rw [h_rest_del] at hm_f
                dsimp only [h_fin, tc', h_del, ArrVals.set] at hm_f ⊢
                simp only [sep_assoc] at hm_f ⊢
                exact hm_f
      · ftactic => exact hJfin (red, h_r, vs_r, R_ctx_l) mr ⟨hto_skip_r, hcx_r, hmr⟩

private theorem tr_lit_unroll_del_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_c : FullHdr} {ext_c : List (BitVec 64)} {vs0 vs_l vs_c : ArrVals}
    {src dst w0 : BitVec 32} {off p_v end_v red : Nat} {p_bv ticks_c qhead_c : BitVec 64}
    {fail_c hit_c : Bool} {L_brk L_lp : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mc : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (_hdm0 : h0.dense_mode = 0#64)
    (hm6_c : M6Geom hp ext_c)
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
    (hcx_l : Ctx hp h_l vs_l R_ctx_l)
    (hmc : LitMem hp h_c vs_c R_ctx_l (array64 (hp - 2304#64) ext_c ⋆ R) mc)
    (hBrk : ∀ red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_c ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_brk (fail_c, BitVec.ofNat 64 red', p_bv + 1#64, ()) m')
    (hLp : ∀ red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_c ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail_c = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_lp (fail_c, BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitUnrollDelExpr Val Cont L_brk L_lp hp h0.trail h0.values h0.watch_stk src dst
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
  dsimp only [trLitUnrollDelExpr]
  rw [litMem_eq_addTicks] at hmc
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      refine hTicks (hp, ticks_c, ()) mc _ _ ⟨h_c, ext_c, _, hm6_c, hmc, fun m_tk hm_tk => ?_⟩
      obtain ⟨h_tk, hh_tk⟩ : ∃ h', h' = Spec.Tiers.addTicksHdr h_c ticks_c := ⟨_, rfl⟩
      let ext_tk := Spec.Tiers.addTicksExt h_c.switched h_c.probing h_c.stable ext_c ticks_c
      have hm6_tk : M6Geom hp ext_tk := m6Geom_addTicksExt hm6_c
      have hrel_tk : M6ExtW2aRel ext_c ext_tk :=
        m6ExtW2aRel_addTicksExt h_c.switched h_c.probing h_c.stable ext_c ticks_c
      have h_tk_ant : h_tk.ant_sz = h_c.ant_sz := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_te : h_tk.trail_end = h_c.trail_end := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_val : h_tk.values = h_c.values := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_flg : h_tk.flags = h_c.flags := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_trl : h_tk.trail = h_c.trail := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_wv : h_tk.watch_vec = h_c.watch_vec := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_c_ws : h_tk.watch_stk = h_c.watch_stk := by
        rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> rfl
      have h_tk_rest : ArrSet h_tk transLitRestArrs vs_c = ArrSet h_c transLitRestArrs vs_c := by
        have hc_cfg : h_c.CfgEq h_tk := by
          rw [hh_tk, Spec.Tiers.addTicksHdr]; split <;> (cases h_c; rfl)
        exact ArrSet.congr_hdr hc_cfg.symm
      rw [← hh_tk] at hm_tk
      rw [← h_tk_c_val, ← h_tk_c_flg, ← h_tk_c_trl, ← h_tk_c_wv, ← h_tk_c_ws, ← h_tk_rest,
        ← litMem_eq_addTicks] at hm_tk
      let as_new := if h_c.ant_sz > ticks_c then h_c.ant_sz - ticks_c else 0#64
      refine wp_join_state1 (t := i64) (α := Unit) (fun _ => as_new)
        (fun _ m_as => m_as = m_tk) ?_ ?_
      · rintro _ ⟨⟩ m_as rfl
        rw [Blocks.get_here]
        let h_l' := (Spec.Tiers.addTicksHdr h_l ticks_c).set_ant_sz as_new
        let h_c' := h_tk.set_ant_sz as_new
        have h_l_tk_step : TransLitHdrStep h_l (Spec.Tiers.addTicksHdr h_l ticks_c) :=
          transLitHdrStep_addTicksHdr h_l ticks_c
        have h_l'_step : TransLitHdrStep h_l h_l' :=
          transLitHdrStep_trans h_l_tk_step (transLitHdrStep_ant_sz _ as_new)
        have h_l'_val : h_l'.values = h0.values := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact h_l_val
        have h_l'_trl : h_l'.trail = h0.trail := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact h_l_trl
        have h_l'_stk : h_l'.watch_stk = h0.watch_stk := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact h_l_stk
        have h_l'_flg : h_l'.flags = h0.flags := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact h_l_flg
        have h_l'_wcap : h_l'.wcap = h0.wcap := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact h_l_wcap
        have h_l'_cv : h_l'.cur_vars = h0.cur_vars := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact hcv_l
        have h_l'_mv : h_l'.max_vars = h0.max_vars := by
          rw [TransLitHdrStep] at h_l'_step; rw [h_l'_step]; exact hmv_l
        have hto_l' : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l' vs_l :=
          transOuterInv_hdrStep hst_l h_l'_step hto_l
        have hto_skip' :
            TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_l' vs_l :=
          transOuterInv_hdrStep hst_l h_l'_step hto_skip
        have hu_u :
            TransUnrollInv F0 F_cur h0 vs0 h_l' vs_l src.toNat h_l.trail_end.toNat h_c' vs_c := by
          have hu_t := transUnrollInv_addTicks_ant_sz ticks_c as_new hu_c
          have h_c_eq : h_c' = (Spec.Tiers.addTicksHdr h_c ticks_c).set_ant_sz as_new := by
            rw [← hh_tk]
          rw [h_c_eq]; exact hu_t
        have h_c'_te : h_c'.trail_end = h_c.trail_end := h_tk_c_te
        have hcx_l' : Ctx hp h_l' vs_l R_ctx_l := hCtx.hdr_step h_l'_step hcx_l
        have hte_l' : h_l'.trail_end = h_l.trail_end := by
          have : (Spec.Tiers.addTicksHdr h_l ticks_c).trail_end = h_l.trail_end := by
            unfold Spec.Tiers.addTicksHdr; split <;> rfl
          exact this
        sym =>
          fsteps
          ftactic =>
            rename_i m_u hm_u
            have hm_u' : LitMem hp h_c' vs_c R_ctx_l (array64 (hp - 2304#64) ext_tk ⋆ R) m_u := by
              rw [litMem_hdr_ant_sz]; framecalc
            refine wp_while_state0 (α := FullHdr × ArrVals)
              (fun (h_r, _) => h_r.trail_end.toNat - h_l.trail_end.toNat)
              (fun (h_r, vs_r) mr =>
                h_l.trail_end.toNat ≤ h_r.trail_end.toNat ∧
                TransUnrollInv F0 F_cur h0 vs0 h_l' vs_l src.toNat h_l.trail_end.toNat h_r vs_r ∧
                LitMem hp h_r vs_r R_ctx_l (array64 (hp - 2304#64) ext_tk ⋆ R) mr)
              ?_ ?_
            · intro Ju hJu
              sym =>
                fsteps
                ftactic => exact hJu (h_c', vs_c) m_u ⟨h_c'_te ▸ hsaved_le, hu_u, hm_u'⟩
            · rintro Ju ⟨h_r, vs_r⟩ mr ⟨hle, hu_r, hmr⟩ ihu
              rw [Blocks.get_here]
              have h_r_val : h_r.values = h0.values := by rw [hu_r.hdr_eq]; exact h_l'_val
              have h_r_trl : h_r.trail = h0.trail := by rw [hu_r.hdr_eq]; exact h_l'_trl
              rw [litMem_eq_unroll hp hu_r.hdr_eq, h_l'_val, h_l'_trl] at hmr
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← h_l'_val, ← h_l'_trl, ← litMem_eq_unroll hp hu_r.hdr_eq] at hmr
                    have hgt : h_l.trail_end.toNat < h_r.trail_end.toNat := by assumption
                    let hb_l' := hto_l'.base
                    obtain ⟨hidx, hul_lt, hnot_lt, hte1, hu_r'⟩ :=
                      tr_lit_unroll_step_eq (h_pre := h_l') hw0 hb_l'.values_eq h_l'_cv hb_l'.bounds
                        hu_r hgt
                    let ul := vs_r.trail[(h_r.trail_end - 1#64).toNat]'hidx
                    have hul_bv : (BitVec.setWidth 64 ul).toNat = ul.toNat := tr_bv32_setWidth64 ul
                    have hnot_bv : (BitVec.setWidth 64 (ul ^^^ 1#32)).toNat = (ul ^^^ 1#32).toNat :=
                      tr_bv32_setWidth64 _
                    have hte_mul : ((h_r.trail_end - 1#64) * 4#64).toNat / 4 =
                        (h_r.trail_end - 1#64).toNat := by
                      have := hu_r.bounds.trail_end_le; have := hu_r.bounds.cur_vars_le
                      have hmv_r : h_r.max_vars.toNat = h0.max_vars.toNat := by
                        rw [hu_r.hdr_eq]; exact congrArg BitVec.toNat h_l'_mv
                      bv_omega
                    rw [litMem_eq_unroll hp hu_r.hdr_eq, h_l'_val, h_l'_trl] at hmr
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ hm_cur
                        have hul_ld : ∀ pf,
                            vs_r.trail[((h_r.trail_end - 1#64) * 4#64).toNat / 4]'pf = ul :=
                          fun pf => Option.some.inj
                            ((List.getElem?_eq_getElem pf).symm.trans
                              (by rw [hte_mul]; exact List.getElem?_eq_getElem hidx))
                        have hpk2_eq : pk2 = (vs_r.values.set ul.toNat 0#8).set
                            (ul.toNat ^^^ 1) 0#8 := by
                          rw [hpk2, hpk1, hul_ld, tr_bv32_xor1]
                        have h_te_r' : (h_r.set_trail_end (h_r.trail_end - 1#64)).trail_end.toNat =
                            h_r.trail_end.toNat - 1 := hte1
                        refine ihu (h_r.set_trail_end (h_r.trail_end - 1#64),
                          vs_r.set .values
                            ((vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8))
                          _ (by dsimp only; rw [h_te_r']; omega)
                          ⟨by rw [h_te_r']; omega, hu_r', ?_⟩
                        have hlm := litMem_eq_unroll hp hu_r'.hdr_eq
                          (vs_r.set .values
                            ((vs_r.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8))
                          R_ctx_l (array64 (hp - 2304#64) ext_tk ⋆ R)
                        unfold LitMem at hlm
                        rw [hlm, h_l'_val, h_l'_trl]
                        erw [ArrSet.set_of_not_mem (h := h_l') (as := transLitRestArrs)
                          (vs := vs_r) (a := .values) (by decide)]
                        dsimp only [ArrVals.set]
                        rw [hpk2_eq] at hm_cur
                        framecalc
                · ftactic =>
                    rw [← h_l'_val, ← h_l'_trl, ← litMem_eq_unroll hp hu_r.hdr_eq] at hmr
                    have hte_eq : h_r.trail_end = h_l'.trail_end := by
                      have hnot : ¬ h_l.trail_end.toNat < h_r.trail_end.toNat := by assumption
                      rw [hte_l']; exact BitVec.eq_of_toNat_eq (by omega)
                    have hr_eq : h_r = h_l' := by
                      have heq := hu_r.hdr_eq
                      rw [heq, hte_eq]; cases h_l'; rfl
                    let hb_l' := hto_l'.base
                    have hvs_r_eq := tr_unroll_done_arrVals_eq hb_l'.lens hu_r hte_eq
                    have htrl_r_len : vs_r.trail.length = vs_l.trail.length := by
                      change (vs_r.get .trail).length = (vs_l.get .trail).length
                      rw [hu_r.lens .trail (by decide), hb_l.lens .trail (by decide)]
                      simp only [expectedArrLen]; rw [hu_r.hdr_eq]
                      have hmv_te : (h_l'.set_trail_end h_r.trail_end).max_vars = h0.max_vars := by
                        change h_l'.max_vars = h0.max_vars; exact h_l'_mv
                      have hmv_eq : h_l.max_vars.toNat = h0.max_vars.toNat :=
                        congrArg BitVec.toNat hmv_l
                      rw [hmv_te]; omega
                    have hto_r :
                        TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_r vs_r :=
                      hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_l' hte_eq
                    have hto_skip_r :
                        TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red h_r vs_r :=
                      hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_skip' hte_eq
                    have hcx_r : Ctx hp h_r vs_r R_ctx_l :=
                      hr_eq ▸ hvs_r_eq ▸ hCtx.set_trail htrl_r_len hcx_l'
                    have h_r_stk : h_r.watch_stk = h0.watch_stk := by
                      rw [hr_eq]; exact h_l'_stk
                    have h_r_flg : h_r.flags = h0.flags := by rw [hr_eq]; exact h_l'_flg
                    have h_r_wc : h_r.wcap = h0.wcap := by rw [hr_eq]; exact h_l'_wcap
                    have hw0_get_r : vs_r.watch_stk[p_v]? = some w0 := by
                      have : vs_r.watch_stk = vs_l.watch_stk := by rw [hvs_r_eq]; rfl
                      rw [this]; exact hw0_get
                    exact tr_lit_del_phase_wp hCtx hDel hsrc_lt hdst_lt hdst_gt hp_lt hp_bv_eq
                      hp1_bv hw0_get_r hw0_fl _hdst_eq hto_r hto_skip_r h_r_stk h_r_flg h_r_wc
                      hfail_c hcx_r hmr
                      (fun r' h' vs' R_ctx' m' hto' hf' hcx' hm' =>
                        hBrk r' h' ext_tk vs' R_ctx' m' hm6_tk hrel_tk hto' hf' hcx' hm')
                      (fun r' h' vs' R_ctx' m' hto' hf' hcx' hm' =>
                        hLp r' h' ext_tk vs' R_ctx' m' hm6_tk hrel_tk hto' hf' hcx' hm')
      · intro J_as hJ_as
        rw [litMem_eq_addTicks] at hm_tk
        simp only [FullHdr.At, sep_assoc] at hm_tk
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgt : h_c.ant_sz > ticks_c := by
                simpa only [h_tk_ant] using (by assumption : h_tk.ant_sz > ticks_c)
              have h_as_eq : as_new = h_tk.ant_sz - ticks_c := by
                dsimp only [as_new]; split
                · exact congrArg (· - ticks_c) h_tk_ant.symm
                · contradiction
              exact h_as_eq ▸ hJ_as () m_tk rfl
          · ftactic =>
              have hle : ¬ h_c.ant_sz > ticks_c := by
                simpa only [h_tk_ant] using (by assumption : ¬ h_tk.ant_sz > ticks_c)
              have h_as_eq : as_new = 0 := by
                dsimp only [as_new]; split
                · contradiction
                · rfl
              exact h_as_eq ▸ hJ_as () m_tk rfl

private abbrev trLitBfsLoopExpr (V : Ty → Type) (L : List Ty → Type)
    (L_brk L_lp : L [.bool, i64, i64])
    (hp h0_values h0_trail h0_watch_vec h0_watch_stk : V i64)
    (src : V i32) (stop_early : V .bool)
    (p_13 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_38 : Tup V [i32]) (ld : V i64) : Expr V L [.bool] :=
  Expr.group (fun (Js_lp : Tup L [[.bool, i64, i64, .bool]]) => Blocks.cons
    (fun (p_24 : Tup V [.bool, i64, i64, .bool]) =>
      Expr.group (fun (_Js_1 : Tup L [[]]) => Blocks.cons (fun (_p_25 : Tup V []) =>
        trLitUnrollDelExpr V L L_brk L_lp hp h0_trail h0_values h0_watch_stk src p_38.fst
          p_30.snd.snd.fst p_30.snd.fst ld p_24) Blocks.nil)
      fun Js_1 => trLitBfsExpr V L Js_lp Js_1 (hp, src, stop_early, ()) h0_values
        h0_watch_vec h0_watch_stk h0_trail p_13 p_30 p_38 p_24) Blocks.nil)
  fun Js_lp => Expr.jump Js_lp.fst
    (Arg.var p_30.fst, Arg.imm 0, Arg.var ld, Arg.imm false, ())

private abbrev trLitBinStepExpr (V : Ty → Type) (L : List Ty → Type)
    (L_brk L_lp : L [.bool, i64, i64])
    (hp h0_values h0_trail h0_watch_vec h0_watch_stk : V i64)
    (src : V i32) (stop_early : V .bool)
    (p_13 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_38 p_not_src : Tup V [i32]) : Expr V L [.bool] :=
  Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p_1 : Tup V []) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64
        args := (Arg.var p_30.snd.snd.fst, Arg.imm 1, ()) } fun p =>
    Expr.jump L_lp (Arg.var p_30.fst, Arg.var p_30.snd.fst, Arg.var p.fst, ())) Blocks.nil)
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
  trLitBfsLoopExpr V L L_brk L_lp hp h0_values h0_trail h0_watch_vec h0_watch_stk src stop_early
    p_13 p_30 p_38 ld)))))))

private theorem tr_lit_bfs_loop_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_b0 : FullHdr} {ext_b0 : List (BitVec 64)} {vs0 vs_l vs_b0 : ArrVals}
    {src dst w0 : BitVec 32} {stop_early failed : Bool}
    {off p_v end_v red : Nat} {p_bv : BitVec 64}
    {L_brk L_lp : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hdm0 : h0.dense_mode = 0#64) (hm6_b0 : M6Geom hp ext_b0)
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
    (hcx_l : Ctx hp h_l vs_l R_ctx_l)
    (hm0 : LitMem hp h_b0 vs_b0 R_ctx_l (array64 (hp - 2304#64) ext_b0 ⋆ R) m0)
    (hBrk : ∀ fail' red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_b0 ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_brk (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m')
    (hLp : ∀ fail' red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_b0 ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_lp (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitBfsLoopExpr Val Cont L_brk L_lp hp h0.values h0.trail h0.watch_vec h0.watch_stk
      src stop_early (h0.cur_vars <<< 1#64, ()) (failed, BitVec.ofNat 64 red, p_bv, ())
      (dst, ()) h_l.trail_end) m0 := by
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
      LitMem hp h_b vs_b R_ctx_l (array64 (hp - 2304#64) ext_b0 ⋆ R) mb)
    ?_ ?_
  · intro Jlp hJlp
    sym =>
      fsteps
      ftactic =>
        exact hJlp (failed, 0#64, h_l.trail_end, false, h_b0, vs_b0) m0
          ⟨hu_init, Nat.le_refl _, Nat.le_of_lt hte_gt_init, hte_gt_init, hfail_l, hm0⟩
  · rintro Jlp ⟨fb, tb, qhb, hb, h_b, vs_b⟩ mb
      ⟨hu_b, hqh_ge, hqh_le, hte_gt, hfail_b, hm_b⟩ ihbfs
    rw [Blocks.get_here]
    refine wp_join0 (fun mc =>
        LitMem hp h_b vs_b R_ctx_l (array64 (hp - 2304#64) ext_b0 ⋆ R) mc) ?_ ?_
    · intro _ mc hmc
      rw [Blocks.get_here]
      exact tr_lit_unroll_del_wp hCtx hTicks hDel hw0 hdm0 hm6_b0 hsrc_lt hdst_lt0 hdst_gt hp_lt
        hp_bv_eq hp1_bv hw0_get hw0_fl hdst_eq hto_l hto_skip hu_b
        (Nat.le_of_lt hte_gt) hfail_b hcx_l hmc (hBrk fb) (hLp fb)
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
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l : FullHdr} {ext_l : List (BitVec 64)} {vs0 vs_l : ArrVals}
    {src w0 : BitVec 32} {stop_early failed : Bool}
    {off p_v end_v red : Nat} {p_bv : BitVec 64}
    {L_brk L_lp : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hdm0 : h0.dense_mode = 0#64) (hm6_l : M6Geom hp ext_l)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8)
    (hp_lt : p_v < end_v) (hp_bv_eq : p_bv.toNat = p_v) (hp1_bv : (p_bv + 1#64).toNat = p_v + 1)
    (hw0_get : vs_l.watch_stk[p_v]? = some w0) (hw0_fl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hfail_l : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_l : Ctx hp h_l vs_l R_ctx_l)
    (hml : LitMem hp h_l vs_l R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) ml)
    (hBrk : ∀ fail' red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_l ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_brk (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m')
    (hLp : ∀ fail' red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_l ext' →
      TransOuterInv F0 F_cur h0 vs0 src.toNat off (p_v + 1) end_v red' h' vs' →
      (fail' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_lp (fail', BitVec.ofNat 64 red', p_bv + 1#64, ()) m') :
    wp Γ Q X (trLitBinStepExpr Val Cont L_brk L_lp hp h0.values h0.trail h0.watch_vec h0.watch_stk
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
      ftactic =>
        exact hLp failed red h_l ext_l vs_l R_ctx_l mj hm6_l (m6ExtW2aRel_refl ext_l)
          hto_skip hfail_l hcx_l hml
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
                have := litNeg_lt_two_mul hsrc_lt
                rw [tr_bv32_xor1]; grind (instances := 0)
              let h_b0 := h_l.set_trail_end (h_l.trail_end + 1#64)
              let vs_b0 := (vs_l.set .values ((vs_l.values.set (src.toNat ^^^ 1) 1#8).set
                src.toNat 0xFF#8)).set .trail (vs_l.trail.set h_l.trail_end.toNat
                  (BitVec.ofNat 32 (src.toNat ^^^ 1)))
              have hm_b0 : LitMem hp h_b0 vs_b0 R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) m' :=
                by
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
              exact tr_lit_bfs_loop_wp hCtx hTicks hDel hw0 hcl0 hdm0 hm6_l hsrc_lt hdst_lt0
                hdst_gt hp_lt hp_bv_eq hp1_bv hw0_get hw0_fl rfl h_nlits_u64 hto_l hto_skip
                hu_init hte_gt_init hfail_l hcx_l hm_b0 hBrk hLp

private abbrev trLitOuterStepExpr (V : Ty → Type) (L : List Ty → Type)
    (L_brk L_lp : L [.bool, i64, i64])
    (hp h0_values h0_trail h0_watch_vec h0_watch_stk : V i64)
    (src : V i32) (stop_early : V .bool)
    (p_13 p_35 : Tup V [i64]) (p_not_src : Tup V [i32])
    (p_36 : Tup V [.bool, i64, i64]) : Expr V L [.bool] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl
      args := (Arg.var p_36.snd.snd.fst, Arg.var p_35.fst, ()) } fun p_37 =>
  Expr.jnz (Arg.var p_37.fst) (
    Expr.jnz (Arg.var p_36.fst)
      (Expr.jump L_brk (Arg.var p_36.fst, Arg.var p_36.snd.fst, Arg.var p_36.snd.snd.fst, ())) (
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_36.snd.snd.fst, Arg.imm 4, ()) }
      fun p_38 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64
        args := (Arg.var h0_watch_stk, Arg.var p_38.fst, ()) } fun p_39 =>
    Expr.load i32 (Arg.var p_39.fst) fun ld_8 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
        args := (Arg.var ld_8, Arg.imm 4294967295, ()) } fun p_40 =>
    Expr.jnz (Arg.var p_40.fst) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var p_36.snd.snd.fst, Arg.imm 1, ()) } fun p =>
      Expr.jump L_lp (Arg.var p_36.fst, Arg.var p_36.snd.fst, Arg.var p.fst, ())) (
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_8, Arg.imm 2147483648, ()) }
      fun p_41 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool rfl
        args := (Arg.var p_41.fst, Arg.imm 0, ()) } fun p_42 =>
    Expr.jnz (Arg.var p_42.fst) (
      Expr.jnz (Arg.var stop_early)
        (Expr.jump L_brk (Arg.var p_36.fst, Arg.var p_36.snd.fst, Arg.var p_36.snd.snd.fst, ())) (
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var p_36.snd.snd.fst, Arg.imm 2, ()) } fun p =>
      Expr.jump L_lp (Arg.var p_36.fst, Arg.var p_36.snd.fst, Arg.var p.fst, ()))) (
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_8, Arg.imm 2147483647, ()) }
      fun p_43 =>
    trLitBinStepExpr V L L_brk L_lp hp h0_values h0_trail h0_watch_vec h0_watch_stk src
      stop_early p_13 p_36 p_43 p_not_src))))
    (Expr.jump L_brk (Arg.var p_36.fst, Arg.var p_36.snd.fst, Arg.var p_36.snd.snd.fst, ()))

private theorem tr_lit_outer_step_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_init h_l : FullHdr} {ext_l : List (BitVec 64)}
    {vs0 vs_l : ArrVals} {src : BitVec 32} {stop_early failed : Bool}
    {off end_v red : Nat} {p p_end nlits_v : BitVec 64}
    {L_brk L_lp : Cont [.bool, i64, i64]}
    {R_ctx_l R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    (h_nlits_eq : nlits_v = h0.cur_vars <<< 1#64)
    (hw_init : CoreWitnessInv F0 F_cur h_init vs0)
    (h_init_cl : h_init.cur_level = 0#64) (h_init_dm : h_init.dense_mode = 0#64)
    (h_init_cv : h_init.cur_vars = h0.cur_vars)
    (h_init_wc : h_init.wcap = h0.wcap)
    (h_init_val : h_init.values = h0.values) (h_init_flg : h_init.flags = h0.flags)
    (h_init_trl : h_init.trail = h0.trail) (h_init_wv : h_init.watch_vec = h0.watch_vec)
    (h_init_ws : h_init.watch_stk = h0.watch_stk)
    (hwc : h0.wcap.toNat < 2 * dimacsBound) (hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (hmv : h0.max_vars.toNat < 2 * dimacsBound)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat) (hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8)
    (hp_end_eq : p_end.toNat = end_v) (hm6_l : M6Geom hp ext_l)
    (hto_l : TransOuterInv F0 F_cur h_init vs0 src.toNat off p.toNat end_v red h_l vs_l)
    (hfail_l : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_l : Ctx hp h_l vs_l R_ctx_l)
    (hml : LitMem hp h_l vs_l R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) ml)
    (hB : ∀ failed' p' red' h' ext' vs' R_ctx' m',
      M6Geom hp ext' → M6ExtW2aRel ext_l ext' →
      red' ≤ end_v - off →
      TransOuterInv F0 F_cur h_init vs0 src.toNat off p'.toNat end_v red' h' vs' →
      (failed' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_brk (failed', BitVec.ofNat 64 red', p', ()) m')
    (hL : ∀ p' red' h' ext' vs' R_ctx' failed' m',
      end_v - p'.toNat < end_v - p.toNat →
      M6Geom hp ext' → M6ExtW2aRel ext_l ext' →
      TransOuterInv F0 F_cur h_init vs0 src.toNat off p'.toNat end_v red' h' vs' →
      (failed' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) →
      Ctx hp h' vs' R_ctx' →
      LitMem hp h' vs' R_ctx' (array64 (hp - 2304#64) ext' ⋆ R) m' →
      L_lp (failed', BitVec.ofNat 64 red', p', ()) m') :
    wp Γ Q X (trLitOuterStepExpr Val Cont L_brk L_lp hp h0.values h0.trail h0.watch_vec
      h0.watch_stk src stop_early (nlits_v, ()) (p_end, ()) (src ^^^ 1#32, ())
      (failed, BitVec.ofNat 64 red, p, ())) ml := by
  subst h_nlits_eq
  have hb_l := hto_l.base
  have hst_l := hb_l.hdr_step
  unfold dimacsBound at hmv hwc
  have h_nlits_u64 : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h_init.cur_vars.toNat := by
    rw [h_init_cv]; bv_omega
  have h_wcap_l : h_l.wcap.toNat = h_init.wcap.toNat := by
    rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
  have h_wstk_len_l : vs_l.watch_stk.length = h_init.wcap.toNat := by
    change (vs_l.get .watch_stk).length = _
    rw [hb_l.lens .watch_stk (by decide)]; simp [expectedArrLen, h_wcap_l]
  have h_red_end : red ≤ end_v - off :=
    Nat.le_trans hto_l.red_le (by have := hto_l.p_le_end; omega)
  have hwc_i : h_init.wcap.toNat < 2 * dimacsBound := by rw [h_init_wc]; exact hwc
  rw [litMem_eq_outer hp hst_l] at hml
  rw [h_init_val, h_init_flg, h_init_trl, h_init_wv, h_init_ws] at hml
  dsimp only [trLitOuterStepExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← h_init_val, ← h_init_flg, ← h_init_trl, ← h_init_wv, ← h_init_ws,
          ← litMem_eq_outer hp hst_l] at hml
        exact hB failed p red h_l ext_l vs_l R_ctx_l ml hm6_l (m6ExtW2aRel_refl ext_l)
          h_red_end hto_l hfail_l hcx_l hml
    · ftactic =>
        have hp_lt : p.toNat < end_v := by
          have h1 : p.toNat < p_end.toNat := by assumption
          rw [hp_end_eq] at h1; exact h1
        have hp_wc : p.toNat < vs_l.watch_stk.length := by
          have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
          rw [h_wstk_len_l, ← h_wcap_l]; omega
        have hp_idx : (p * 4#64).toNat / 4 = p.toNat := by
          have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
          rw [← h_wcap_l] at hwc_i; bv_omega
        have hp_idx' : p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p.toNat := by
          have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
          rw [← h_wcap_l] at hwc_i; bv_omega
        have hp_idx_wc : p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs_l.watch_stk.length := by
          rw [hp_idx']; exact hp_wc
        let w0 := vs_l.watch_stk[p.toNat]'hp_wc
        have hw0_get : vs_l.watch_stk[p.toNat]? = some w0 := List.getElem?_eq_getElem hp_wc
        have hw0_ld : ∀ pf, vs_l.watch_stk[(p * 4#64).toNat / 4]'pf = w0 := fun pf =>
          Option.some.inj ((List.getElem?_eq_getElem pf).symm.trans (by rw [hp_idx]; exact hw0_get))
        have hw0_ld' : ∀ pf, vs_l.watch_stk[p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'pf = w0 :=
          fun pf => Option.some.inj
            ((List.getElem?_eq_getElem pf).symm.trans (by rw [hp_idx']; exact hw0_get))
        sym =>
          fsteps_nogrp
          · ftactic =>
              exfalso
              have h_sent : w0 = 0xFFFFFFFF#32 := by rw [← hw0_ld' hp_idx_wc]; assumption
              have hlen_pos : 0 < end_v - p.toNat := by omega
              exact watchSliceOk_ne_sentinel hto_l.src_rem hlen_pos hw0_get h_sent
          · ftactic =>
              rw [← h_init_val, ← h_init_flg, ← h_init_trl, ← h_init_wv, ← h_init_ws,
                ← litMem_eq_outer hp hst_l] at hml
              exact hB failed p red h_l ext_l vs_l R_ctx_l ml hm6_l (m6ExtW2aRel_refl ext_l)
                h_red_end hto_l hfail_l hcx_l hml
          · ftactic =>
              rw [← h_init_val, ← h_init_flg, ← h_init_trl, ← h_init_wv, ← h_init_ws,
                ← litMem_eq_outer hp hst_l] at hml
              have hfl_0 : (w0 &&& 0x80000000#32) = 0#32 := by
                rw [← hw0_ld' hp_idx_wc]; assumption
              obtain ⟨hp2_le, hto_lg⟩ := hto_l.skip_large hp_lt hw0_get hfl_0
              have hp2_bv : (p + 2#64).toNat = p.toNat + 2 := by
                have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                rw [← h_wcap_l] at hwc_i; bv_omega
              exact hL (p + 2#64) red h_l ext_l vs_l R_ctx_l failed ml (by rw [hp2_bv]; omega)
                hm6_l (m6ExtW2aRel_refl ext_l) (by rw [hp2_bv]; exact hto_lg) hfail_l hcx_l hml
          · ftactic =>
              rw [← h_init_val, ← h_init_flg, ← h_init_trl, ← h_init_wv, ← h_init_ws,
                ← litMem_eq_outer hp hst_l] at hml
              have hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                intro h
                apply (by assumption :
                  ¬ (vs_l.watch_stk[p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hp_idx_wc &&&
                    0x80000000#32) = 0#32)
                rw [hw0_ld']; exact h
              have hp1_bv : (p + 1#64).toNat = p.toNat + 1 := by
                have := hb_l.end_le_wlen; have := hb_l.bounds.wlen_le
                rw [← h_wcap_l] at hwc_i; bv_omega
              rw [hw0_ld]
              have hw_idx_c : (h0.cur_vars <<< 1#64) = (h_init.cur_vars <<< 1#64) := by
                rw [h_init_cv]
              rw [hw_idx_c]
              rw [← h_init_val, ← h_init_trl, ← h_init_wv, ← h_init_ws]
              exact tr_lit_bin_step_wp hCtx hTicks hDel hw_init h_init_cl h_init_dm hm6_l
                (h_init_cv ▸ hsrc_lt) hsrc0 hp_lt rfl hp1_bv hw0_get hfl_ne hto_l
                hfail_l hcx_l hml
                (fun fail' red' h' ext' vs' R_ctx' m' hm6' hrel' hto' hfail' hcx' hm' =>
                  hB fail' (p + 1#64) red' h' ext' vs' R_ctx' m' hm6' hrel'
                    (Nat.le_trans hto'.red_le (by have := hto'.p_le_end; omega))
                    (by rw [hp1_bv]; exact hto') hfail' hcx' hm')
                (fun fail' red' h' ext' vs' R_ctx' m' hm6' hrel' hto' hfail' hcx' hm' =>
                  hL (p + 1#64) red' h' ext' vs' R_ctx' fail' m' (by rw [hp1_bv]; omega)
                    hm6' hrel' (by rw [hp1_bv]; exact hto') hfail' hcx' hm')
    · ftactic =>
        rw [← h_init_val, ← h_init_flg, ← h_init_trl, ← h_init_wv, ← h_init_ws,
          ← litMem_eq_outer hp hst_l] at hml
        exact hB failed p red h_l ext_l vs_l R_ctx_l ml hm6_l (m6ExtW2aRel_refl ext_l)
          h_red_end hto_l hfail_l hcx_l hml

private theorem tr_lit_post_wrap_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_init h_c : FullHdr} {ext0 ext_t ext_c : List (BitVec 64)}
    {vs0 vs_c : ArrVals} {src : BitVec 32} {stop_early failed : Bool}
    {off sz end_v red : Nat} {w0_64 wend_64 p_fin : Val i64}
    {R_ctx_c R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mb : Mem 64}
    (hst_init : TransLitHdrStep h0 h_init)
    (h_init_wv : h_init.watch_vec = h0.watch_vec) (h_init_ws : h_init.watch_stk = h0.watch_stk)
    (hw_init : CoreWitnessInv F0 F_cur h_init vs0)
    (hwat_init : DenseWatchLargeOk h_init vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (h_init_dm : h_init.dense_mode = 0#64) (h_init_cl : h_init.cur_level = 0#64)
    (h_init_cv : h_init.cur_vars = h0.cur_vars) (h_init_wl : h_init.wlen = h0.wlen)
    (hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hoff_def : off = watchOff vs0.watch_vec src.toNat)
    (hsz_def : sz = watchSize vs0.watch_vec src.toNat) (hend_def : end_v = off + sz)
    (hend_le_wlen : off + sz ≤ h0.wlen.toNat)
    (hoff_nat : w0_64.toNat = off) (hend_nat : wend_64.toNat = end_v)
    (hred_le : red ≤ end_v - off)
    (hm6_c : M6Geom hp ext_c) (hrel_t : M6ExtW2aRel ext0 ext_t) (hrel_c : M6ExtW2aRel ext_t ext_c)
    (hto_c : TransOuterInv F0 F_cur h_init vs0 src.toNat off p_fin.toNat end_v red h_c vs_c)
    (hfail_c : failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hcx_c : Ctx hp h_c vs_c R_ctx_c)
    (hmb : LitMem hp h_c vs_c R_ctx_c (array64 (hp - 2304#64) ext_c ⋆ R) mb)
    (hQ : ∀ ok h' ext' vs' R' m', M6Geom hp ext' → M6ExtW2aRel ext0 ext' →
      TransLitFrame h0 h' → vs'.arena = vs0.arena → DenseHdrBounds h' →
      ArrLensOk h' transLitArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' → (ok = false → F0.Unsat) → Ctx hp h' vs' R' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' transLitArrs vs' ⋆ R' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (trLitPostExpr Val Cont (hp, src, stop_early, ())
      h0.watch_vec h0.watch_stk (w0_64, ()) (wend_64, ())
      (failed, BitVec.ofNat 64 red, p_fin, ())) mb := by
  have h_wv_c : h_init.watch_vec = h_c.watch_vec := by
    have hst := hto_c.base.hdr_step; rw [TransLitHdrStep] at hst; rw [hst]; rfl
  have h_ws_c : h_init.watch_stk = h_c.watch_stk := by
    have hst := hto_c.base.hdr_step; rw [TransLitHdrStep] at hst; rw [hst]; rfl
  rw [← h_init_wv, h_wv_c, ← h_init_ws, h_ws_c]
  exact tr_lit_post_wp hCtx hAu hw_init hwat_init h_init_dm h_init_cl (h_init_cv ▸ hsrc_lt)
    hoff_def hsz_def hend_def (h_init_wl ▸ hend_le_wlen) hoff_nat hend_nat hred_le hto_c hfail_c
    hcx_c hmb
    (fun ok h' vs' R' m' hf' ha' hb' hl' hw' hwat' hu' hcx' hm' =>
      hQ ok h' ext_c vs' R' m' hm6_c (m6ExtW2aRel_trans hrel_t hrel_c)
        (transLitFrame_of_hdrStep hst_init hdm0 hcl0 |>.trans hf')
        ha' hb' hl' hw' hwat' hu' hcx' (by
          rwa [show (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext_c ⋆
              ArrSet h' transLitArrs vs' ⋆ R' ⋆ R) =
            (Eq (h'.At hp) ⋆ ArrSet h' transLitArrs vs' ⋆ R' ⋆
              (array64 (hp - 2304#64) ext_c ⋆ R)) from by ac_rfl]))

private theorem tr_lit_post_zero_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_init : FullHdr} {ext0 ext_t : List (BitVec 64)}
    {vs0 : ArrVals} {src : BitVec 32} {stop_early : Bool}
    {w0_64 wend_64 p_fin : Val i64}
    {R_ctx0 R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m_in : Mem 64}
    (hst_init : TransLitHdrStep h0 h_init)
    (hm6_t : M6Geom hp ext_t) (hrel_t : M6ExtW2aRel ext0 ext_t)
    (hb_init : DenseHdrBounds h_init) (hl_init : ArrLensOk h_init transLitArrs vs0)
    (hw_init : CoreWitnessInv F0 F_cur h_init vs0)
    (hwat_init : DenseWatchLargeOk h_init vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hcx_init : Ctx hp h_init vs0 R_ctx0)
    (hm_in' : LitMem hp h_init vs0 R_ctx0 (array64 (hp - 2304#64) ext_t ⋆ R) m_in)
    (hQ : ∀ ok h' ext' vs' R' m', M6Geom hp ext' → M6ExtW2aRel ext0 ext' →
      TransLitFrame h0 h' → vs'.arena = vs0.arena → DenseHdrBounds h' →
      ArrLensOk h' transLitArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' → (ok = false → F0.Unsat) → Ctx hp h' vs' R' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' transLitArrs vs' ⋆ R' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (trLitPostExpr Val Cont (hp, src, stop_early, ())
      h0.watch_vec h0.watch_stk (w0_64, ()) (wend_64, ())
      (false, 0#64, p_fin, ())) m_in := by
  dsimp only [LitMem] at hm_in'
  sym =>
    fsteps
    ftactic =>
      exact hQ true h_init ext_t vs0 R_ctx0 m_in hm6_t hrel_t
        (transLitFrame_of_hdrStep hst_init hdm0 hcl0) rfl hb_init
        hl_init hw_init hwat_init (fun h => by cases h) hcx_init
        (litMem_folded_to_arrSet hm_in')

private theorem tr_lit_uncarve_m0 {hp : BitVec 64} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {vs0 : ArrVals} {R_ctx0 R : Mem 64 → Prop} {m0 : Mem 64}
    (hm : (Eq (h0.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
      ArrSet h0 (transLitArrs.filter (· ∉ [.values, .watch_vec])) vs0 ⋆ R_ctx0 ⋆ R) m0) :
    (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h0 transLitArrs vs0 ⋆ R_ctx0 ⋆ R) m0 := by
  rw [ArrSet.carve [.values, .watch_vec] (by decide) (by decide) (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, FullHdr.At, sep_assoc]
  framecalc

private theorem tr_lit_carved_to_tk_in {hp : BitVec 64} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {vs0 : ArrVals} {R_ctx0 R : Mem 64 → Prop} {m0 : Mem 64}
    (hm : (Eq (h0.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
      ArrSet h0 (transLitArrs.filter (· ∉ [.values, .watch_vec])) vs0 ⋆ R_ctx0 ⋆ R) m0) :
    (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      (ArrSet h0 transLitArrs vs0 ⋆ R_ctx0 ⋆ R)) m0 := by
  rw [ArrSet.carve [.values, .watch_vec] (by decide) (by decide) (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, FullHdr.At, sep_assoc]
  framecalc

private theorem tr_lit_ant_to_litMem {hp : BitVec 64} {h0 h_init : FullHdr}
    {ext_t : List (BitVec 64)} {vs0 : ArrVals} {R_ctx0 R : Mem 64 → Prop} {m_in : Mem 64}
    (hc : ArrSet h_init transLitArrs vs0 = ArrSet h0 transLitArrs vs0)
    (hm : (Eq (h_init.toBytes.At hp) ⋆
      (array64 (hp - 2304#64) ext_t ⋆ (ArrSet h0 transLitArrs vs0 ⋆ (R_ctx0 ⋆ R)))) m_in) :
    LitMem hp h_init vs0 R_ctx0 (array64 (hp - 2304#64) ext_t ⋆ R) m_in := by
  rw [litMem_eq_arrSet, hc]
  simp only [FullHdr.At, sep_assoc]
  framecalc

/-- Context-parameterized soundness proof for `kissat_transitive_reduce_literal`. -/
public theorem kissat_transitive_reduce_literal_wp_ctx {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransLitCtxOk Ctx)
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec Ctx)) :
    ∀ a m Q X, transitiveReduceLiteralCtxSpec Ctx a m Q X →
      Func.wp Γ kissat_transitive_reduce_literal_body a m Q X := by
  rintro ⟨hp, src, stop_early, ⟨⟩⟩ m0 Q X
    ⟨h0, F0, F_cur, ext0, vs0, R_ctx0, R, hm6_0, hb0, hl0, hw0, hwat0, hcl0, hdm0, hsrc_lt,
      hcx0, hm0, hQ⟩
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
  have hm0_carve : (Eq (h0.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
      ArrSet h0 (transLitArrs.filter (· ∉ [.values, .watch_vec])) vs0 ⋆ R_ctx0 ⋆ R) m0 := by
    rw [ArrSet.carve [.values, .watch_vec] (by decide) (by decide) (by decide)] at hm0
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, FullHdr.At, sep_assoc] at hm0 ⊢
    exact hm0
  clear hm0
  unfold Func.wp kissat_transitive_reduce_literal_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 ext0 vs0 R_ctx0 m0 hm6_0 (m6ExtW2aRel_refl ext0)
          (transLitFrame_of_hdrStep (by rw [TransLitHdrStep]; cases h0; rfl) hdm0 hcl0)
          rfl hb0 hl0 hw0 hwat0 (fun h => by cases h) hcx0 (tr_lit_uncarve_m0 hm0_carve)
    · ftactic =>
        have hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8 := by
          have hg : vs0.values[src.toNat]?.getD 0#8 = vs0.values[src.toNat]'hsrc_vlen := by
            simp [List.getElem?_eq_getElem hsrc_vlen]
          have hdom := hw0.vals_domain src.toNat hsrc_lt
          exact hg ▸ tr_vals_zero_of_domain (hg ▸ hdom) rfl (by assumption)
        have hidx0 : (BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat / 4 =
            (BitVec.setWidth 64 src <<< (1 : Nat)).toNat := by bv_omega
        have hidx1_mul :
            ((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
              2 * src.toNat + 1 := by bv_omega
        have hw0_b' : (BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat / 4 <
            vs0.watch_vec.length := by rw [hidx0]; exact hw0_b
        have hw1_b' : ((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 <
            vs0.watch_vec.length := by rw [hidx1_mul]; exact hwv_b
        let off := watchOff vs0.watch_vec src.toNat
        let sz := watchSize vs0.watch_vec src.toNat
        let end_v := off + sz
        let off64 := BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) *
          4#64).toNat / 4]'hw0_b')
        let sz64 := BitVec.setWidth 64 (vs0.watch_vec[((BitVec.setWidth 64 src <<< (1 : Nat) +
          1#64) * 4#64).toNat / 4]'hw1_b')
        let src_ticks := 1#64 + ((sz64 + 31#64) >>> 5#64)
        have hwm0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
            vs0.arena vs0.watch_vec vs0.watch_stk := by
          have hm := hw0.watches; unfold ModeWatchesInv at hm
          simp only [hdm0, ↓reduceIte] at hm; exact hm
        have hend_le_wlen : off + sz ≤ h0.wlen.toNat := hwm0.layout.bounds src.toNat hsrc_lt
        have hoff_nat' : off64.toNat = off := by
          have h1 : vs0.watch_vec[2 * src.toNat]? =
              some (vs0.watch_vec[(BitVec.setWidth 64 src <<< (1 : Nat) * 4#64).toNat / 4]'
                hw0_b') := by
            rw [← hshl_eq, ← hidx0]; exact List.getElem?_eq_getElem hw0_b'
          dsimp only [off64, off, watchOff]
          rw [tr_bv32_setWidth64, h1, Option.getD_some]
        have hsz_nat' : sz64.toNat = sz := by
          have h1 : vs0.watch_vec[2 * src.toNat + 1]? =
              some (vs0.watch_vec[((BitVec.setWidth 64 src <<< (1 : Nat) + 1#64) *
                4#64).toNat / 4]'hw1_b') := by
            rw [← hidx1_mul]; exact List.getElem?_eq_getElem hw1_b'
          dsimp only [sz64, sz, watchSize]
          rw [tr_bv32_setWidth64, h1, Option.getD_some]
        have hend_nat' : (off64 + sz64).toNat = end_v := by
          dsimp only [end_v]
          rw [BitVec.toNat_add, hoff_nat', hsz_nat', Nat.mod_eq_of_lt (by omega)]
        have hm_tk_in := tr_lit_carved_to_tk_in hm0_carve
        clear hm0_carve
        apply wp_call_of_spec
        refine hTicks (hp, src_ticks, ()) m0 _ _
          ⟨h0, ext0, _, hm6_0, hm_tk_in, fun m_tk hm_tk => ?_⟩
        obtain ⟨h_t, hh_t⟩ : ∃ h', h' = Spec.Tiers.addTicksHdr h0 src_ticks := ⟨_, rfl⟩
        let ext_t := Spec.Tiers.addTicksExt h0.switched h0.probing h0.stable ext0 src_ticks
        have hm6_t : M6Geom hp ext_t := m6Geom_addTicksExt hm6_0
        have hrel_t : M6ExtW2aRel ext0 ext_t :=
          m6ExtW2aRel_addTicksExt h0.switched h0.probing h0.stable ext0 src_ticks
        have hst_t : TransLitHdrStep h0 h_t := hh_t ▸ transLitHdrStep_addTicksHdr h0 src_ticks
        have h_t_ant : h_t.ant_sz = h0.ant_sz := by
          rw [hh_t, Spec.Tiers.addTicksHdr]; split <;> rfl
        let as_init := if h0.ant_sz > src_ticks then h0.ant_sz - src_ticks else 0#64
        let h_init := h_t.set_ant_sz as_init
        have hst_init : TransLitHdrStep h0 h_init :=
          transLitHdrStep_trans hst_t (transLitHdrStep_ant_sz h_t as_init)
        rw [← hh_t] at hm_tk
        refine wp_join_state1 (t := i64) (α := Unit) (fun _ => as_init)
          (fun _ m_a => m_a = m_tk) ?_ ?_
        · rintro _ ⟨⟩ m_a rfl
          rw [Blocks.get_here]
          have hm_t_hdr : (Eq (h_t.toBytes.At hp) ⋆
              (array64 (hp - 2304#64) ext_t ⋆ ArrSet h0 transLitArrs vs0 ⋆ R_ctx0 ⋆ R)) m_a := by
            simpa only [FullHdr.At, sep_assoc] using hm_tk
          clear hm_tk
          have hb_init : DenseHdrBounds h_init := denseHdrBounds_of_transLitHdrStep hst_init hb0
          have hl_init : ArrLensOk h_init transLitArrs vs0 :=
            arrLensOk_congr_hdr (transLitHdrStep_cfgEq hst_init) hl0
          have h_init_cv : h_init.cur_vars = h0.cur_vars := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_al : h_init.arena_len = h0.arena_len := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_wl : h_init.wlen = h0.wlen := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_te : h_init.trail_end = h0.trail_end := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_oom : h_init.oom = h0.oom := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_cl_eq : h_init.cur_level = h0.cur_level := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_dm_eq : h_init.dense_mode = h0.dense_mode := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_inc : h_init.inconsistent = h0.inconsistent := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have hw_init : CoreWitnessInv F0 F_cur h_init vs0 :=
            coreWitnessInv_congr_hdr hw0 h_init_cv h_init_al h_init_wl h_init_te
              h_init_cl_eq h_init_dm_eq (by rw [h_init_inc]; exact fun h => h)
          have hwat_init : DenseWatchLargeOk h_init vs0 :=
            Proofs.Dense.denseWatchLargeOk_congr hwat0 h_init_dm_eq h_init_cv h_init_al
              h_init_oom rfl rfl rfl
          have hcx_init : Ctx hp h_init vs0 R_ctx0 := hCtx.hdr_step hst_init hcx0
          have h_init_dm : h_init.dense_mode = 0#64 := by rw [h_init_dm_eq]; exact hdm0
          have h_init_cl : h_init.cur_level = 0#64 := by rw [h_init_cl_eq]; exact hcl0
          have h_init_wc : h_init.wcap = h0.wcap := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_val : h_init.values = h0.values := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_flg : h_init.flags = h0.flags := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_trl : h_init.trail = h0.trail := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_wv : h_init.watch_vec = h0.watch_vec := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_ws : h_init.watch_stk = h0.watch_stk := by
            rw [TransLitHdrStep] at hst_init; rw [hst_init]; rfl
          have h_init_arrs : ArrSet h_init transLitArrs vs0 = ArrSet h0 transLitArrs vs0 :=
            ArrSet.congr_hdr (transLitHdrStep_cfgEq hst_init).symm
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_in hm_in
              have hm_in' := tr_lit_ant_to_litMem h_init_arrs hm_in
              generalize hnl : (h0.cur_vars <<< (1 : Nat)) = nl64
              generalize ho64 : BitVec.setWidth 64 (vs0.watch_vec[(BitVec.setWidth 64 src <<<
                (1 : Nat) * 4#64).toNat / 4]'hw0_b') = o64
              generalize he64 : o64 + BitVec.setWidth 64 (vs0.watch_vec[((BitVec.setWidth 64 src <<<
                (1 : Nat) + 1#64) * 4#64).toNat / 4]'hw1_b') = e64
              have hoff_o : o64.toNat = off := by rw [← ho64]; exact hoff_nat'
              have hend_e : e64.toNat = end_v := by rw [← he64, ← ho64]; exact hend_nat'
              by_cases hsz0 : sz = 0
              · have hend0 : e64 = o64 := by
                  apply BitVec.eq_of_toNat_eq; rw [hend_e, hoff_o]; dsimp only [end_v]; omega
                refine wp_join_state (ts := [.bool, i64, i64]) (α := Unit)
                  (fun _ => (false, 0#64, o64, ())) (fun _ m_ex => m_in = m_ex) ?_ ?_
                · rintro _ ⟨⟩ m_ex hm_ex
                  rw [← hm_ex, Blocks.get_here]
                  exact tr_lit_post_zero_wp (src := src) (stop_early := stop_early)
                    (w0_64 := o64) (wend_64 := e64) (p_fin := o64)
                    hst_init hm6_t hrel_t hb_init hl_init hw_init hwat_init
                    hdm0 hcl0 hcx_init hm_in' hQ
                · intro J_ex hJ_ex
                  refine wp_while_state (ts := [.bool, i64, i64]) (α := Unit)
                    (fun _ => (false, 0#64, o64, ())) (fun _ => 0)
                    (fun _ m_w => m_in = m_w) ?_ ?_
                  · intro Jlp hJlp
                    sym => fsteps; ftactic => exact hJlp () m_in rfl
                  · rintro Jlp ⟨⟩ m_w hm_w _
                    rw [← hm_w, Blocks.get_here, hend0]
                    sym => fsteps; ftactic => exact hJ_ex () m_in rfl
              · have hsz_pos : 0 < sz := Nat.pos_of_ne_zero hsz0
                refine wp_while_break_state
                  (brkTs := [.bool, i64, i64]) (lpTs := [.bool, i64, i64])
                  (α := Val i64 × Nat × FullHdr × List (BitVec 64) × ArrVals ×
                    (Mem 64 → Prop) × Bool)
                  (β := Bool × BitVec 64 × Nat × FullHdr × List (BitVec 64) × ArrVals ×
                    (Mem 64 → Prop))
                  (fun (failed, p_fin, red, _, _, _, _) =>
                    (failed, BitVec.ofNat 64 red, p_fin, ()))
                  (fun (failed, p_fin, red, h_c, ext_c, vs_c, R_ctx_c) mb =>
                    M6Geom hp ext_c ∧ M6ExtW2aRel ext_t ext_c ∧
                    red ≤ end_v - off ∧
                    TransOuterInv F0 F_cur h_init vs0 src.toNat off p_fin.toNat end_v red h_c
                      vs_c ∧
                    (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
                    Ctx hp h_c vs_c R_ctx_c ∧
                    LitMem hp h_c vs_c R_ctx_c (array64 (hp - 2304#64) ext_c ⋆ R) mb)
                  (fun (p, red, _, _, _, _, failed) => (failed, BitVec.ofNat 64 red, p, ()))
                  (fun (p, _, _, _, _, _, _) => end_v - p.toNat)
                  (fun (p, red, h_l, ext_l, vs_l, R_ctx_l, failed) ml =>
                    M6Geom hp ext_l ∧ M6ExtW2aRel ext_t ext_l ∧
                    TransOuterInv F0 F_cur h_init vs0 src.toNat off p.toNat end_v red h_l vs_l ∧
                    (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
                    Ctx hp h_l vs_l R_ctx_l ∧
                    LitMem hp h_l vs_l R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) ml)
                  ?_ ?_ ?_
                · rintro B ⟨failed, p_fin, red, h_c, ext_c, vs_c, R_ctx_c⟩ mb
                    ⟨hm6_c, hrel_c, hred_le, hto_c, hfail_c, hcx_c, hmb⟩
                  rw [Blocks.get_here]
                  dsimp only
                  exact tr_lit_post_wrap_wp (stop_early := stop_early) hCtx hAu hst_init
                    h_init_wv h_init_ws hw_init hwat_init hdm0 hcl0 h_init_dm h_init_cl h_init_cv
                    h_init_wl hsrc_lt rfl rfl rfl hend_le_wlen hoff_o hend_e hred_le hm6_c
                    hrel_t hrel_c hto_c hfail_c hcx_c hmb hQ
                · rintro B L ⟨p, red, h_l, ext_l, vs_l, R_ctx_l, failed⟩ ml hB hL
                    ⟨hm6_l, hrel_l, hto_l, hfail_l, hcx_l, hml⟩
                  rw [Blocks.get_here]
                  dsimp only
                  exact tr_lit_outer_step_wp hCtx hTicks hDel (by rw [← hnl]; rfl) hw_init h_init_cl
                    h_init_dm
                    h_init_cv h_init_wc h_init_val h_init_flg h_init_trl h_init_wv h_init_ws
                    hwc hcv0 hmv hsrc_lt hsrc0 hend_e hm6_l hto_l hfail_l hcx_l hml
                    (fun failed' p' red' h' ext' vs' R_ctx' m' hm6' hrel' hred' hto' hfail' hcx'
                      hm' =>
                      hB (failed', p', red', h', ext', vs', R_ctx') m'
                        ⟨hm6', m6ExtW2aRel_trans hrel_l hrel', hred', hto', hfail', hcx', hm'⟩)
                    (fun p' red' h' ext' vs' R_ctx' failed' m' hlt' hm6' hrel' hto' hfail' hcx'
                      hm' =>
                      hL (p', red', h', ext', vs', R_ctx', failed') m' hlt'
                        ⟨hm6', m6ExtW2aRel_trans hrel_l hrel', hto', hfail', hcx', hm'⟩)
                · intro B L hB hL
                  sym =>
                    fsteps
                    ftactic =>
                      refine hL (_, 0, h_init, ext_t, vs0, R_ctx0, false) m_in ?_
                      refine ⟨hm6_t, m6ExtW2aRel_refl ext_t, ?_, (fun h => by cases h),
                        hcx_init, hm_in'⟩
                      rw [hoff_o]
                      exact TransOuterInv.init hb_init hl_init hw_init hwat_init h_init_dm
                        (h_init_cv ▸ hsrc_lt) (by simpa only [sz] using hsz_pos)
        · intro J_as hJ_as
          simp only [FullHdr.At, sep_assoc] at hm_tk
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hgt : h0.ant_sz > src_ticks := by
                  simpa only [h_t_ant] using (by assumption : h_t.ant_sz > src_ticks)
                have h_as_eq : as_init = h_t.ant_sz - src_ticks := by
                  dsimp only [as_init]; split
                  · exact congrArg (· - src_ticks) h_t_ant.symm
                  · contradiction
                exact h_as_eq ▸ hJ_as () m_tk rfl
            · ftactic =>
                have hle : ¬ h0.ant_sz > src_ticks := by
                  simpa only [h_t_ant] using (by assumption : ¬ h_t.ant_sz > src_ticks)
                have h_as_eq : as_init = 0 := by
                  dsimp only [as_init]; split
                  · contradiction
                  · rfl
                exact h_as_eq ▸ hJ_as () m_tk rfl

/-- Standalone soundness proof for `kissat_transitive_reduce_literal` against
`Spec.Transitive.transitiveReduceLiteralSpec`. -/
public theorem kissat_transitive_reduce_literal_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec EmpCtx))
    (hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec EmpCtx)) :
    ∀ a m Q X, transitiveReduceLiteralSpec a m Q X →
      Func.wp Γ kissat_transitive_reduce_literal_body a m Q X := by
  rintro a m Q X ⟨h, F0, F_cur, ext, vs, R, hm6, hb, hl, hw, hwat, hcl0, hdm0, hsrc_lt, hm, hQ⟩
  refine kissat_transitive_reduce_literal_wp_ctx transLitCtxOk_emp hTicks hDel hAu a m Q X
    ⟨h, F0, F_cur, ext, vs, emp, R, hm6, hb, hl, hw, hwat, hcl0, hdm0, hsrc_lt, rfl,
      by framecalc, fun ok h' ext' vs' R' m' hf hm6' hrel ha hb' hl' hw' hwat' hu hc' hm' => ?_⟩
  rw [hc'] at hm'
  exact hQ ok h' ext' vs' m' hf hm6' hrel ha hb' hl' hw' hwat' hu (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
