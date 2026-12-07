/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_backbone_propagate`
(`Proofs.Backbone.kissat_backbone_propagate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem bb_prop_idx4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat := by grind

private theorem bb_prop_hdr_congr_te {h : FullHdr} {te : BitVec 64} :
    h.CfgEq (h.set_trail_end te) := by
  cases h; rfl

private theorem bb_prop_hdr_congr_ret {h : FullHdr} {te c0 c1 asz st : BitVec 64} :
    h.CfgEq (((((h.set_trail_end te).set_confl_lit0 c0).set_confl_lit1 c1).set_ant_sz
      asz).set_search_ticks st) := by
  cases h; rfl

/-- Shared loop invariant between outer (`prop`) and inner (`q`) propagation loops. -/
private structure BbPropLoopInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (te_cur : BitVec 64) (vs_cur : ArrVals) : Prop where
  arrs_eq : ∃ vals' lvl' rsns' trl',
    vs_cur = { vs with values := vals', level := lvl', reason := rsns', trail := trl' }
  arrs_ok : ArrLensOk (h.set_trail_end te_cur) bbPropArrs vs_cur
  trail_inv : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
    te_cur.toNat h.cur_level.toNat vs_cur.values vs_cur.level vs_cur.reason vs_cur.trail
  te_mono : h.trail_end.toNat ≤ te_cur.toNat
  trl_prefix : ∀ i < h.trail_end.toNat, vs_cur.trail[i]? = vs.trail[i]?
  lvl_rsn_prefix : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs_cur.level[v]? = vs.level[v]? ∧ vs_cur.reason[v]? = vs.reason[v]?
  lvl0_prop : h.cur_level.toNat = 0 →
    ∀ i, prop_start ≤ i → i < te_cur.toNat →
      (vs_cur.level[(vs_cur.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
  probe_seg_pres : ∀ saved, saved0 ≤ saved → saved ≤ prop_start → 0 < h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat h.trail_end.toNat vs.level vs.reason vs.trail
      saved h.cur_level.toNat →
    BackboneProbeSeg F_cur h.cur_vars.toNat te_cur.toNat vs_cur.level vs_cur.reason vs_cur.trail
      saved h.cur_level.toNat

private theorem bb_prop_loopInv_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0) :
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      h.trail_end vs := by
  have hse : h.set_trail_end h.trail_end = h := by cases h; rfl
  refine
    { arrs_eq := ⟨vs.values, vs.level, vs.reason, vs.trail, by cases vs; rfl⟩
      arrs_ok := by rw [hse]; exact hpre.hdr_ok.arrs_ok
      trail_inv := hpre.trail_inv
      te_mono := Nat.le_refl _
      trl_prefix := fun _ _ => rfl
      lvl_rsn_prefix := fun _ _ => ⟨rfl, rfl⟩
      lvl0_prop := fun hl0 i hi1 hi2 => by
        rcases hpre.lvl_mode with ⟨_, h0⟩ | ⟨hlt, _⟩
        · exact h0 i hi1 hi2
        · omega
      probe_seg_pres := fun _ _ _ _ hs => hs }

private theorem bb_prop_loopInv_to_post {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {te_cur c0 c1 asz st_cur : BitVec 64}
    {vs_cur : ArrVals} {ok : Bool}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      te_cur vs_cur)
    (hon : ok = false →
      c0.toNat < 2 * h.cur_vars.toNat ∧
      c1.toNat < 2 * h.cur_vars.toNat ∧
      vs_cur.values[c0.toNat]?.getD 0#8 = 0xFF#8 ∧
      vs_cur.values[c1.toNat]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat, c1.toNat]) ∧
      ∃ idx0, prop_start ≤ idx0 ∧ idx0 < te_cur.toNat ∧
        (vs_cur.trail[idx0]?.getD 0#32).toNat = c0.toNat ^^^ 1) :
    let h' :=
      ((((h.set_trail_end te_cur).set_confl_lit0 c0).set_confl_lit1 c1).set_ant_sz
        asz).set_search_ticks st_cur
    BbPropPost F_cur h h' vs vs_cur prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 ok := by
  intro h'
  have hte_le_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv
  have hcv_le := hpre.hdr_ok.cur_vars_le
  refine
    { hdr_eq := ⟨te_cur, c0, c1, asz, st_cur, rfl⟩
      arrs_eq := hinv.arrs_eq
      hdr_ok :=
        { max_vars_lt := hpre.hdr_ok.max_vars_lt
          wcap_lt := hpre.hdr_ok.wcap_lt
          cur_vars_le := hpre.hdr_ok.cur_vars_le
          trail_end_le := by change te_cur.toNat ≤ h.max_vars.toNat; omega
          wlen_le := hpre.hdr_ok.wlen_le
          arrs_ok := arrLensOk_congr_hdr (by cases h; rfl) hinv.arrs_ok }
      trail_inv := hinv.trail_inv
      te_mono := hinv.te_mono
      trl_prefix := hinv.trl_prefix
      lvl_rsn_prefix := hinv.lvl_rsn_prefix
      probe_seg_pres := hinv.probe_seg_pres
      on_confl := hon }

private theorem bb_prop_loopInv_push {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {te_cur : BitVec 64} {vs_cur : ArrVals}
    {prop_idx : Nat} {lit not_lit ot : BitVec 32}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      te_cur vs_cur)
    (hprop_ge : prop_start ≤ prop_idx) (hprop_lt : prop_idx < te_cur.toNat)
    (hlit : vs_cur.trail[prop_idx]?.getD 0#32 = lit)
    (hnl : not_lit = lit ^^^ 1#32)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hot_0 : vs_cur.values[ot.toNat]?.getD 0#8 = 0#8)
    (hte_lt : te_cur.toNat < h.max_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat])) :
    let clvl := h.cur_level.setWidth 32
    let rsn := (not_lit &&& pwLitMask) ||| pwBinFlag
    let vals' := (vs_cur.values.set ot.toNat 1#8).set (ot.toNat ^^^ 1) 0xFF#8
    let lvl' := vs_cur.level.set (ot.toNat / 2) clvl
    let rsns' := vs_cur.reason.set (ot.toNat / 2) rsn
    let trl' := vs_cur.trail.set te_cur.toNat ot
    let vs' := { vs_cur with values := vals', level := lvl', reason := rsns', trail := trl' }
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      (te_cur + 1#64) vs' := by
  intro clvl rsn vals' lvl' rsns' trl' vs'
  have hmx := hpre.hdr_ok.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hpre.hdr_ok.cur_vars_le
  have hte_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv
  have hte1 : (te_cur + 1#64).toNat = te_cur.toNat + 1 := by bv_omega
  have hcl_lt_u32 : h.cur_level.toNat < 2 ^ 32 := by
    rcases hpre.lvl_mode with ⟨hl0, _⟩ | ⟨_, hcm⟩ <;> omega
  have hclvl_nat : clvl.toNat = h.cur_level.toNat := bv64_setWidth32_toNat hcl_lt_u32
  have hvals_len : vs_cur.values.length = 2 * h.max_vars.toNat := hinv.arrs_ok .values (by decide)
  have hlvl_len : vs_cur.level.length = h.max_vars.toNat := hinv.arrs_ok .level (by decide)
  have hrsns_len : vs_cur.reason.length = h.max_vars.toNat := hinv.arrs_ok .reason (by decide)
  have htrl_len : vs_cur.trail.length = h.max_vars.toNat := hinv.arrs_ok .trail (by decide)
  have hmiss := BbTrailInv.var_unassigned hinv.trail_inv hot_0
  have hl0_ent : clvl.toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat]) := by
    intro hc0
    rw [hclvl_nat] at hc0
    have hlv_lit := hinv.lvl0_prop hc0 prop_idx hprop_ge hprop_lt
    have hlit_ent := hinv.trail_inv.l0_entails prop_idx hprop_lt hlv_lit
    rw [hlit] at hlit_ent
    have hent_comm := bb_entails_comm2 hent
    have hnl_neg : not_lit.toNat ^^^ 1 = lit.toNat := by
      rw [hnl, bv32_xor1_toNat]; exact nat_xor1_xor1 _
    rw [← hnl_neg] at hlit_ent
    exact backbone_resolve_l0 hent_comm hlit_ent
  have hbt' : BbTrailInv F_cur h.cur_vars.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0
      (te_cur + 1#64).toNat h.cur_level.toNat vals' lvl' rsns' trl' := by
    rw [hte1]
    exact BbTrailInv.push hinv.trail_inv (Nat.le_refl _) hot_lt hot_0 (by omega) (by omega)
      (by omega) (by rw [hclvl_nat]; exact hinv.trail_inv.cur_le_max)
      hinv.trail_inv.cur_le_max hl0_ent
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    rw [← hlit]; exact hinv.trail_inv.trl_lits_lt prop_idx hprop_lt
  have hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat := by
    rw [hnl, bv32_xor1_toNat]; exact litNeg_lt_two_mul hlit_lt
  have hte_mono0 := hinv.te_mono
  have hvs_eq : ∃ vals1 lvl1 rsns1 trl1,
      vs' = { vs with values := vals1, level := lvl1, reason := rsns1, trail := trl1 } := by
    rcases hinv.arrs_eq with ⟨va, lv, rs, tr, hcur⟩
    exact ⟨vals', lvl', rsns', trl', by simp only [vs', hcur]⟩
  have harrs_ok' : ArrLensOk (h.set_trail_end (te_cur + 1#64)) bbPropArrs vs' := by
    have hcongr := arrLensOk_congr_hdr (h' := h.set_trail_end (te_cur + 1#64))
      (by cases h; rfl) hinv.arrs_ok
    have hvl : vals'.length = vs_cur.values.length := by
      dsimp only [vals']; rw [List.length_set, List.length_set]
    have hll : lvl'.length = vs_cur.level.length := by
      dsimp only [lvl']; rw [List.length_set]
    have hrl : rsns'.length = vs_cur.reason.length := by
      dsimp only [rsns']; rw [List.length_set]
    have htl : trl'.length = vs_cur.trail.length := by
      dsimp only [trl']; rw [List.length_set]
    intro a ha
    have h1 := hcongr a ha
    simp only [ArrVals.get] at h1
    simp only [bbPropArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvl.trans h1
    · exact hll.trans h1
    · exact hrl.trans h1
    · exact htl.trans h1
    · exact h1
    · exact h1
  refine
    { arrs_eq := hvs_eq
      arrs_ok := harrs_ok'
      trail_inv := hbt'
      te_mono := by omega
      trl_prefix := fun i hi => by
        change trl'[i]? = vs.trail[i]?
        rw [List.getElem?_set_ne (by omega)]
        exact hinv.trl_prefix i hi
      lvl_rsn_prefix := fun i hi => by
        have hti := hinv.trl_prefix i hi
        have hne_v : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ot.toNat / 2 := by
          rw [← hti]; exact hmiss i (by omega)
        change lvl'[(vs.trail[i]?.getD 0#32).toNat / 2]? =
            vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]? ∧
          rsns'[(vs.trail[i]?.getD 0#32).toNat / 2]? =
            vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?
        rw [List.getElem?_set_ne hne_v.symm, List.getElem?_set_ne hne_v.symm]
        exact hinv.lvl_rsn_prefix i hi
      lvl0_prop := fun hc0 i hi1 hi2 => by
        rw [hte1] at hi2
        by_cases hie : i = te_cur.toNat
        · subst hie
          change (lvl'[(trl'[te_cur.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
          rw [List.getElem?_set_self (by omega), Option.getD_some,
            List.getElem?_set_self (by omega), Option.getD_some, hclvl_nat]
          exact hc0
        · change (lvl'[(trl'[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
          rw [List.getElem?_set_ne (Ne.symm hie),
            List.getElem?_set_ne (Ne.symm (hmiss i (by omega)))]
          exact hinv.lvl0_prop hc0 i hi1 (by omega)
      probe_seg_pres := fun saved hs0 hsp hpos hseg => by
        rw [hte1]
        have hseg_te := hinv.probe_seg_pres saved hs0 hsp hpos hseg
        exact BackboneProbeSeg.push hinv.trail_inv hseg_te hot_lt hot_0 (by omega) (by omega)
          (by omega) hclvl_nat hnl_lt (by omega) (bb_entails_comm2 hent) (by omega) hprop_lt
          (by rw [hlit, hnl, bv32_xor1_toNat]; exact (nat_xor1_xor1 _).symm) }

private theorem bb_prop_end_eq {vs_cur : ArrVals} {h : FullHdr}
    {prop off sz end_ : BitVec 64} {lit not_lit : BitVec 32}
    (hprop_idx : prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = prop.toNat)
    (hprop_mul : (prop * 4#64).toNat / 4 = prop.toNat)
    (htrl_len : vs_cur.trail.length = h.max_vars.toNat)
    (hwv_len : vs_cur.watch_vec.length = 4 * h.max_vars.toNat)
    (hprop_lt : prop.toNat < h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hlit : vs_cur.trail[(prop * 4#64).toNat / 4]'(by rw [hprop_mul]; omega) = lit)
    (hnl : not_lit = lit ^^^ 1#32)
    (hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off.toNat = watchOff vs_cur.watch_vec not_lit.toNat)
    (hsz_eq : sz.toNat = watchSize vs_cur.watch_vec not_lit.toNat)
    (hend_nat : end_.toNat = off.toNat + sz.toNat)
    (_hwb : watchOff vs_cur.watch_vec not_lit.toNat +
      watchSize vs_cur.watch_vec not_lit.toNat ≤ h.wcap.toNat)
    (_hwc : h.wcap.toNat < 2 * 2 ^ 28)
    {htp : prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs_cur.trail.length}
    {hi0p : ((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs_cur.watch_vec.length}
    {hi1p : (((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat + 1) %
      2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs_cur.watch_vec.length} :
    ((vs_cur.watch_vec[((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi0p).toNat +
     (vs_cur.watch_vec[(((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat + 1) %
      2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi1p).toNat) % 2 ^ 64 = end_.toNat := by
  have hget : ∀ {xs : List (BitVec 32)} {i j : Nat} {hi : i < xs.length} {hj : j < xs.length},
      i = j → xs[i]'hi = xs[j]'hj := by rintro xs i j hi hj rfl; rfl
  have htr_p : vs_cur.trail[prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp = lit := by
    simpa only [← hlit] using hget (xs := vs_cur.trail) (hi := htp)
      (hj := by rw [hprop_mul]; omega) (by rw [hprop_idx, hprop_mul])
  have hsh : ((BitVec.setWidth 64 not_lit) <<< 1#64).toNat = 2 * not_lit.toNat := by
    have hsh0 : ((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32).toNat =
        2 * not_lit.toNat :=
      bv64_shl1_sext (by rw [bv32_setWidth64_toNat]; omega)
    rw [show (1#64 : BitVec 64) = BitVec.signExtend 64 1#32 from by decide]; exact hsh0
  have hsh_raw : ((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat =
      2 * not_lit.toNat := by rw [htr_p, ← hnl]; exact hsh
  have hi0 : ((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * not_lit.toNat := by grind
  have hi1 : (((BitVec.setWidth 64 (vs_cur.trail[
      prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<< 1#64).toNat + 1) %
      2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * not_lit.toNat + 1 := by grind
  have hv0 := hget (xs := vs_cur.watch_vec) (hi := hi0p) (hj := by omega) hi0
  have hv1 := hget (xs := vs_cur.watch_vec) (hi := hi1p) (hj := by omega) hi1
  rw [hv0, hv1, hend_nat, hoff_eq, hsz_eq]
  simp only [watchOff, watchSize]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, Nat.mod_eq_of_lt (by omega)]

private abbrev BbPropOutSt := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × ArrVals

private def BbPropOutInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (hp : BitVec 64) (R : Mem 64 → Prop) :
    BbPropOutSt → Mem 64 → Prop
  | (_, st_cur, prop, te_cur, vs_cur), m1 =>
    prop_start ≤ prop.toNat ∧ prop.toNat ≤ te_cur.toNat ∧
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      te_cur vs_cur ∧
    (Eq (((h.set_trail_end te_cur).set_search_ticks st_cur).At hp) ⋆ ArrSet h bbPropArrs vs_cur ⋆
      R) m1

private abbrev BbPropBrkSt := BitVec 64 × BitVec 64 × ArrVals

private def BbPropBrkPost (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop st_cur : BitVec 64) (R : Mem 64 → Prop) :
    BbPropBrkSt → Mem 64 → Prop
  | (_, te_b, vs_b), mb =>
    prop.toNat < te_b.toNat ∧
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_b vs_b ∧
    (Eq (((h.set_trail_end te_b).set_search_ticks st_cur).At hp) ⋆
      array (t := i8) h.values vs_b.values ⋆ array (t := i32) h.level vs_b.level ⋆
      array (t := i32) h.reason vs_b.reason ⋆ array (t := i32) h.trail vs_b.trail ⋆
      array (t := i32) h.watch_vec vs_b.watch_vec ⋆
      array (t := i32) h.watch_stk vs_b.watch_stk ⋆ R) mb

private abbrev BbPropInSt := BitVec 64 × BitVec 64 × ArrVals

private def BbPropInInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop off end_ st_cur : BitVec 64)
    (lit not_lit : BitVec 32) (wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    BbPropInSt → Mem 64 → Prop
  | (q, te_i, vs_i), mi =>
    off.toNat ≤ q.toNat ∧ q.toNat ≤ end_.toNat ∧
    prop.toNat < te_i.toNat ∧ vs_i.trail[prop.toNat]?.getD 0#32 = lit ∧
    vs_i.watch_stk = wstk ∧
    BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat q.toNat (end_.toNat - q.toNat) ∧
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_i vs_i ∧
    (Eq (((h.set_trail_end te_i).set_search_ticks st_cur).At hp) ⋆
      array (t := i8) h.values vs_i.values ⋆ array (t := i32) h.level vs_i.level ⋆
      array (t := i32) h.reason vs_i.reason ⋆ array (t := i32) h.trail vs_i.trail ⋆
      array (t := i32) h.watch_vec vs_i.watch_vec ⋆
      array (t := i32) h.watch_stk vs_i.watch_stk ⋆ R) mi

private def BbPropBinInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (prop_start saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
    (lvl0 rsns0 trl0 : List (BitVec 32)) (hp prop st_cur : BitVec 64)
    (lit : BitVec 32) (wstk : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 64 × ArrVals) → Mem 64 → Prop
  | (te', vs'), m' =>
    prop.toNat < te'.toNat ∧ vs'.trail[prop.toNat]?.getD 0#32 = lit ∧
    BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te' vs' ∧
    vs'.watch_stk = wstk ∧
    (Eq (((h.set_trail_end te').set_search_ticks st_cur).At hp) ⋆
      array (t := i8) h.values vs'.values ⋆ array (t := i32) h.level vs'.level ⋆
      array (t := i32) h.reason vs'.reason ⋆ array (t := i32) h.trail vs'.trail ⋆
      array (t := i32) h.watch_vec vs'.watch_vec ⋆
      array (t := i32) h.watch_stk vs'.watch_stk ⋆ R) m'

private theorem bb_prop_watch_slice {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {vs_cur : ArrVals} {te_cur off sz end_ : BitVec 64}
    {not_lit : BitVec 32} {wvec wstk : List (BitVec 32)}
    {hinv : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0
      rsns0 trl0 te_cur vs_cur}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hwvec : wvec = vs_cur.watch_vec) (hwstk : wstk = vs_cur.watch_stk)
    (hwv_len : wvec.length = 4 * h.max_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff : off = BitVec.setWidth 64 (wvec[2 * not_lit.toNat]'(by omega)))
    (hsz : sz = BitVec.setWidth 64 (wvec[2 * not_lit.toNat + 1]'(by omega)))
    (hend : end_ = off + sz) :
    off.toNat = watchOff wvec not_lit.toNat ∧
    sz.toNat = watchSize wvec not_lit.toNat ∧
    end_.toNat = off.toNat + sz.toNat ∧
    end_.toNat ≤ h.wcap.toNat ∧
    BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat off.toNat (end_.toNat - off.toNat) ∧
    watchOff wvec not_lit.toNat + watchSize wvec not_lit.toNat ≤ h.wcap.toNat := by
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hpre.hdr_ok.wcap_lt; unfold dimacsBound at hwc
  have hw_eq : wvec = vs.watch_vec := by
    rcases hinv.arrs_eq with ⟨_, _, _, _, hcur⟩; rw [hwvec, hcur]
  have hws_eq : wstk = vs.watch_stk := by
    rcases hinv.arrs_eq with ⟨_, _, _, _, hcur⟩; rw [hwstk, hcur]
  have hwb := hpre.watches_ok.bounds not_lit.toNat hnl_lt
  have hwl := hpre.hdr_ok.wlen_le
  have hoff_eq : off.toNat = watchOff wvec not_lit.toNat := by
    rw [hoff, watchOff, List.getElem?_eq_getElem (by omega), Option.getD_some,
      bv32_setWidth64_toNat]
  have hsz_eq : sz.toNat = watchSize wvec not_lit.toNat := by
    rw [hsz, watchSize, List.getElem?_eq_getElem (by omega), Option.getD_some,
      bv32_setWidth64_toNat]
  have hend_nat : end_.toNat = off.toNat + sz.toNat := by grind
  have hwb_cap : watchOff wvec not_lit.toNat + watchSize wvec not_lit.toNat ≤ h.wcap.toNat := by
    rw [← hw_eq] at hwb; omega
  have hend_le : end_.toNat ≤ h.wcap.toNat := by rw [hend_nat, hoff_eq, hsz_eq]; exact hwb_cap
  have hslice0 : BbWatchSliceOk F_cur h.cur_vars.toNat wstk not_lit.toNat
      off.toNat (end_.toNat - off.toNat) := by
    rw [hws_eq, hoff_eq, show end_.toNat - watchOff wvec not_lit.toNat =
      watchSize wvec not_lit.toNat by rw [hend_nat, hoff_eq, hsz_eq]; omega]
    rw [hw_eq]; exact hpre.watches_ok.slices not_lit.toNat hnl_lt
  exact ⟨hoff_eq, hsz_eq, hend_nat, hend_le, hslice0, hwb_cap⟩

private theorem bb_prop_bin_confl {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {prop te_i ticks st_cur : BitVec 64} {vs_i : ArrVals}
    {lit not_lit ot : BitVec 32}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hprop_ge : prop_start ≤ prop.toNat) (hprop_lt_i : prop.toNat < te_i.toNat)
    (hlit_i : vs_i.trail[prop.toNat]?.getD 0#32 = lit)
    (hnl : not_lit = lit ^^^ 1#32)
    (hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat]))
    (hinv_i : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_i vs_i)
    (hov_neg : (BitVec.signExtend 32 (vs_i.values[ot.toNat]?.getD 0#8)).slt 0#32 = true) :
    let h' :=
      ((((h.set_trail_end te_i).set_confl_lit0 (BitVec.setWidth 64 not_lit)).set_confl_lit1
        (BitVec.setWidth 64 ot)).set_ant_sz ticks).set_search_ticks st_cur
    BbPropPost F_cur h h' vs vs_i prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 false := by
  intro h'
  have hov_ff : vs_i.values[ot.toNat]?.getD 0#8 = 0xFF#8 :=
    (bv8_dom_slt0 (hinv_i.trail_inv.vals_dom ot.toNat hot_lt)).mp hov_neg
  have hnl_ff : vs_i.values[not_lit.toNat]?.getD 0#8 = 0xFF#8 := by
    have htr := hinv_i.trail_inv.trl_vals_ok prop.toNat hprop_lt_i
    rw [hlit_i] at htr; dsimp only at htr
    have hle : lit.toNat ^^^ 1 = not_lit.toNat := by rw [hnl, bv32_xor1_toNat]
    rw [hle] at htr; exact htr.2
  exact bb_prop_loopInv_to_post (c0 := BitVec.setWidth 64 not_lit)
    (c1 := BitVec.setWidth 64 ot) (asz := ticks) (st_cur := st_cur) hpre hinv_i fun _ =>
      ⟨by rw [bv32_setWidth64_toNat]; exact hnl_lt,
       by rw [bv32_setWidth64_toNat]; exact hot_lt,
       by rw [bv32_setWidth64_toNat]; exact hnl_ff,
       by rw [bv32_setWidth64_toNat]; exact hov_ff,
       by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hent,
       prop.toNat, hprop_ge, hprop_lt_i,
       by rw [bv32_setWidth64_toNat, hlit_i, hnl, bv32_xor1_toNat]; exact (nat_xor1_xor1 _).symm⟩

private theorem m6InitExt_len (sw : BitVec 64) :
    (Spec.Tiers.m6InitExt sw).length = 288 := by
  rw [Spec.Tiers.m6InitExt]
  simp only [List.length_set, List.length_replicate, Spec.Config.m6ExtWords]

private theorem addTicksExt_m6Geom {hp : BitVec 64} {sw probing stable ticks : BitVec 64}
    {ext : List (BitVec 64)} (hm6 : M6Geom hp ext) :
    M6Geom hp (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  unfold Spec.Tiers.addTicksExt Spec.Tiers.m6Ensure
  refine M6Geom.set ?_ _ _
  split
  · exact hm6
  · exact ⟨hm6.cfg, m6InitExt_len sw⟩

private theorem addTicksExt_w2aRel (sw probing stable ticks : BitVec 64)
    (ext : List (BitVec 64)) :
    M6ExtW2aRel ext (Spec.Tiers.addTicksExt sw probing stable ext ticks) := by
  intro ⟨hlen, h0⟩
  have hidx : 29 ≤ Spec.Tiers.addTicksIdx probing stable := by
    unfold Spec.Tiers.addTicksIdx Spec.Config.m6WWmBase Spec.Tiers.m6WmProbingTicks
      Spec.Tiers.m6WmStableTicks Spec.Tiers.m6WmFocusedTicks
    split
    · omega
    · split <;> omega
  have hme : Spec.Tiers.m6Ensure sw ext = ext := by
    unfold Spec.Tiers.m6Ensure; simp only [h0, ↓reduceIte]
  unfold Spec.Tiers.addTicksExt
  rw [hme]
  refine ⟨⟨by rw [List.length_set]; exact hlen, ?_⟩, fun k hk1 hk8 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h0
  · rw [List.getElem?_set_ne (by omega)]

private theorem bb_prop_finish_q
    {Q : Post [.bool]} {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {prop_start saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {res : Bool} {hp : BitVec 64} {ext0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hQ : ∀ ok h' ext' vs' m',
      M6Geom hp ext' → M6ExtW2aRel ext0 ext' →
      BbPropPost F_cur h h' vs vs' prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 ok →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' bbPropArrs vs' ⋆ R) m' →
      Q (ok, PUnit.unit) m')
    (hcfg : h.CfgEq h')
    (hpost : BbPropPost F_cur h h' vs vs' prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 res)
    (hm : (Eq (h'.At hp) ⋆ bbExtInv hp ext0 ⋆ (ArrSet h bbPropArrs vs' ⋆ R)) m) :
    Q (res, PUnit.unit) m := by
  rw [ArrSet.congr_hdr hcfg] at hm
  obtain ⟨ext', hm6', hrel', hm'⟩ := sep_bbExtInv_elim hm
  exact hQ res h' ext' vs' m hm6' hrel' hpost (by framecalc using hm')

private theorem bb_prop_after_step
    {Γ : Env} {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr}
    {ext0 : List (BitVec 64)} {vs : ArrVals} {prop_start saved0 max_lvl : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {hp ticks st_cur prop off_raw q_b te_b : BitVec 64}
    {vs_b : ArrVals} {mb : Mem 64} {J_out : Cont [.bits 64, .bits 64]}
    (hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec)
    (hOut : ∀ st' m'',
      h.cur_vars.toNat - st'.2.2.1.toNat < h.cur_vars.toNat - prop.toNat →
      BbPropOutInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp
        (bbExtInv hp ext0 ⋆ R) st' m'' →
      J_out (st'.1, st'.2.2.1, PUnit.unit) m'')
    (hprop_ge : prop_start ≤ prop.toNat)
    (hprop_le : prop.toNat ≤ h.cur_vars.toNat)
    (hBrk : BbPropBrkPost F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0
      hp prop st_cur (bbExtInv hp ext0 ⋆ R) (q_b, te_b, vs_b) mb) :
    wp Γ Q X
      (Expr.let_ (op2 (.sub i64) (Arg.var q_b) (Arg.var off_raw)) fun p =>
        Expr.let_ (op2 (.add i64) (Arg.var p.1) (Arg.imm 31)) fun p =>
          Expr.let_ (op1 (.sext 32 64) (Arg.imm 5)) fun p_1 =>
            Expr.let_ (op2 (.lshr i64) (Arg.var p.1) (Arg.var p_1.1)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.imm 1) (Arg.var p.1)) fun p =>
                Expr.call (as := [i64, i64]) (bs := []) "kissat_add_ticks"
                  (Arg.var hp, Arg.var p.1, PUnit.unit) fun _ =>
                Expr.group (sig := [[i64]])
                  (fun _Js =>
                    Blocks.cons
                      (fun p_ =>
                        Expr.jump J_out (Arg.var p_.1, Arg.var (prop + 1#64), ()))
                      Blocks.nil)
                  fun Js =>
                  Expr.let_
                    (op2 (.cmp .ugt i64 .bool (by decide)) (Arg.var ticks) (Arg.var p.1))
                    fun p_2 =>
                    Expr.jnz (Arg.var p_2.1)
                      (Expr.let_ (op2 (.sub i64) (Arg.var ticks) (Arg.var p.1)) fun p =>
                        Expr.jump Js.1 (Arg.var p.1, ()))
                      (Expr.jump Js.1 (Arg.imm 0, ())))
      mb := by
  rcases hBrk with ⟨hprop_lt_b, hinv_b, hmb⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      let R_arr : Mem 64 → Prop :=
        array (t := i8) h.values vs_b.values ⋆ array (t := i32) h.level vs_b.level ⋆
          array (t := i32) h.reason vs_b.reason ⋆ array (t := i32) h.trail vs_b.trail ⋆
          array (t := i32) h.watch_vec vs_b.watch_vec ⋆
          array (t := i32) h.watch_stk vs_b.watch_stk ⋆ R
      have hmb_ext : (Eq (((h.set_trail_end te_b).set_search_ticks st_cur).At hp) ⋆
          bbExtInv hp ext0 ⋆ R_arr) mb := by
        dsimp only [R_arr]; framecalc using hmb
      obtain ⟨ext_c, hm6_c, hrel_c, hmb_c⟩ := sep_bbExtInv_elim hmb_ext
      apply wp_call_of_spec
      apply hAddTicks
      dsimp only [Arg.val]
      refine ⟨(h.set_trail_end te_b).set_search_ticks st_cur, ext_c, R_arr, hm6_c,
        (by dsimp only [Arg.val]; exact hmb_c), ?_⟩
      intro mt hmt
      let ticks_arg : BitVec 64 :=
        1 + (q_b - off_raw + 31) >>> OfNat.ofNat 5
      let st' := if h.probing ≠ 0#64 then st_cur else st_cur + ticks_arg
      let ext' := Spec.Tiers.addTicksExt h.switched h.probing h.stable ext_c ticks_arg
      have hhdr_eq :
          Spec.Tiers.addTicksHdr ((h.set_trail_end te_b).set_search_ticks st_cur) ticks_arg =
            (h.set_trail_end te_b).set_search_ticks st' := by
        have hpb : ((h.set_trail_end te_b).set_search_ticks st_cur).probing = h.probing := by
          cases h; rfl
        unfold Spec.Tiers.addTicksHdr; dsimp only [st']; rw [hpb]
        split <;> first | rfl | (cases h; rfl)
      have hsw_eq : ((h.set_trail_end te_b).set_search_ticks st_cur).switched = h.switched := rfl
      have hpr_eq : ((h.set_trail_end te_b).set_search_ticks st_cur).probing = h.probing := rfl
      have hsb_eq : ((h.set_trail_end te_b).set_search_ticks st_cur).stable = h.stable := rfl
      dsimp only [Arg.val] at hmt
      change (Eq ((Spec.Tiers.addTicksHdr ((h.set_trail_end te_b).set_search_ticks st_cur)
        ticks_arg).At hp) ⋆ array64 (hp - 2304#64) (Spec.Tiers.addTicksExt
          ((h.set_trail_end te_b).set_search_ticks st_cur).switched
          ((h.set_trail_end te_b).set_search_ticks st_cur).probing
          ((h.set_trail_end te_b).set_search_ticks st_cur).stable ext_c ticks_arg) ⋆
        R_arr) mt at hmt
      rw [hhdr_eq, hsw_eq, hpr_eq, hsb_eq] at hmt
      change (Eq (((h.set_trail_end te_b).set_search_ticks st').At hp) ⋆
        array64 (hp - 2304#64) ext' ⋆ R_arr) mt at hmt
      have hmt' := sep_bbExtInv_intro
        (addTicksExt_m6Geom (sw := h.switched) (probing := h.probing) (stable := h.stable)
          (ticks := ticks_arg) hm6_c)
        (m6ExtW2aRel_trans hrel_c
          (addTicksExt_w2aRel h.switched h.probing h.stable ticks_arg ext_c))
        hmt
      refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun _ m' => m' = mt) ?_ ?_
      · rintro _ ticks' m' rfl
        rw [Blocks.get_here]
        have hte_cv_b := BbTrailInv.te_le_cur_vars hinv_b.trail_inv
        exact hOut (ticks', st', prop + 1#64, te_b, vs_b) m' (by bv_omega)
          ⟨by bv_omega, by bv_omega, hinv_b,
           by rw [arrSet_bbProp]; dsimp only [R_arr] at hmt'; framecalc using hmt'⟩
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => rfl
          · ftactic => rfl

private theorem bb_prop_bin_push_grp
    {Γ : Env} {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {prop_start saved0 max_lvl : Nat} {vals0 : List (BitVec 8)}
    {lvl0 rsns0 trl0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {hp prop te_i st_cur : BitVec 64} {vs_i : ArrVals} {lit not_lit ot ot_raw nl_raw : BitVec 32}
    {ov_raw : BitVec 8} {wstk : List (BitVec 32)} {mi : Mem 64}
    {Js_out : Cont []}
    (hpre : BbPropPre F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0)
    (hJs : ∀ st m',
      BbPropBinInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur lit
        wstk R st m' → Js_out () m')
    (hprop_ge : prop_start ≤ prop.toNat) (hprop_lt_i : prop.toNat < te_i.toNat)
    (hlit_i : vs_i.trail[prop.toNat]?.getD 0#32 = lit)
    (hnl : not_lit = lit ^^^ 1#32) (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_lit.toNat, ot.toNat]))
    (hws_i : vs_i.watch_stk = wstk)
    (hinv_i : BbPropLoopInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 te_i vs_i)
    (hmi :
      (Eq (((h.set_trail_end te_i).set_search_ticks st_cur).At hp) ⋆
        array (t := i8) h.values vs_i.values ⋆ array (t := i32) h.level vs_i.level ⋆
        array (t := i32) h.reason vs_i.reason ⋆ array (t := i32) h.trail vs_i.trail ⋆
        array (t := i32) h.watch_vec vs_i.watch_vec ⋆
        array (t := i32) h.watch_stk vs_i.watch_stk ⋆ R) mi)
    (hot_raw_eq : ot_raw = ot) (hnl_raw_eq : nl_raw = not_lit)
    (hov_raw_eq : ov_raw = vs_i.values[ot.toNat]?.getD 0#8) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _Js_1 => Blocks.cons (fun _ => Expr.jump Js_out ()) Blocks.nil)
        fun Js =>
        Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p =>
          Expr.let_ (op1 (.sext 8 32) (Arg.var ov_raw)) fun p_1 =>
            Expr.let_ (op1 (.sext 8 32) (Arg.var p.1)) fun p =>
              Expr.let_ (op2 (.cmp .eq i32 .bool (by decide)) (Arg.var p_1.1) (Arg.var p.1))
                fun p =>
          Expr.jnz (Arg.var p.1)
            (Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
            Expr.load i64 (Arg.var p.1) fun ld =>
            Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 768)) fun p =>
            Expr.load i64 (Arg.var p.1) fun ld_1 =>
            Expr.let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var ld) (Arg.var ld_1)) fun p =>
            Expr.jnz (Arg.var p.1)
              (Expr.let_ (op1 (.zext 32 64) (Arg.var ot_raw)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var h.values) (Arg.var p.1)) fun p =>
              Expr.let_ (op1 (.trunc 32 8) (Arg.imm 1)) fun p_2 =>
              Expr.store (Arg.var p_2.1) (Arg.var p.1)
              (Expr.let_ (op2 (.xor i32) (Arg.var ot_raw) (Arg.imm 1)) fun p =>
              Expr.let_ (op1 (.zext 32 64) (Arg.var p.1)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var h.values) (Arg.var p.1)) fun p =>
              Expr.let_ (op1 (.neg i32) (Arg.imm 1)) fun p_3 =>
              Expr.let_ (op1 (.trunc 32 8) (Arg.var p_3.1)) fun p_4 =>
              Expr.store (Arg.var p_4.1) (Arg.var p.1)
              (Expr.let_ (op2 (.lshr i32) (Arg.var ot_raw) (Arg.imm 1)) fun p =>
              Expr.let_ (op1 (.zext 32 64) (Arg.var p.1)) fun p =>
              Expr.let_ (op2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var h.level) (Arg.var p.1)) fun p =>
              Expr.store (Arg.var (t := i32) (BitVec.setWidth 32 h.cur_level)) (Arg.var p.1)
              (Expr.let_ (op2 (.lshr i32) (Arg.var ot_raw) (Arg.imm 1)) fun p =>
              Expr.let_ (op1 (.zext 32 64) (Arg.var p.1)) fun p =>
              Expr.let_ (op2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var h.reason) (Arg.var p.1)) fun p =>
              Expr.let_ (op2 (.and i32) (Arg.var nl_raw) (Arg.imm 2147483647)) fun p_5 =>
              Expr.let_ (op2 (.or i32) (Arg.var p_5.1) (Arg.imm 2147483648)) fun p_6 =>
              Expr.store (Arg.var p_6.1) (Arg.var p.1)
              (Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
              Expr.load i64 (Arg.var p.1) fun ld =>
              Expr.let_ (op2 (.mul i64) (Arg.var ld) (Arg.imm 4)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var h.trail) (Arg.var p.1)) fun p =>
              Expr.store (Arg.var (t := i32) ot_raw) (Arg.var p.1)
              (Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
              Expr.load i64 (Arg.var p.1) fun ld =>
              Expr.let_ (op2 (.add i64) (Arg.var ld) (Arg.imm 1)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p_7 =>
              Expr.store (Arg.var p.1) (Arg.var p_7.1) (Expr.jump Js.1 ())))))))
              (Expr.jump Js.1 ()))
            (Expr.jump Js.1 ()))
      mi := by
  subst hot_raw_eq; subst hnl_raw_eq
  refine wp_join_state0 (α := BitVec 64 × ArrVals)
    (BbPropBinInv F_cur h vs prop_start saved0 max_lvl vals0 lvl0 rsns0 trl0 hp prop st_cur lit
      wstk R) ?_ ?_
  · rintro _ ⟨te', vs'⟩ m' hbin
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJs (te', vs') m' hbin
  · intro Jp hJp
    simp only [op1_eq_mk, op2_eq_mk]
    have hte_cv := BbTrailInv.te_le_cur_vars hinv_i.trail_inv
    have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
    have hcv := hpre.hdr_ok.cur_vars_le
    have hvals_len : vs_i.values.length = 2 * h.max_vars.toNat := hinv_i.arrs_ok .values (by decide)
    have hlvl_len : vs_i.level.length = h.max_vars.toNat := hinv_i.arrs_ok .level (by decide)
    have hrsns_len : vs_i.reason.length = h.max_vars.toNat := hinv_i.arrs_ok .reason (by decide)
    have htrl_len : vs_i.trail.length = h.max_vars.toNat := hinv_i.arrs_ok .trail (by decide)
    have hte_idx : te_i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = te_i.toNat :=
      bb_prop_idx4 te_i (by omega)
    have hot_sh :
        ((BitVec.setWidth 64 (ot_raw >>> 1#32)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4) =
          ot_raw.toNat / 2 := by grind
    have hot_mv : ot_raw.toNat < 2 * h.max_vars.toNat := Nat.lt_of_lt_of_le hot_lt (by omega)
    have hot1_mv : (ot_raw.toNat ^^^ 1) < 2 * h.max_vars.toNat :=
      Nat.lt_of_lt_of_le (litNeg_lt_two_mul hot_lt) (by omega)
    have hot_n : (BitVec.setWidth 64 ot_raw).toNat = ot_raw.toNat := bv32_setWidth64_toNat ot_raw
    have hot1_n : (BitVec.setWidth 64 (ot_raw ^^^ 1#32)).toNat = ot_raw.toNat ^^^ 1 := by
      rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hte_lt : te_i.toNat < h.max_vars.toNat := by assumption
          have hov_sext0 : BitVec.signExtend 32 ov_raw = 0#32 := by assumption
          have hot_0 : vs_i.values[ot_raw.toNat]?.getD 0#8 = 0#8 :=
            hov_raw_eq ▸ (bv8_sext32_eq0 ov_raw).mp hov_sext0
          have hpush := bb_prop_loopInv_push hpre hinv_i hprop_ge hprop_lt_i hlit_i hnl hot_lt
            hot_0 hte_lt hent
          have hte1 : (te_i + 1#64).toNat = te_i.toNat + 1 := by bv_omega
          have hte_mul : (te_i * 4#64).toNat / 4 = te_i.toNat := by grind
          have hsh1 : (ot_raw >>> 1).toNat = ot_raw.toNat / 2 := bv32_lshr1_toNat ot_raw
          have hhdr_te :
              ((h.set_trail_end te_i).set_search_ticks st_cur).set_trail_end (te_i + 1#64) =
                (h.set_trail_end (te_i + 1#64)).set_search_ticks st_cur := by
            cases h; rfl
          revert hov_raw_eq; revert hnl; revert hlit_i; revert hws_i
          subst_vars
          intro hws_i hlit_i hnl hov_raw_eq
          refine hJp (te_i + 1#64, _) _ ⟨by bv_omega, ?_, hpush, hws_i, ?_⟩
          · change (vs_i.trail.set te_i.toNat ot_raw)[prop.toNat]?.getD 0#32 = lit
            rw [List.getElem?_set_ne (by omega)]; exact hlit_i
          · dsimp only [pwLitMask, pwBinFlag]
            rw [hnl]
            try simp only [hhdr_te, hte_mul, hsh1] at *
            framecalc
      · ftactic => exact hJp (te_i, vs_i) mi ⟨hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩
      · ftactic => exact hJp (te_i, vs_i) mi ⟨hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩

/-- FrameCalc WP soundness proof for `kissat_backbone_propagate`. -/
public theorem kissat_backbone_propagate_wp (Γ : Env)
    (hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec) :
    ∀ a m Q X, backbonePropagateSpec a m Q X →
      Func.wp Γ kissat_backbone_propagate_body a m Q X := by
  rintro ⟨hp, prop_start, stop_early, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, ext0, vs, saved0, max_lvl, vals0, lvl0, rsns0, trl0, R, hm6_0, hpre, hm0, hQ⟩
  have hmx := hpre.hdr_ok.max_vars_lt; unfold dimacsBound at hmx
  have hwc := hpre.hdr_ok.wcap_lt; unfold dimacsBound at hwc
  have hcv := hpre.hdr_ok.cur_vars_le
  have hte_mv := hpre.hdr_ok.trail_end_le
  have hwl := hpre.hdr_ok.wlen_le
  let nlits := h.cur_vars <<< 1#64
  have hnlits : nlits.toNat = 2 * h.cur_vars.toNat := bv64_shl1_nat (by omega)
  unfold Func.wp kissat_backbone_propagate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BbPropOutSt) (fun st => (st.1, st.2.2.1, ()))
        (fun st => h.cur_vars.toNat - st.2.2.1.toNat)
        (BbPropOutInv F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 hp
          (bbExtInv hp ext0 ⋆ R))
        ?_ ?_
      · intro _ hOut
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm0' : (Eq (h.At hp) ⋆ ArrSet h bbPropArrs vs ⋆ bbExtInv hp ext0 ⋆ R) m0 :=
              sep_bbExtInv_intro hm6_0 (m6ExtW2aRel_refl ext0) (by framecalc using hm0)
            exact hOut (h.ant_sz, h.search_ticks, prop_start, h.trail_end, vs) m0
              ⟨Nat.le_refl _, hpre.prop_le, bb_prop_loopInv_init hpre,
               by have hse : (h.set_trail_end h.trail_end).set_search_ticks h.search_ticks = h := by
                    cases h; rfl
                  rw [hse]; exact sep_cast hm0' (by ac_rfl)⟩
      · rintro _ ⟨ticks, st_cur, prop, te_cur, vs_cur⟩ m1 hOutInv hOut
        rcases hOutInv with ⟨hprop_ge, hprop_le, hinv, hm1⟩
        rw [Blocks.get_here]
        have hte_cv := BbTrailInv.te_le_cur_vars hinv.trail_inv
        have hvals_len : vs_cur.values.length = 2 * h.max_vars.toNat :=
          hinv.arrs_ok .values (by decide)
        have hlvl_len : vs_cur.level.length = h.max_vars.toNat :=
          hinv.arrs_ok .level (by decide)
        have hrsns_len : vs_cur.reason.length = h.max_vars.toNat :=
          hinv.arrs_ok .reason (by decide)
        have htrl_len : vs_cur.trail.length = h.max_vars.toNat :=
          hinv.arrs_ok .trail (by decide)
        have hwv_len : vs_cur.watch_vec.length = 4 * h.max_vars.toNat :=
          hinv.arrs_ok .watch_vec (by decide)
        have hws_len : vs_cur.watch_stk.length = h.wcap.toNat :=
          hinv.arrs_ok .watch_stk (by decide)
        have hprop_idx : prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = prop.toNat :=
          bb_prop_idx4 prop (by omega)
        rw [arrSet_bbProp] at hm1
        sym =>
          fstep
          fstep
          fstep
          fstep
          · ftactic =>
              have hprop_lt : prop.toNat < te_cur.toNat := by assumption
              sym =>
                fstep
                fstep
                fstep
                ftactic =>
                  have hprop_mul : (prop * 4#64).toNat / 4 = prop.toNat := by grind
                  let lit := vs_cur.trail[(prop * 4#64).toNat / 4]'(by rw [hprop_mul]; omega)
                  have hlit_eq : vs_cur.trail[prop.toNat]?.getD 0#32 = lit := by
                    simp only [lit, hprop_mul]
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                    rw [← hlit_eq]; exact hinv.trail_inv.trl_lits_lt prop.toNat hprop_lt
                  let not_lit := lit ^^^ 1#32
                  have hnl_lt : not_lit.toNat < 2 * h.cur_vars.toNat := by
                    change (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat
                    rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hlit_lt
                  have hsh1 :
                      ((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32).toNat =
                        2 * not_lit.toNat :=
                    bv64_shl1_sext (by rw [bv32_setWidth64_toNat]; omega)
                  have hnl0_idx :
                      ((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32).toNat *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * not_lit.toNat := by grind
                  have hnl1_idx :
                      (((BitVec.setWidth 64 not_lit) <<< BitVec.signExtend 64 1#32) +
                        1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * not_lit.toNat + 1 := by grind
                  have hnl0_idx' := hnl0_idx
                  have hnl1_idx' := hnl1_idx
                  dsimp only [not_lit, lit] at hnl0_idx' hnl1_idx'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let wvec := vs_cur.watch_vec
                      let wstk := vs_cur.watch_stk
                      have hwv_len' : wvec.length = 4 * h.max_vars.toNat := hwv_len
                      have hws_len' : wstk.length = h.wcap.toNat := hws_len
                      let off : BitVec 64 :=
                        BitVec.setWidth 64 (wvec[2 * not_lit.toNat]'(by omega))
                      let sz : BitVec 64 :=
                        BitVec.setWidth 64 (wvec[2 * not_lit.toNat + 1]'(by omega))
                      let end_ := off + sz
                      obtain ⟨hoff_eq, hsz_eq, hend_nat, hend_le, hslice0, hwb_cap⟩ :=
                        bb_prop_watch_slice (wvec := wvec) (wstk := wstk) (off := off) (sz := sz)
                          (end_ := end_) hpre rfl rfl hwv_len' hcv hnl_lt rfl rfl rfl
                          (hinv := hinv)
                      have hend_eq_raw : ∀ {htp} {hi0p} {hi1p},
                          ((vs_cur.watch_vec[((BitVec.setWidth 64 (vs_cur.trail[
                            prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<<
                            1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi0p).toNat +
                           (vs_cur.watch_vec[(((BitVec.setWidth 64 (vs_cur.trail[
                            prop.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'htp ^^^ 1#32)) <<<
                            1#64).toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi1p).toNat) %
                            2 ^ 64 = end_.toNat :=
                        fun {htp} {hi0p} {hi1p} =>
                          bb_prop_end_eq hprop_idx hprop_mul htrl_len hwv_len (by omega) hcv hmx
                            rfl rfl hnl_lt hoff_eq hsz_eq hend_nat hwb_cap hwc
                      refine wp_while_break_state (α := BbPropInSt) (β := BbPropBrkSt)
                        (fun st => (st.1, ()))
                        (BbPropBrkPost F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0
                          trl0 hp prop st_cur (bbExtInv hp ext0 ⋆ R))
                        (fun st => (st.1, ())) (fun st => end_.toNat - st.1.toNat)
                        (BbPropInInv F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0
                          trl0 hp prop off end_ st_cur lit not_lit wstk (bbExtInv hp ext0 ⋆ R))
                        ?_ ?_ ?_
                      · rintro _ ⟨q_b, te_b, vs_b⟩ mb hBrk
                        rw [Blocks.get_here]
                        exact bb_prop_after_step hAddTicks hOut hprop_ge
                          (Nat.le_trans hprop_le hte_cv) hBrk
                      · intro _ _ ⟨q, te_i, vs_i⟩ mi hB hL hIn
                        rcases hIn with
                          ⟨hq_ge, hq_le, hprop_lt_i, hlit_i, hws_i, hslice_i, hinv_i, hmi⟩
                        rw [Blocks.get_here]
                        have hq_idx : q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = q.toNat :=
                          bb_prop_idx4 q (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hB (q + 1#64, te_i, vs_i) mi ⟨hprop_lt_i, hinv_i, hmi⟩
                          · ftactic =>
                              have hq_lt : q.toNat < end_.toNat := by
                                rw [← hend_eq_raw]; assumption
                              have hq_lt_cap : q.toNat < h.wcap.toNat :=
                                Nat.lt_of_lt_of_le hq_lt hend_le
                              have hws_i_len : vs_i.watch_stk.length = h.wcap.toNat := by
                                rw [hws_i]; exact hws_len'
                              have hqw_raw :
                                  (vs_i.watch_stk[q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                    2147483648#32) = 0#32 := by
                                assumption
                              have hqw_large :
                                  (vs_i.watch_stk[q.toNat]'(by rw [hws_i_len]; exact hq_lt_cap) &&&
                                    pwBinFlag) = 0#32 := by
                                simpa [hq_idx, pwBinFlag] using hqw_raw
                              obtain ⟨h2le, hslice'⟩ := BbWatchSliceOk.step_large hslice_i
                                (Nat.sub_pos_of_lt hq_lt)
                                (by rw [← hws_i, List.getElem?_eq_getElem
                                      (by rw [hws_i_len]; exact hq_lt_cap)])
                                hqw_large
                              have hq_lt_sum : q.toNat < off.toNat + sz.toNat := hend_nat ▸ hq_lt
                              exact hL (q + 1#64 + 1#64, te_i, vs_i) mi (by bv_omega)
                                ⟨by bv_omega, by bv_omega, hprop_lt_i, hlit_i, hws_i,
                                 by rw [show (q + 1#64 + 1#64).toNat = q.toNat + 2 by bv_omega]
                                    exact hslice',
                                 hinv_i, hmi⟩
                          · ftactic =>
                              have hq_lt : q.toNat < end_.toNat := by
                                rw [← hend_eq_raw]; assumption
                              have hq_lt_cap : q.toNat < h.wcap.toNat :=
                                Nat.lt_of_lt_of_le hq_lt hend_le
                              have hws_i_len : vs_i.watch_stk.length = h.wcap.toNat := by
                                rw [hws_i]; exact hws_len'
                              have hte_i_cv := BbTrailInv.te_le_cur_vars hinv_i.trail_inv
                              have hvals_i_len : vs_i.values.length = 2 * h.max_vars.toNat :=
                                hinv_i.arrs_ok .values (by decide)
                              have hlvl_i_len : vs_i.level.length = h.max_vars.toNat :=
                                hinv_i.arrs_ok .level (by decide)
                              have hrsns_i_len : vs_i.reason.length = h.max_vars.toNat :=
                                hinv_i.arrs_ok .reason (by decide)
                              have htrl_i_len : vs_i.trail.length = h.max_vars.toNat :=
                                hinv_i.arrs_ok .trail (by decide)
                              have hqw_raw :
                                  (vs_i.watch_stk[q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                    2147483648#32) ≠ 0#32 := by
                                assumption
                              have hqw_bin :
                                  (vs_i.watch_stk[q.toNat]'(by rw [hws_i_len]; exact hq_lt_cap) &&&
                                    pwBinFlag) ≠ 0#32 := by
                                simpa [hq_idx, pwBinFlag] using hqw_raw
                              obtain ⟨_, hot_lt, hent, hslice'⟩ := BbWatchSliceOk.step_bin hslice_i
                                (Nat.sub_pos_of_lt hq_lt)
                                (by rw [← hws_i, List.getElem?_eq_getElem
                                      (by rw [hws_i_len]; exact hq_lt_cap)])
                                hqw_bin
                              let qw := vs_i.watch_stk[q.toNat]'(by
                                rw [hws_i_len]; exact hq_lt_cap)
                              let ot := qw &&& pwLitMask
                              have hq_mul : (q * 4#64).toNat / 4 = q.toNat := by bv_omega
                              have hq_lt_sum : q.toNat < off.toNat + sz.toNat := hend_nat ▸ hq_lt
                              refine wp_join_state0 (α := BitVec 64 × ArrVals)
                                (BbPropBinInv F_cur h vs prop_start.toNat saved0 max_lvl vals0
                                  lvl0 rsns0 trl0 hp prop st_cur lit wstk (bbExtInv hp ext0 ⋆ R))
                                ?_ ?_
                              · rintro _ ⟨te', vs'⟩ m' ⟨hplt', hlit', hinv', hws', hm'⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hL (q + 1#64, te', vs') m' (by bv_omega)
                                      ⟨by bv_omega, by bv_omega, hplt', hlit', hws',
                                       by rw [show (q + 1#64).toNat = q.toNat + 1 by bv_omega]
                                          exact hslice',
                                       hinv', hm'⟩
                              · intro Js hJs
                                have hot_eq_raw :
                                    (vs_i.watch_stk[(q * 4#64).toNat / 4]'(by
                                      rw [hq_mul, hws_i_len]; exact hq_lt_cap) &&&
                                      2147483647#32) = ot := by
                                  have hget : ∀ {xs : List (BitVec 32)} {i j : Nat}
                                      {hi : i < xs.length} {hj : j < xs.length},
                                      i = j → xs[i]'hi = xs[j]'hj := by
                                    rintro xs i j hi hj rfl; rfl
                                  dsimp only [ot, qw, pwLitMask]
                                  exact congrArg (· &&& 2147483647#32)
                                    (hget (xs := vs_i.watch_stk) (hi := by
                                      rw [hq_mul, hws_i_len]; exact hq_lt_cap)
                                      (hj := by rw [hws_i_len]; exact hq_lt_cap) hq_mul)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hot_eq_idx :
                                          (vs_i.watch_stk[q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                            rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32) = ot := by
                                        have hget : ∀ {xs : List (BitVec 32)} {i j : Nat}
                                            {hi : i < xs.length} {hj : j < xs.length},
                                            i = j → xs[i]'hi = xs[j]'hj := by
                                          rintro xs i j hi hj rfl; rfl
                                        dsimp only [ot, qw, pwLitMask]
                                        exact congrArg (· &&& 2147483647#32)
                                          (hget (xs := vs_i.watch_stk) (hi := by
                                            rw [hq_idx, hws_i_len]; exact hq_lt_cap)
                                            (hj := by rw [hws_i_len]; exact hq_lt_cap) hq_idx)
                                      have hot_idx_n :
                                          (vs_i.watch_stk[q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                            rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32).toNat = ot.toNat := by
                                        rw [hot_eq_idx]
                                      have hot_vals_len : ot.toNat < vs_i.values.length := by
                                        rw [hvals_i_len]
                                        exact Nat.lt_of_lt_of_le hot_lt (by omega)
                                      have hov_neg :
                                          (BitVec.signExtend 32
                                            (vs_i.values[ot.toNat]?.getD 0#8)).slt 0#32 = true := by
                                        have hraw :
                                            (BitVec.signExtend 32 (vs_i.values[(vs_i.watch_stk[
                                              q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                              2147483647#32).toNat]'(by
                                                rw [hot_idx_n]; exact hot_vals_len))).slt 0#32 =
                                              true := by
                                          assumption
                                        have hget8 : ∀ {xs : List (BitVec 8)} {i j : Nat}
                                            {hi : i < xs.length} {hj : j < xs.length},
                                            i = j → xs[i]'hi = xs[j]'hj := by
                                          rintro xs i j hi hj rfl; rfl
                                        rw [hget8 (xs := vs_i.values)
                                          (hi := by rw [hot_idx_n]; exact hot_vals_len)
                                          (hj := hot_vals_len) hot_idx_n] at hraw
                                        rw [List.getElem?_eq_getElem hot_vals_len,
                                          Option.getD_some]
                                        exact hraw
                                      have hnl_raw :
                                          BitVec.setWidth 64
                                            (vs_cur.trail[(prop * 4#64).toNat / 4]'(
                                              by rw [hprop_mul]; omega) ^^^ 1#32) =
                                            BitVec.setWidth 64 not_lit := rfl
                                      have hot_w_raw :
                                          BitVec.setWidth 64 (vs_i.watch_stk[
                                            (q * 4#64).toNat / 4]'(by
                                              rw [hq_mul, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32) = BitVec.setWidth 64 ot := by
                                        rw [hot_eq_raw]
                                      have hhdr_confl :
                                          ((((h.set_trail_end te_i).set_search_ticks
                                            st_cur).set_confl_lit0 (BitVec.setWidth 64
                                            not_lit)).set_confl_lit1 (BitVec.setWidth 64
                                            ot)).set_ant_sz ticks =
                                          ((((h.set_trail_end te_i).set_confl_lit0
                                            (BitVec.setWidth 64 not_lit)).set_confl_lit1
                                            (BitVec.setWidth 64 ot)).set_ant_sz
                                            ticks).set_search_ticks st_cur := by
                                        cases h; rfl
                                      refine bb_prop_finish_q (F_cur := F_cur) (h := h) (vs := vs)
                                        (prop_start := prop_start.toNat) (saved0 := saved0)
                                        (max_lvl := max_lvl) (vals0 := vals0) (lvl0 := lvl0)
                                        (rsns0 := rsns0) (trl0 := trl0) (hp := hp) (ext0 := ext0)
                                        (R := R) hQ (by cases h; rfl)
                                        (bb_prop_bin_confl (ticks := ticks) (st_cur := st_cur)
                                          hpre hprop_ge hprop_lt_i hlit_i rfl
                                          hnl_lt hot_lt hent hinv_i hov_neg) ?_
                                      rw [arrSet_bbProp, ← hhdr_confl, ← hnl_raw, ← hot_w_raw]
                                      framecalc
                                  · ftactic =>
                                      have hot_eq_idx :
                                          (vs_i.watch_stk[q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                            rw [hq_idx, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32) = ot := by
                                        have hget : ∀ {xs : List (BitVec 32)} {i j : Nat}
                                            {hi : i < xs.length} {hj : j < xs.length},
                                            i = j → xs[i]'hi = xs[j]'hj := by
                                          rintro xs i j hi hj rfl; rfl
                                        dsimp only [ot, qw, pwLitMask]
                                        exact congrArg (· &&& 2147483647#32)
                                          (hget (xs := vs_i.watch_stk) (hi := by
                                            rw [hq_idx, hws_i_len]; exact hq_lt_cap)
                                            (hj := by rw [hws_i_len]; exact hq_lt_cap) hq_idx)
                                      have hot_vals_len : ot.toNat < vs_i.values.length := by
                                        rw [hvals_i_len]
                                        exact Nat.lt_of_lt_of_le hot_lt (by omega)
                                      have hot_n :
                                          (vs_i.watch_stk[(q * 4#64).toNat / 4]'(by
                                            rw [hq_mul, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32).toNat = ot.toNat := by
                                        rw [hot_eq_raw]
                                      have hov_raw_eq :
                                          vs_i.values[(vs_i.watch_stk[(q * 4#64).toNat / 4]'(by
                                            rw [hq_mul, hws_i_len]; exact hq_lt_cap) &&&
                                            2147483647#32).toNat]'(by
                                              rw [hot_n]; exact hot_vals_len) =
                                            vs_i.values[ot.toNat]?.getD 0#8 := by
                                        have hget8 : ∀ {xs : List (BitVec 8)} {i j : Nat}
                                            {hi : i < xs.length} {hj : j < xs.length},
                                            i = j → xs[i]'hi = xs[j]'hj := by
                                          rintro xs i j hi hj rfl; rfl
                                        rw [hget8 (xs := vs_i.values) (hi := by
                                            rw [hot_n]; exact hot_vals_len)
                                          (hj := hot_vals_len) hot_n,
                                          List.getElem?_eq_getElem hot_vals_len,
                                          Option.getD_some]
                                      exact bb_prop_bin_push_grp hpre hJs hprop_ge hprop_lt_i
                                        hlit_i rfl hot_lt hent hws_i hinv_i hmi
                                        hot_eq_raw rfl hov_raw_eq
                                  · ftactic =>
                                      exact hJs (te_i, vs_i) mi
                                        ⟨hprop_lt_i, hlit_i, hinv_i, hws_i, hmi⟩
                          · ftactic =>
                              exact hB (q, te_i, vs_i) mi ⟨hprop_lt_i, hinv_i, hmi⟩
                      · intro _ _ _ hL
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have h0 :
                                ((BitVec.setWidth 64 not_lit) <<< 1#64 * 4#64).toNat / 4 =
                                  2 * not_lit.toNat := by grind
                            have hnl_wv : 2 * not_lit.toNat < vs_cur.watch_vec.length := by omega
                            dsimp only [not_lit, lit] at h0 hnl_wv
                            have hget : ∀ {xs : List (BitVec 32)} {i j : Nat} {hi : i < xs.length}
                                {hj : j < xs.length}, i = j → xs[i]'hi = xs[j]'hj := by
                              rintro xs i j hi hj rfl; rfl
                            have hoff_eq_raw :
                                BitVec.setWidth 64 (vs_cur.watch_vec[(BitVec.setWidth 64 (
                                  vs_cur.trail[(prop * 4#64).toNat / 4]'(by
                                    rw [hprop_mul]; omega) ^^^ 1#32) <<< 1#64 * 4#64).toNat / 4]'(
                                  by rw [h0]; exact hnl_wv)) = off := by
                              simp only [off, wvec]
                              exact congrArg (BitVec.setWidth 64)
                                (hget (xs := vs_cur.watch_vec) (hi := by rw [h0]; exact hnl_wv)
                                  (hj := by omega) h0)
                            have hgoal := hL (off, te_cur, vs_cur) m1
                              ⟨Nat.le_refl _, by rw [hend_nat]; omega, hprop_lt, hlit_eq, rfl,
                               hslice0, hinv, by framecalc⟩
                            exact hoff_eq_raw.symm ▸ hgoal
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hsc :
                      ((((h.set_trail_end te_cur).set_confl_lit0 h.confl_lit0).set_confl_lit1
                        h.confl_lit1).set_ant_sz ticks).set_search_ticks st_cur =
                        ((h.set_trail_end te_cur).set_search_ticks st_cur).set_ant_sz ticks := by
                    cases h; rfl
                  refine bb_prop_finish_q (F_cur := F_cur) (h := h) (vs := vs)
                    (prop_start := prop_start.toNat) (saved0 := saved0) (max_lvl := max_lvl)
                    (vals0 := vals0) (lvl0 := lvl0) (rsns0 := rsns0) (trl0 := trl0)
                    (hp := hp) (ext0 := ext0) (R := R) hQ (by cases h; rfl)
                    (bb_prop_loopInv_to_post (c0 := h.confl_lit0) (c1 := h.confl_lit1)
                      (asz := ticks) (st_cur := st_cur) hpre hinv (fun hc => by cases hc)) ?_
                  rw [arrSet_bbProp, hsc]
                  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
