/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitPost
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitBfs
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

/-!
# Soundness Proof for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.kissat_transitive_reduce_literal`)

Proves `kissat_transitive_reduce_literal_wp_ctx` (`TransLitCtxOk Ctx` ->
`transitiveReduceLiteralCtxSpec Ctx`) and `kissat_transitive_reduce_literal_wp` (`EmpCtx` ->
`Spec.Transitive.transitiveReduceLiteralSpec`) for
`Src.Transitive.kissat_transitive_reduce_literal_body` via fused `O(1)` `FC.Head` steppers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr`, `ArrVals` & `LitMem` Micro-Kit -/

section Kit

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) :
    (if c then t else e) = t := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬c) :
    (if c then t else e) = e := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem tl_mul4 (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem tl_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [tr_bv32_setWidth64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

private theorem tl_addr32 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; rw [tl_mul4, hn]; rfl

private theorem tl_shr1_u32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem tl_sub1_u64 {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem tl_shl1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx : 2 * (x.setWidth 64).toNat < 2 ^ 64 := by
    rw [tr_bv32_setWidth64]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide)
  rw [tr_bv64_shl1 hx, tr_bv32_setWidth64]

private theorem tl_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have h1 : (x.setWidth 64 <<< (1 : Nat)).toNat + 1 < 2 ^ 64 := by
    rw [tl_shl1_u32]
    exact Nat.lt_trans
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide)
  rw [tr_bv64_add1 h1, tl_shl1_u32]

private theorem tl_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n :=
  have hd : (l ^^^ 1) / 2 < n := tr_xor1_div2 l ▸ Nat.div_lt_of_lt_mul hl
  have h1 : 2 * ((l ^^^ 1) / 2 + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hd
  have h2 : l ^^^ 1 < 2 * ((l ^^^ 1) / 2) + 2 :=
    @Eq.subst Nat (fun x => x < 2 * ((l ^^^ 1) / 2) + 2) _ _ (Nat.div_add_mod (l ^^^ 1) 2)
      (Nat.add_lt_add_left (Nat.mod_lt (l ^^^ 1) (by decide : 0 < 2)) _)
  Nat.lt_of_lt_of_le h2 (Nat.mul_succ 2 _ ▸ h1)

private theorem tl_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b :=
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)

private theorem tl_sub_succ {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)

private theorem tl_sub_add2 {n k : Nat} (h : k < n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right (by decide : 0 < 2))

private theorem tl_sub1_sub_lt {s t : Nat} (h : s < t) : (t - 1) - s < t - s :=
  Nat.sub_lt_sub_right (Nat.le_sub_one_of_lt h)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) Nat.zero_lt_one)

private theorem tl_bv64_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem tl_bv32_xor1_eq (x : BitVec 32) :
    x ^^^ 1#32 = BitVec.ofNat 32 (x.toNat ^^^ 1) :=
  (tr_bv32_xor1 x ▸ tr_bv32_ofNat_toNat (x ^^^ 1#32)).symm

private theorem arrVals_set_idem (vs : ArrVals) (a : ArrayFieldTag)
    (xs ys : List (Val a.elemTy)) : (vs.set a xs).set a ys = vs.set a ys := by
  apply ArrVals.ext; intro b
  by_cases h : b = a
  · subst h; exact (ArrVals.get_set_self _ _ _).trans (ArrVals.get_set_self _ _ _).symm
  · exact ((ArrVals.get_set_ne _ h _).trans (ArrVals.get_set_ne _ h _)).trans
      (ArrVals.get_set_ne _ h _).symm

private theorem arrVals_set_del_comm (vs : ArrVals)
    (wvec' wstk' fl' wstk'' : List (BitVec 32)) :
    (((vs.set .watch_vec wvec').set .watch_stk wstk').set .flags fl').set .watch_stk wstk'' =
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .watch_stk wstk'').set .flags fl' := by
  apply ArrVals.ext; intro a
  by_cases h1 : a = .watch_stk
  · subst h1
    exact (ArrVals.get_set_self _ .watch_stk _).trans
      ((ArrVals.get_set_ne _ (by decide) _).trans (ArrVals.get_set_self _ .watch_stk _)).symm
  · by_cases h2 : a = .flags
    · subst h2
      exact ((ArrVals.get_set_ne _ h1 _).trans (ArrVals.get_set_self _ .flags _)).trans
        (ArrVals.get_set_self _ .flags _).symm
    · exact ((ArrVals.get_set_ne _ h1 _).trans (ArrVals.get_set_ne _ h2 _)).trans
        ((ArrVals.get_set_ne _ h2 _).trans (ArrVals.get_set_ne _ h1 _)).symm

private theorem transLitHdrStep_ant_sz (h : FullHdr) (as' : BitVec 64) :
    TransLitHdrStep h (h.set_ant_sz as') := rfl

private theorem tl_addTicks_cfg (h : FullHdr) (t : BitVec 64) :
    h.CfgEq (Spec.Tiers.addTicksHdr h t) := by
  unfold Spec.Tiers.addTicksHdr
  by_cases hp : h.probing ≠ 0#64
  · rw [ite_pos' hp]
  · rw [ite_neg' hp]; rfl

private theorem tl_addTicks_ant_sz (h : FullHdr) (t : BitVec 64) :
    (Spec.Tiers.addTicksHdr h t).ant_sz = h.ant_sz := by
  unfold Spec.Tiers.addTicksHdr
  by_cases hp : h.probing ≠ 0#64
  · rw [ite_pos' hp]
  · rw [ite_neg' hp]; rfl

private theorem tl_addTicks_trail_end (h : FullHdr) (t : BitVec 64) :
    (Spec.Tiers.addTicksHdr h t).trail_end = h.trail_end := by
  unfold Spec.Tiers.addTicksHdr
  by_cases hp : h.probing ≠ 0#64
  · rw [ite_pos' hp]
  · rw [ite_neg' hp]; rfl

private theorem tl_addTicks_cur_vars (h : FullHdr) (t : BitVec 64) :
    (Spec.Tiers.addTicksHdr h t).cur_vars = h.cur_vars := by
  unfold Spec.Tiers.addTicksHdr
  by_cases hp : h.probing ≠ 0#64
  · rw [ite_pos' hp]
  · rw [ite_neg' hp]; rfl

private theorem tl_addTicks_set_te_ant {h_l h_c : FullHdr}
    (heq : h_c = h_l.set_trail_end h_c.trail_end) (ticks as' : BitVec 64) :
    (Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as' =
      ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').set_trail_end h_c.trail_end := by
  have hpr : h_c.probing = h_l.probing := by rw [heq]; rfl
  have hst : h_c.search_ticks = h_l.search_ticks := by rw [heq]; rfl
  unfold Spec.Tiers.addTicksHdr
  rw [hpr]
  by_cases hp : h_l.probing ≠ 0#64
  · rw [ite_pos' hp, ite_pos' hp, heq]; rfl
  · rw [ite_neg' hp, ite_neg' hp, hst, heq]; rfl

private theorem tr_unroll_done_arrVals_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved : Nat}
    (ho_len : ArrLensOk h_pre transLitArrs vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hte : h.trail_end = h_pre.trail_end) :
    vs = vs_pre.set .trail vs.trail := by
  have hcv : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hle : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv ▸ hmv ▸ hu.bounds.cur_vars_le
  have hvl1 : vs.values.length = 2 * h_pre.max_vars.toNat := hmv ▸ hu.lens .values (by decide)
  have hvl2 : vs_pre.values.length = 2 * h_pre.max_vars.toNat := ho_len .values (by decide)
  have hvals_eq : vs.values = vs_pre.values := List.ext_getElem? fun l => by
    by_cases hl : l < 2 * h_pre.cur_vars.toNat
    · have hl_mx : l < 2 * h_pre.max_vars.toNat :=
        Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hle)
      have hgd : vs.values[l]?.getD 0#8 = vs_pre.values[l]?.getD 0#8 := by
        by_cases h0v : vs_pre.values[l]?.getD 0#8 = 0#8
        · rw [h0v]; exact Classical.byContradiction fun hnz => by
            obtain ⟨i, hi1, hi2, _⟩ := hu.vals_only_trl l hl h0v hnz
            have hse : h.trail_end.toNat = saved := by rw [hte, hu.saved_eq]
            exact Nat.not_lt_of_ge (hse.symm ▸ hi1) hi2
        · exact hu.vals_pres l hl h0v
      rw [List.getElem?_eq_getElem (hvl1.symm ▸ hl_mx),
        List.getElem?_eq_getElem (hvl2.symm ▸ hl_mx)] at hgd ⊢
      exact congrArg some hgd
    · exact hu.vals_hi_pres l (Nat.le_of_not_lt hl)
  apply ArrVals.ext; intro a
  by_cases ha_tr : a = .trail
  · subst ha_tr; rfl
  · rw [ArrVals.get_set_ne vs_pre ha_tr vs.trail]
    by_cases ha_va : a = .values
    · subst ha_va; exact hvals_eq
    · exact hu.arrs_eq a ha_va ha_tr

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
  have hte_pos : 0 < h_r.trail_end.toNat := Nat.lt_of_le_of_lt (Nat.zero_le saved) hgt
  have hte1 : (h_r.trail_end - 1#64).toNat = h_r.trail_end.toNat - 1 := tl_sub1_u64 hte_pos
  obtain ⟨ul, hget, hult, hu'⟩ := hu.unroll_step hw0 hpre_vals hpre_cv hb_pre hgt
  have hcv : h_r.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv : h_r.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv ▸ hmv ▸ hu.bounds.cur_vars_le
  have htrl_l : vs_r.trail.length = h_pre.max_vars.toNat := hmv ▸ hu.lens .trail (by decide)
  have hval_l : vs_r.values.length = 2 * h_pre.max_vars.toNat := hmv ▸ hu.lens .values (by decide)
  have hidx : (h_r.trail_end - 1#64).toNat < vs_r.trail.length := by
    rw [hte1, htrl_l, ← hmv]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hte_pos Nat.zero_lt_one)
      (Nat.le_trans hu.bounds.trail_end_le hu.bounds.cur_vars_le)
  have hul_eq : vs_r.trail[(h_r.trail_end - 1#64).toNat]'hidx = ul :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans (by rw [hte1]; exact hget))
  have hnot_lt : (ul ^^^ 1#32).toNat < 2 * h_pre.cur_vars.toNat := by
    rw [tr_bv32_xor1]; exact tl_xor1_lt hult
  refine ⟨hidx,
    by rw [hul_eq, hval_l]; exact Nat.lt_of_lt_of_le hult (Nat.mul_le_mul_left 2 hmx),
    by rw [hul_eq, hval_l]; exact Nat.lt_of_lt_of_le hnot_lt (Nat.mul_le_mul_left 2 hmx),
    hte1, ?_⟩
  rw [hul_eq]; exact hu'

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
        dst (watchOff vs_u.watch_vec dst) (watchSize vs_u.watch_vec dst) →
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
  exact h1.with_flags hfl_len

private theorem transUnrollInv_addTicks_ant_sz {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_l h_c : FullHdr} {vs0 vs_l vs_c : ArrVals} {src saved : Nat}
    (ticks as' : BitVec 64)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src saved h_c vs_c) :
    TransUnrollInv F0 F_cur h0 vs0
      ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as') vs_l src saved
      ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') vs_c :=
  have h_tick_eq := tl_addTicks_set_te_ant hu.hdr_eq ticks as'
  have h_cfg_c : h_c.CfgEq ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') :=
    tl_addTicks_cfg h_c ticks
  have h_l_te : ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').trail_end = h_l.trail_end :=
    tl_addTicks_trail_end h_l ticks
  have h_c_te : ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as').trail_end = h_c.trail_end :=
    tl_addTicks_trail_end h_c ticks
  have h_l_cv : ((Spec.Tiers.addTicksHdr h_l ticks).set_ant_sz as').cur_vars = h_l.cur_vars :=
    tl_addTicks_cur_vars h_l ticks
  have hb_u : DenseHdrBounds ((Spec.Tiers.addTicksHdr h_c ticks).set_ant_sz as') :=
    denseHdrBounds_of_transLitHdrStep
      (transLitHdrStep_trans (transLitHdrStep_addTicksHdr h_c ticks)
        (transLitHdrStep_ant_sz _ as')) hu.bounds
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

private theorem tl_elim_ex2 {α₁ α₂ : Sort _} {P : α₁ → α₂ → Prop} {G : Prop}
    (h : ∃ a b, P a b) (k : ∀ a b, P a b → G) : G := by
  obtain ⟨a, b, hp⟩ := h; exact k a b hp

private theorem tl_elim_ex4 {α₁ α₂ α₃ α₄ : Sort _} {P : α₁ → α₂ → α₃ → α₄ → Prop} {G : Prop}
    (h : ∃ a b c d, P a b c d) (k : ∀ a b c d, P a b c d → G) : G := by
  obtain ⟨a, b, c, d, hp⟩ := h; exact k a b c d hp

private theorem tl_while_break_3 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {outerBody : Tup Cont [[.bool, i64, i64]] →
      Tup Val [.bool, i64, i64] → Expr Val Cont [.bool]}
    {innerBody : Tup Cont [[.bool, i64, i64]] → Tup Cont [[.bool, i64, i64]] →
      Tup Val [.bool, i64, i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[.bool, i64, i64]] → Tup Cont [[.bool, i64, i64]] → Expr Val Cont [.bool]}
    (BrkPost : Bool → Nat → Val i64 → Mem 64 → Prop)
    (μ : Bool → Nat → Val i64 → Nat)
    (Inv : Bool → Nat → Val i64 → Mem 64 → Prop)
    (hBrk : ∀ B f r p m', BrkPost f r p m' →
      wp Γ Q X (outerBody (B, ()) (f, BitVec.ofNat 64 r, p, ())) m')
    (hLp : ∀ B L f r p m',
      (∀ f' r' p' m'', BrkPost f' r' p' m'' → B (f', BitVec.ofNat 64 r', p', ()) m'') →
      (∀ f' r' p' m'', μ f' r' p' < μ f r p → Inv f' r' p' m'' →
        L (f', BitVec.ofNat 64 r', p', ()) m'') →
      Inv f r p m' → wp Γ Q X (innerBody (B, ()) (L, ()) (f, BitVec.ofNat 64 r, p, ())) m')
    (hEntry : ∀ B L,
      (∀ f r p m', BrkPost f r p m' → B (f, BitVec.ofNat 64 r, p, ()) m') →
      (∀ f r p m', Inv f r p m' → L (f, BitVec.ofNat 64 r, p, ()) m') →
      wp Γ Q X (entry (B, ()) (L, ())) m) :
    wp Γ Q X (.group (fun oJs => Blocks.cons (outerBody oJs) Blocks.nil)
      fun oJs => .group (fun iJs => Blocks.cons (innerBody oJs iJs) Blocks.nil)
        fun iJs => entry oJs iJs) m :=
  wp_while_break_state (brkTs := [.bool, i64, i64]) (lpTs := [.bool, i64, i64])
    (α := Bool × Nat × Val i64) (β := Bool × Nat × Val i64)
    (fun s => (s.1, BitVec.ofNat 64 s.2.1, s.2.2, ()))
    (fun s mb => BrkPost s.1 s.2.1 s.2.2 mb)
    (fun s => (s.1, BitVec.ofNat 64 s.2.1, s.2.2, ()))
    (fun s => μ s.1 s.2.1 s.2.2)
    (fun s ml => Inv s.1 s.2.1 s.2.2 ml)
    (fun B s mb h => hBrk B s.1 s.2.1 s.2.2 mb h)
    (fun B L s ml hb hl hi =>
      hLp B L s.1 s.2.1 s.2.2 ml (fun f' r' p' m'' h => hb (f', r', p') m'' h)
        (fun f' r' p' m'' hlt h => hl (f', r', p') m'' hlt h) hi)
    (fun B L hb hl => hEntry B L (fun f r p m' h => hb (f, r, p) m' h)
      (fun f r p m' h => hl (f, r, p) m' h))

private theorem tl_while_4 {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[.bool, i64, i64, .bool]] →
      Tup Val [.bool, i64, i64, .bool] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[.bool, i64, i64, .bool]] → Expr Val Cont [.bool]}
    (μ : Bool → BitVec 64 → BitVec 64 → Bool → Nat)
    (Inv : Bool → BitVec 64 → BitVec 64 → Bool → Mem 64 → Prop)
    (hEntry : ∀ J,
      (∀ fb tb qhb hb m', Inv fb tb qhb hb m' → J (fb, tb, qhb, hb, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hBody : ∀ J fb tb qhb hb m', Inv fb tb qhb hb m' →
      (∀ fb' tb' qhb' hb' m'', μ fb' tb' qhb' hb' < μ fb tb qhb hb →
        Inv fb' tb' qhb' hb' m'' → J (fb', tb', qhb', hb', ()) m'') →
      wp Γ Q X (body (J, ()) (fb, tb, qhb, hb, ())) m') :
    wp Γ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) fun Js => entry Js) m :=
  wp_while_state (ts := [.bool, i64, i64, .bool])
    (α := Bool × BitVec 64 × BitVec 64 × Bool)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s => μ s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s mb => Inv s.1 s.2.1 s.2.2.1 s.2.2.2 mb)
    (fun J hJ => hEntry J fun fb tb qhb hb m' h => hJ (fb, tb, qhb, hb) m' h)
    (fun J s mb hi ih => hBody J s.1 s.2.1 s.2.2.1 s.2.2.2 mb hi
      fun fb' tb' qhb' hb' m'' hlt h => ih (fb', tb', qhb', hb') m'' hlt h)

private theorem tl_eq2_subst {a1 a2 b1 b2 : BitVec 64} {P : BitVec 64 → BitVec 64 → Prop}
    (h1 : a1 = a2) (h2 : b1 = b2) (hp : P a1 b1) : P a2 b2 := by
  subst h1; subst h2; exact hp

private theorem tl_eq4_subst {a1 a2 b1 b2 c1 c2 d1 d2 : BitVec 64}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    (h1 : a1 = a2) (h2 : b1 = b2) (h3 : c1 = c2) (h4 : d1 = d2) (hp : P a1 b1 c1 d1) :
    P a2 b2 c2 d2 := by
  subst h1; subst h2; subst h3; subst h4; exact hp

/-! ### `O(1)` Separation & `LitMem` Accessors -/

private theorem tl_arrSet_swap_ext {H E A C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ C ⋆ (E ⋆ R)) m) : (H ⋆ E ⋆ A ⋆ C ⋆ R) m := by
  rw [← sep_assoc (H ⋆ A ⋆ C) E R, sep_comm (H ⋆ A ⋆ C) E, ← sep_assoc E (H ⋆ A) C,
    ← sep_assoc E H A, sep_comm E H] at h
  exact h

private theorem tl_arrSet_unswap_ext {H E A C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ E ⋆ A ⋆ C ⋆ R) m) : (H ⋆ A ⋆ C ⋆ (E ⋆ R)) m := by
  rw [sep_comm H E, sep_assoc E H A, sep_assoc E (H ⋆ A) C,
    sep_comm E (H ⋆ A ⋆ C), sep_assoc (H ⋆ A ⋆ C) E R] at h
  exact h

private theorem litMem_folded_to_arrSet {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}
    (hm : LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m :=
  tl_arrSet_swap_ext (litMem_eq_arrSet hp h vs R_ctx _ ▸ hm)

private theorem arrSet_to_litMem {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) m) :
    LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) m :=
  (litMem_eq_arrSet hp h vs R_ctx _).symm ▸ tl_arrSet_unswap_ext hm

private theorem tl_lit_to_ticks {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}
    (hm : LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ (ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R)) m := by
  have h1 := litMem_folded_to_arrSet hm
  rw [sep_assoc (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs) R_ctx R,
    sep_assoc (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) (ArrSet h transLitArrs vs) (R_ctx ⋆ R),
    ← sep_assoc (ArrSet h transLitArrs vs) R_ctx R] at h1
  exact h1

private theorem tl_ticks_to_lit {hp : BitVec 64} {h h' : FullHdr} {ext' : List (BitVec 64)}
    {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      (ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R)) m) :
    LitMem hp h' vs R_ctx (array64 (hp - 2304#64) ext' ⋆ R) m := by
  rw [ArrSet.congr_hdr hcfg] at hm
  rw [sep_assoc (ArrSet h' transLitArrs vs) R_ctx R,
    ← sep_assoc (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext') (ArrSet h' transLitArrs vs)
      (R_ctx ⋆ R),
    ← sep_assoc (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' transLitArrs vs)
      R_ctx R] at hm
  exact arrSet_to_litMem hm

private theorem tl_emp_ins {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    (A ⋆ emp ⋆ B) m := by rw [sep_emp]; exact h

private theorem tl_emp_del {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ emp ⋆ B) m) :
    (A ⋆ B) m := by rw [sep_emp] at h; exact h

private theorem tl_load_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v := by
  obtain ⟨_, hp, hm⟩ := sep_extract_eq2 h
  exact loadVal_frame hm (hl hp)

private theorem tl_load_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  tl_load_l h fun h => tl_load_l h fun h => tl_load_l h hl

private theorem tl_store_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) := by
  obtain ⟨_, hp, hm⟩ := sep_extract_eq2 h
  have h1 := hs hp
  exact ⟨storeOk_frame hm h1.1, sep_eq_subst h1.2 (storeMem_frame hm h1.1 v)⟩

private theorem tl_store_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  tl_store_l h fun h => tl_store_l h fun h => tl_store_l h hs

private theorem tl_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)

private theorem tl_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hs := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hs.1, sep_comm (array a (xs.set i v)) P ▸ hs.2⟩

private theorem tl_load_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit
  rw [hslice] at hsp
  have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1
  exact loadVal_cell64 hm1

private theorem tl_store_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : Eq (h.At hp) m1) :
    storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit
  rw [hslice] at hsp
  have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1
  have hs := store_cell64 v hm1
  refine ⟨hs.1, ?_⟩
  show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit]
  exact hs.2

private theorem tl_lit_hdr_congr {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {R_ctx R : Mem 64 → Prop} (hcfg : h'.CfgEq h) :
    (Eq (h'.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) =
      LitMem hp h' vs R_ctx R := by
  unfold LitMem
  rw [show h.values = h'.values from congrArg FullHdrCfg.values hcfg,
    show h.flags = h'.flags from congrArg FullHdrCfg.flags hcfg,
    show h.trail = h'.trail from congrArg FullHdrCfg.trail hcfg,
    show h.watch_vec = h'.watch_vec from congrArg FullHdrCfg.watch_vec hcfg,
    show h.watch_stk = h'.watch_stk from congrArg FullHdrCfg.watch_stk hcfg,
    ArrSet.congr_hdr hcfg]

/-! ## 1. Fused `O(1)` Abstract-Continuation Head-Step Kit over `LitMem` -/

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h h' : FullHdr}
  {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}

private theorem tl_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk

private theorem tl_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem tl_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem tl_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem tl_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem tl_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem tl_lit_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : LitMem hp h vs R_ctx R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val,
    tl_load_l3 hm fun h1 => tl_load_l3 h1 fun h2 => tl_load_l h2 fun h3 =>
      tl_load_l h3 fun hh => tl_load_hdr_cell hoff hslice hh, hk⟩

private theorem tl_lit_st_hdr {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hcfg : h'.CfgEq h) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h' vs R_ctx R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add rfl rfl (
    have hs := tl_store_l3 (v := v.val) hm fun h1 => tl_store_l3 h1 fun h2 =>
      tl_store_l h2 fun h3 => tl_store_l h3 fun hh => tl_store_hdr_cell hoff hslice hupd hh
    ⟨hs.1, hk _ (tl_lit_hdr_congr hcfg ▸ hs.2)⟩)

private theorem tl_ld32 {base idx : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    head_wp_load (addr := base + idx * 4#64) rfl ((tl_addr32 base idx hn).symm ▸ hl) hk

private theorem tl_lit_jnz_val_ne0 {base : BitVec 64} {lit : BitVec 32}
    {eNZ eZ : Expr Val Cont [.bool]} (hbase : base = h.values) (hlt : lit.toNat < vs.values.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hNZ : (vs.values[lit.toNat]'hlt).signExtend 32 ≠ 0#32 → wp Γ Q X eNZ m)
    (hZ : (vs.values[lit.toNat]'hlt).signExtend 32 = 0#32 → wp Γ Q X eZ m) :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i8 (.var p2.1) fun ld =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p3 =>
      .let_ (Op.mk (.sext 8 32) (.var ld, ())) fun p4 =>
      .let_ (Op.mk (.sext 8 32) (.var p3.1, ())) fun p5 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p4.1, .var p5.1, ())) fun c =>
      .jnz (.var c.1) eNZ eZ) m := by
  subst hbase
  have hld : loadVal m i8 (h.values + lit.setWidth 64) = some (vs.values[lit.toNat]'hlt) := by
    rw [tl_addr8]
    exact tl_load_l3 hm fun h1 => tl_load_l3 h1 fun h2 => tl_load_l h2 fun h3 =>
      tl_arr_r (by decide) hlt h3
  exact head_wp_zext (va := lit) rfl (by decide) <|
    head_wp_add (va := h.values) (vb := lit.setWidth 64) rfl rfl <|
    head_wp_load (addr := h.values + lit.setWidth 64) rfl hld <|
    head_wp_trunc (va := 0#32) rfl (by decide) <|
    head_wp_sext (va := vs.values[lit.toNat]'hlt) rfl (by decide) <|
    head_wp_sext (va := 0#8) rfl (by decide) <|
    head_wp_cmp_ne (va := (vs.values[lit.toNat]'hlt).signExtend 32) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun ht => hNZ (bne_iff_ne.mp ht)) (fun hf => hZ (bne_eq_false_iff_eq.mp hf))

private theorem tl_lit_st_vals_raw {base : BitVec 64} {lit : BitVec 32} {v : BitVec 8}
    {k : Expr Val Cont [.bool]} (hbase : base = h.values) (hlt : lit.toNat < vs.values.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .values (vs.values.set lit.toNat v)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (.var v) (.var (base + lit.setWidth 64)) k) m := by
  subst hbase
  have hst := tl_store_l3 (t := i8) (a := h.values + BitVec.ofNat 64 (i8.bytes * lit.toNat))
    (v := v) hm fun h1 => tl_store_l3 h1 fun h2 => tl_store_l h2 fun h3 =>
      tl_st_r v (by decide) hlt h3
  rw [← tl_addr8] at hst
  refine ⟨hst.1, hk _ ?_⟩
  unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .values)
    (by decide) (vs.values.set lit.toNat v)]
  exact hst.2

private theorem tl_lit_st_vals_trunc {base : BitVec 64} {lit : BitVec 32} {v32 : BitVec 32}
    {k : Expr Val Cont [.bool]} (hbase : base = h.values) (hlt : lit.toNat < vs.values.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .values (vs.values.set lit.toNat (v32.setWidth 8))) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.trunc 32 8) (.imm v32, ())) fun p3 =>
      .store (.var p3.1) (.var p2.1) k) m :=
  head_wp_zext (va := lit) rfl (by decide) <|
    head_wp_add (va := base) (vb := lit.setWidth 64) rfl rfl <|
    head_wp_trunc (va := v32) rfl (by decide) <|
    tl_lit_st_vals_raw hbase hlt hm hk

private theorem tl_lit_st_vals_neg1 {base : BitVec 64} {lit : BitVec 32}
    {k : Expr Val Cont [.bool]} (hbase : base = h.values) (hlt : lit.toNat < vs.values.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .values (vs.values.set lit.toNat 0xFF#8)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.neg i32) (.imm 1#32, ())) fun p3 =>
      .let_ (Op.mk (.trunc 32 8) (.var p3.1, ())) fun p4 =>
      .store (.var p4.1) (.var p2.1) k) m :=
  head_wp_zext (va := lit) rfl (by decide) <|
    head_wp_add (va := base) (vb := lit.setWidth 64) rfl rfl <|
    head_wp_neg (va := 1#32) rfl <|
    head_wp_trunc (va := -1#32) rfl (by decide) <| tl_lit_st_vals_raw hbase hlt hm hk

private theorem tl_lit_or_flag16 {lit : BitVec 32} {k : Expr Val Cont [.bool]}
    (hlt : lit.toNat / 2 < vs.flags.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h
      (vs.set .flags (vs.flags.set (lit.toNat / 2) ((vs.flags[lit.toNat / 2]'hlt) ||| 16#32)))
      R_ctx R m' → wp Γ Q X k m') :
    wp Γ Q X (
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1#32, ())) fun a1 =>
      .let_ (Op.mk (.zext 32 64) (.var a1.1, ())) fun a2 =>
      .let_ (Op.mk (.mul i64) (.var a2.1, .imm 4#64, ())) fun a3 =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var a3.1, ())) fun a4 =>
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1#32, ())) fun b1 =>
      .let_ (Op.mk (.zext 32 64) (.var b1.1, ())) fun b2 =>
      .let_ (Op.mk (.mul i64) (.var b2.1, .imm 4#64, ())) fun b3 =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var b3.1, ())) fun b4 =>
      .load i32 (.var b4.1) fun fv =>
      .let_ (Op.mk (.or i32) (.var fv, .imm 16#32, ())) fun fv1 =>
      .store (.var fv1.1) (.var a4.1) k) m := by
  have hn : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 :=
    (tr_bv32_setWidth64 _).trans (tl_shr1_u32 lit)
  have ha := tl_addr32 h.flags ((lit >>> (1 : Nat)).setWidth 64) hn
  let addr := h.flags + (lit >>> (1 : Nat)).setWidth 64 * 4#64
  let v' := (vs.flags[lit.toNat / 2]'hlt) ||| 16#32
  have hld : loadVal m i32 addr = some (vs.flags[lit.toNat / 2]'hlt) := by
    change loadVal m i32 (h.flags + (lit >>> (1 : Nat)).setWidth 64 * 4#64) = _
    rw [ha]
    exact tl_load_l3 hm fun h1 => tl_load_l3 h1 fun h2 => tl_arr_r (by decide) hlt h2
  refine head_wp_lshr_imm (va := lit) (c := 1) rfl rfl <|
    head_wp_zext (va := lit >>> (1 : Nat)) rfl (by decide) <|
    head_wp_mul (va := (lit >>> (1 : Nat)).setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.flags) (vb := (lit >>> (1 : Nat)).setWidth 64 * 4#64) rfl rfl <|
    head_wp_lshr_imm (va := lit) (c := 1) rfl rfl <|
    head_wp_zext (va := lit >>> (1 : Nat)) rfl (by decide) <|
    head_wp_mul (va := (lit >>> (1 : Nat)).setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.flags) (vb := (lit >>> (1 : Nat)).setWidth 64 * 4#64) rfl rfl <|
    head_wp_load (addr := addr) rfl hld <|
    head_wp_or (va := vs.flags[lit.toNat / 2]'hlt) (vb := 16#32) rfl rfl ?_
  have hst := tl_store_l3 (t := i32) (a := h.flags + BitVec.ofNat 64 (i32.bytes * (lit.toNat / 2)))
    (v := v') hm fun h1 => tl_store_l3 h1 fun h2 => tl_st_r v' (by decide) hlt h2
  rw [← ha] at hst
  refine ⟨hst.1, hk _ ?_⟩
  unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .flags)
    (by decide) (vs.flags.set (lit.toNat / 2) v')]
  exact hst.2

private theorem tl_lit_st_trail {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hbase : base = h.trail) (hn : idx.toNat = n)
    (hlt : n < vs.trail.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .trail (vs.trail.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .store (t := i32) v (.var p.1) k)
      m := by
  subst hbase
  refine head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.trail) (vb := idx * 4#64) rfl rfl ?_
  have hst := tl_store_l3 (t := i32) (a := h.trail + BitVec.ofNat 64 (i32.bytes * n))
    (v := v.val) hm fun h1 => tl_store_l h1 fun h2 => tl_store_l h2 fun h3 =>
      tl_st_r v.val (by decide) hlt h3
  rw [← tl_addr32 h.trail idx hn] at hst
  refine ⟨hst.1, hk _ ?_⟩
  unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .trail)
    (by decide) (vs.trail.set n v.val)]
  exact hst.2

private theorem tl_lit_st_wstk {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hbase : base = h.watch_stk) (hn : idx.toNat = n)
    (hlt : n < vs.watch_stk.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .watch_stk (vs.watch_stk.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .store (t := i32) v (.var p.1) k)
      m := by
  subst hbase
  refine head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.watch_stk) (vb := idx * 4#64) rfl rfl ?_
  have hst := tl_store_l3 (t := i32) (a := h.watch_stk + BitVec.ofNat 64 (i32.bytes * n))
    (v := v.val) hm fun h1 => tl_st_r v.val (by decide) hlt h1
  rw [← tl_addr32 h.watch_stk idx hn] at hst
  refine ⟨hst.1, hk _ ?_⟩
  unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .watch_stk)
    (by decide) (vs.watch_stk.set n v.val)]
  exact hst.2

private theorem tl_add_ticks_ant_sz {ext : List (BitVec 64)} {ticks : BitVec 64}
    {k : Expr Val Cont [.bool]} (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hm6 : M6Geom hp ext) (hm : LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext ⋆ R) m)
    (hk : let ext' := Spec.Tiers.addTicksExt h.switched h.probing h.stable ext ticks
      let as' := if h.ant_sz > ticks then h.ant_sz - ticks else 0#64
      let h' := (Spec.Tiers.addTicksHdr h ticks).set_ant_sz as'
      ∀ m', LitMem hp h' vs R_ctx (array64 (hp - 2304#64) ext' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (
      .call (as := [i64, i64]) (bs := []) "kissat_add_ticks" (.var hp, .var ticks, ()) fun _ =>
      .group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons (fun (p_as : Tup Val [i64]) =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun pa =>
        .store (.var p_as.1) (.var pa.1) k) Blocks.nil)
      fun Js =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p1 =>
        .load i64 (.var p1.1) fun ld1 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld1, .var ticks, ())) fun c =>
        .jnz (.var c.1)
          (.let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p2 =>
           .load i64 (.var p2.1) fun ld2 =>
           .let_ (Op.mk (.sub i64) (.var ld2, .var ticks, ())) fun d =>
           .jump Js.1 (.var d.1, ()))
          (.jump Js.1 (.imm 0#64, ()))) m := by
  refine head_wp_call rfl (hTicks (hp, ticks, ()) m _ _
    ⟨h, ext, _, hm6, tl_lit_to_ticks hm, fun m_tk hm_tk => ?_⟩)
  let h_tk := Spec.Tiers.addTicksHdr h ticks
  let ext' := Spec.Tiers.addTicksExt h.switched h.probing h.stable ext ticks
  have hm_tk' : LitMem hp h_tk vs R_ctx (array64 (hp - 2304#64) ext' ⋆ R) m_tk :=
    tl_ticks_to_lit (tl_addTicks_cfg h ticks) hm_tk
  have hant : h_tk.ant_sz = h.ant_sz := tl_addTicks_ant_sz h ticks
  let as' := if h.ant_sz > ticks then h.ant_sz - ticks else 0#64
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => as') (fun _ ma => m_tk = ma) ?_ ?_
  · rintro _ ⟨⟩ ma rfl
    exact tl_lit_st_hdr (by decide) h_tk.slice_ant_sz (h_tk.set_ant_sz_toBytes as') rfl hm_tk' hk
  · intro J_as hJ_as
    refine tl_lit_ld_hdr (by decide) h_tk.slice_ant_sz hm_tk' <|
      tl_jnz_ugt (va := h_tk.ant_sz) (vb := ticks) rfl rfl ?_ ?_
    · intro hgt
      have hgt' : h.ant_sz > ticks := BitVec.lt_def.mpr (hant ▸ hgt)
      have heq : h_tk.ant_sz - ticks = as' := by dsimp only [as']; rw [ite_pos' hgt', hant]
      exact tl_lit_ld_hdr (by decide) h_tk.slice_ant_sz hm_tk' <|
        head_wp_sub (va := h_tk.ant_sz) (vb := ticks) rfl rfl <|
        head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [heq]) (hJ_as () m_tk rfl)
    · intro hle
      have hle' : ¬ h.ant_sz > ticks := fun h1 => Nat.not_lt.mpr (hant ▸ hle) (BitVec.lt_def.mp h1)
      have heq : 0#64 = as' := by dsimp only [as']; rw [ite_neg' hle']
      exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [heq]) (hJ_as () m_tk rfl)

/-! ### 6 Fused Multi-Instruction Steppers (Abstract Continuations `k`) -/

private theorem tl_prelude {ext0 : List (BitVec 64)} {src : BitVec 32}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i32] → Tup Val [i64] → Expr Val Cont [.bool]}
    (hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec)
    (hm6 : M6Geom hp ext0) (hsrc_vlen : src.toNat < vs.values.length)
    (hw0_b : 2 * src.toNat < vs.watch_vec.length)
    (hwv_b : 2 * src.toNat + 1 < vs.watch_vec.length)
    (hm : LitMem hp h vs R_ctx (array64 (hp - 2304#64) ext0 ⋆ R) m)
    (hNZ : (vs.values[src.toNat]'hsrc_vlen).signExtend 32 ≠ 0#32 → Q (true, ()) m)
    (hk : (vs.values[src.toNat]'hsrc_vlen).signExtend 32 = 0#32 →
      let off64 := (vs.watch_vec[2 * src.toNat]'hw0_b).setWidth 64
      let sz64 := (vs.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64
      let src_ticks := 1#64 + ((sz64 + 31#64) >>> (5 : Nat))
      let ext_t := Spec.Tiers.addTicksExt h.switched h.probing h.stable ext0 src_ticks
      let as_init := if h.ant_sz > src_ticks then h.ant_sz - src_ticks else 0#64
      let h_init := (Spec.Tiers.addTicksHdr h src_ticks).set_ant_sz as_init
      ∀ m_in, LitMem hp h_init vs R_ctx (array64 (hp - 2304#64) ext_t ⋆ R) m_in →
        wp Γ Q X (k h.values h.watch_vec h.watch_stk h.trail (h.cur_vars <<< (1 : Nat), ())
          (off64, ()) (src ^^^ 1#32, ()) (off64 + sz64, ())) m_in) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p_1 => .load i64 (.var p_1.1) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var src, ())) fun p_2 =>
      .let_ (Op.mk (.add i64) (.var ld, .var p_2.1, ())) fun p_3 => .load i8 (.var p_3.1) fun ld1 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_4 =>
      .let_ (Op.mk (.sext 8 32) (.var ld1, ())) fun p_5 =>
      .let_ (Op.mk (.sext 8 32) (.var p_4.1, ())) fun p_6 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p_5.1, .var p_6.1, ())) fun p_7 =>
      .jnz (.var p_7.1) (.ret (.imm true, ())) (
        .let_ (Op.mk (.add i64) (.var hp, .imm 104#64, ())) fun p8 =>
        .load i64 (.var p8.1) fun l2 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 120#64, ())) fun p9 =>
        .load i64 (.var p9.1) fun l3 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 96#64, ())) fun p10 =>
        .load i64 (.var p10.1) fun l4 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p11 =>
        .load i64 (.var p11.1) fun l5 =>
        .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p12 =>
        .let_ (Op.mk (.shl i64) (.var l5, .var p12.1, ())) fun p13 =>
        .let_ (Op.mk (.zext 32 64) (.var src, ())) fun p14 =>
        .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p15 =>
        .let_ (Op.mk (.shl i64) (.var p14.1, .var p15.1, ())) fun p16 =>
        .let_ (Op.mk (.mul i64) (.var p16.1, .imm 4#64, ())) fun p17 =>
        .let_ (Op.mk (.add i64) (.var l2, .var p17.1, ())) fun p18 =>
        .load i32 (.var p18.1) fun l6 =>
        .let_ (Op.mk (.zext 32 64) (.var l6, ())) fun p19 =>
        .let_ (Op.mk (.zext 32 64) (.var src, ())) fun p20 =>
        .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p21 =>
        .let_ (Op.mk (.shl i64) (.var p20.1, .var p21.1, ())) fun p22 =>
        .let_ (Op.mk (.add i64) (.var p22.1, .imm 1#64, ())) fun p23 =>
        .let_ (Op.mk (.mul i64) (.var p23.1, .imm 4#64, ())) fun p24 =>
        .let_ (Op.mk (.add i64) (.var l2, .var p24.1, ())) fun p25 =>
        .load i32 (.var p25.1) fun l7 =>
        .let_ (Op.mk (.zext 32 64) (.var l7, ())) fun p26 =>
        .let_ (Op.mk (.xor i32) (.var src, .imm 1#32, ())) fun p27 =>
        .let_ (Op.mk (.add i64) (.var p26.1, .imm 31#64, ())) fun p28 =>
        .let_ (Op.mk (.sext 32 64) (.imm 5#32, ())) fun p29 =>
        .let_ (Op.mk (.lshr i64) (.var p28.1, .var p29.1, ())) fun p30 =>
        .let_ (Op.mk (.add i64) (.imm 1#64, .var p30.1, ())) fun p31 =>
        .call (as := [i64, i64]) (bs := []) "kissat_add_ticks" (.var hp, .var p31.1, ()) fun _ =>
        .group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons (fun (p33 : Tup Val [i64]) =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p34 =>
          .store (.var p33.1) (.var p34.1) (
            .let_ (Op.mk (.add i64) (.var p19.1, .var p26.1, ())) fun p35 =>
            k ld l2 l3 l4 p13 p19 p27 p35)) Blocks.nil)
        fun Js =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p1 =>
          .load i64 (.var p1.1) fun ld1 =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld1, .var p31.1, ())) fun c =>
          .jnz (.var c.1)
            (.let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p2 =>
             .load i64 (.var p2.1) fun ld2 =>
             .let_ (Op.mk (.sub i64) (.var ld2, .var p31.1, ())) fun d =>
             .jump Js.1 (.var d.1, ()))
            (.jump Js.1 (.imm 0#64, ())))) m :=
  tl_lit_ld_hdr (by decide) h.slice_values hm <|
    tl_lit_jnz_val_ne0 rfl hsrc_vlen hm (fun hnz => head_wp_ret rfl (hNZ hnz)) fun hz =>
    tl_lit_ld_hdr (by decide) h.slice_watch_vec hm <|
    tl_lit_ld_hdr (by decide) h.slice_watch_stk hm <|
    tl_lit_ld_hdr (by decide) h.slice_trail hm <|
    tl_lit_ld_hdr (by decide) h.slice_cur_vars hm <| tl_shl1 <|
    head_wp_zext (va := src) rfl (by decide) <| tl_shl1 <|
    tl_ld32 (tl_shl1_u32 src)
      (tl_load_l3 hm fun h1 => tl_load_l h1 fun h2 => tl_arr_r (by decide) hw0_b h2) <|
    head_wp_zext (va := vs.watch_vec[2 * src.toNat]'hw0_b) rfl (by decide) <|
    head_wp_zext (va := src) rfl (by decide) <| tl_shl1 <|
    head_wp_add (va := src.setWidth 64 <<< (1 : Nat)) (vb := 1#64) rfl rfl <|
    tl_ld32 (tl_shl1_add1_u32 src)
      (tl_load_l3 hm fun h1 => tl_load_l h1 fun h2 => tl_arr_r (by decide) hwv_b h2) <|
    head_wp_zext (va := vs.watch_vec[2 * src.toNat + 1]'hwv_b) rfl (by decide) <|
    head_wp_xor (va := src) (vb := 1#32) rfl rfl <|
    head_wp_add (va := (vs.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64) (vb := 31#64) rfl rfl <|
    head_wp_sext (va := 5#32) rfl (by decide) <|
    head_wp_lshr_imm
      (va := (vs.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64 + 31#64) (c := 5) rfl rfl <|
    head_wp_add (va := 1#64)
      (vb := ((vs.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64 + 31#64) >>> (5 : Nat)) rfl rfl <|
    tl_add_ticks_ant_sz hTicks hm6 hm fun m_in hm_in =>
      head_wp_add (va := (vs.watch_vec[2 * src.toNat]'hw0_b).setWidth 64)
        (vb := (vs.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64) rfl rfl (hk hz m_in hm_in)

private theorem tl_sz0_exit {off64 end64 : BitVec 64}
    {eFail : Tup Val [.bool, i64, i64] → Expr Val Cont [.bool]}
    {eComp : Tup Cont [[i64]] → Tup Val [.bool, i64, i64] → Expr Val Cont [.bool]}
    {eBody : Tup Cont [[.bool, i64, i64]] → Tup Cont [[.bool, i64, i64]] →
      Tup Val [.bool, i64, i64] → Expr Val Cont [.bool]}
    (hend0 : end64 = off64) (hRet : Q (true, ()) m) :
    wp Γ Q X (
      .group (fun (_Js_brk : Tup Cont [[.bool, i64, i64]]) => Blocks.cons
        (fun (p_36 : Tup Val [.bool, i64, i64]) =>
          .group (fun (_Js_p : Tup Cont [[i64]]) => Blocks.cons
            (fun (_ : Tup Val [i64]) => .jnz (.var p_36.1) (eFail p_36) (.ret (.imm true, ())))
            Blocks.nil)
          fun Js_p =>
            .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p_36.2.1, .imm 0#64, ())) fun c_p =>
            .jnz (.var c_p.1) (eComp Js_p p_36) (.jump Js_p.1 (.var p_36.2.2.1, ()))) Blocks.nil)
      fun Js_brk =>
        .group (fun (Js_lp : Tup Cont [[.bool, i64, i64]]) => Blocks.cons
          (fun (p_36 : Tup Val [.bool, i64, i64]) =>
            .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_36.2.2.1, .var end64, ())) fun p_37 =>
            .jnz (.var p_37.1) (eBody Js_brk Js_lp p_36)
              (.jump Js_brk.1 (.var p_36.1, .var p_36.2.1, .var p_36.2.2.1, ()))) Blocks.nil)
        fun Js_lp => .jump Js_lp.1 (.imm false, .imm 0#64, .var off64, ())) m := by
  subst end64
  refine wp_join_state (ts := [.bool, i64, i64]) (α := Unit)
    (fun _ => (false, 0#64, off64, ())) (fun _ m_ex => m = m_ex) ?_ ?_
  · rintro _ ⟨⟩ m_ex rfl
    refine wp_join_state1 (t := i64) (α := Unit) (fun _ => off64) (fun _ m' => m = m') ?_ ?_
    · rintro _ ⟨⟩ m' rfl
      exact head_wp_jnz rfl (fun h => Bool.noConfusion h) fun _ => head_wp_ret rfl hRet
    · intro Js_p hJs_p
      exact head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun h => Bool.noConfusion h) fun _ =>
        head_wp_jump rfl rfl (hJs_p () m rfl)
  · intro J_ex hJ_ex
    refine wp_while_state (ts := [.bool, i64, i64]) (α := Unit)
      (fun _ => (false, 0#64, off64, ())) (fun _ => 0) (fun _ m_w => m = m_w)
      (fun Jlp hJlp => head_wp_jump rfl rfl (hJlp () m rfl))
      fun _ ⟨⟩ m_w hm_w _ => by
        subst hm_w; dsimp only [Blocks.get]
        exact tl_jnz_ult (va := off64) (vb := off64) rfl rfl (fun h => absurd h (Nat.lt_irrefl _))
          fun _ => head_wp_jump rfl rfl (hJ_ex () m rfl)

private theorem tl_outer_dispatch {L_brk L_lp : Cont [.bool, i64, i64]}
    {wstk_base p p_end red_bv : BitVec 64} {failed stop_early : Bool}
    {kBin : Tup Val [i32] → Expr Val Cont [.bool]}
    (hws : wstk_base = h.watch_stk) (hm : LitMem hp h vs R_ctx R m)
    (hBrk : L_brk (failed, red_bv, p, ()) m)
    (hp_wc : p.toNat < p_end.toNat → failed = false → p.toNat < vs.watch_stk.length)
    (hNoSent : ∀ (hlt : p.toNat < p_end.toNat) (hf : failed = false),
      vs.watch_stk[p.toNat]'(hp_wc hlt hf) ≠ 0xFFFFFFFF#32)
    (hLarge : ∀ (hlt : p.toNat < p_end.toNat) (hf : failed = false),
      (vs.watch_stk[p.toNat]'(hp_wc hlt hf) &&& 0x80000000#32) = 0#32 →
      stop_early = false → L_lp (failed, red_bv, p + 2#64, ()) m)
    (hBin : ∀ (hlt : p.toNat < p_end.toNat) (hf : failed = false),
      (vs.watch_stk[p.toNat]'(hp_wc hlt hf) &&& 0x80000000#32) ≠ 0#32 →
      wp Γ Q X (kBin (vs.watch_stk[p.toNat]'(hp_wc hlt hf) &&& 0x7FFFFFFF#32, ())) m) :
    wp Γ Q X (
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p, .var p_end, ())) fun p_37 =>
      .jnz (.var p_37.1) (
        .jnz (.var failed) (.jump L_brk (.var failed, .var red_bv, .var p, ())) (
        .let_ (Op.mk (.mul i64) (.var p, .imm 4#64, ())) fun p_38 =>
        .let_ (Op.mk (.add i64) (.var wstk_base, .var p_38.1, ())) fun p_39 =>
        .load i32 (.var p_39.1) fun ld_8 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ld_8, .imm 0xFFFFFFFF#32, ())) fun p_40 =>
        .jnz (.var p_40.1)
          (.let_ (Op.mk (.add i64) (.var p, .imm 1#64, ())) fun p1 =>
           .jump L_lp (.var failed, .var red_bv, .var p1.1, ())) (
        .let_ (Op.mk (.and i32) (.var ld_8, .imm 0x80000000#32, ())) fun p_41 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_41.1, .imm 0#32, ())) fun p_42 =>
        .jnz (.var p_42.1) (
          .jnz (.var stop_early) (.jump L_brk (.var failed, .var red_bv, .var p, ())) (
          .let_ (Op.mk (.add i64) (.var p, .imm 2#64, ())) fun p2 =>
          .jump L_lp (.var failed, .var red_bv, .var p2.1, ()))) (
        .let_ (Op.mk (.and i32) (.var ld_8, .imm 0x7FFFFFFF#32, ())) fun p_43 =>
        kBin p_43))))
      (.jump L_brk (.var failed, .var red_bv, .var p, ()))) m :=
  tl_jnz_ult (va := p) (vb := p_end) rfl rfl
    (fun hlt => head_wp_jnz (vc := failed) rfl (fun _ => head_wp_jump rfl rfl hBrk) fun hf =>
      tl_ld32 rfl (hws.symm ▸ tl_load_l3 hm fun h1 => tl_arr_r (by decide) (hp_wc hlt hf) h1) <|
      tl_jnz_eq (va := vs.watch_stk[p.toNat]'(hp_wc hlt hf)) (vb := 0xFFFFFFFF#32) rfl rfl
        (fun hs => absurd hs (hNoSent hlt hf)) fun _ =>
      head_wp_and (va := vs.watch_stk[p.toNat]'(hp_wc hlt hf)) (vb := 0x80000000#32) rfl rfl <|
      tl_jnz_eq (va := vs.watch_stk[p.toNat]'(hp_wc hlt hf) &&& 0x80000000#32) (vb := 0#32) rfl rfl
        (fun hfl0 => head_wp_jnz (vc := stop_early) rfl (fun _ => head_wp_jump rfl rfl hBrk)
          fun hse => head_wp_add (va := p) (vb := 2#64) rfl rfl <|
            head_wp_jump rfl rfl (hLarge hlt hf hfl0 hse))
        fun hfl_ne => head_wp_and (va := vs.watch_stk[p.toNat]'(hp_wc hlt hf))
          (vb := 0x7FFFFFFF#32) rfl rfl (hBin hlt hf hfl_ne))
    fun _ => head_wp_jump rfl rfl hBrk

private theorem tl_bin_guard_init {L_lp : Cont [.bool, i64, i64]}
    {vals_base trl_base nlits p red_bv : BitVec 64} {src dst : BitVec 32} {failed : Bool}
    {kBfs : Val i64 → Expr Val Cont [.bool]}
    (hval : vals_base = h.values) (htrl : trl_base = h.trail)
    (hdst_nl : dst.toNat < nlits.toNat) (hdst_vlen : dst.toNat < vs.values.length)
    (hnot_lt : (src ^^^ 1#32).toNat < vs.values.length) (hsrc_lt : src.toNat < vs.values.length)
    (hsaved_trl : h.trail_end.toNat < vs.trail.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hSkip : L_lp (failed, red_bv, p + 1#64, ()) m)
    (hGo : src.toNat < dst.toNat → (vs.values[dst.toNat]'hdst_vlen).signExtend 32 = 0#32 →
      let h_b0 := h.set_trail_end (h.trail_end + 1#64)
      let vs_b0 := (vs.set .values ((vs.values.set (src.toNat ^^^ 1) 1#8).set src.toNat 0xFF#8)).set
        .trail (vs.trail.set h.trail_end.toNat (BitVec.ofNat 32 (src.toNat ^^^ 1)))
      ∀ m4, LitMem hp h_b0 vs_b0 R_ctx R m4 → wp Γ Q X (kBfs h.trail_end) m4) :
    wp Γ Q X (
      .group (fun (_Js : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
        .let_ (Op.mk (.add i64) (.var p, .imm 1#64, ())) fun p1 =>
        .jump L_lp (.var failed, .var red_bv, .var p1.1, ())) Blocks.nil)
      fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var dst, ())) fun p_1 =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p_1.1, .var nlits, ())) fun p_2 =>
      .jnz (.var p_2.1) (.jump Js.1 ()) (
      .let_ (Op.mk (.cmp .ule i32 .bool rfl) (.var dst, .var src, ())) fun p_3 =>
      .jnz (.var p_3.1) (.jump Js.1 ()) (
      .let_ (Op.mk (.zext 32 64) (.var dst, ())) fun p_4 =>
      .let_ (Op.mk (.add i64) (.var vals_base, .var p_4.1, ())) fun p_5 =>
      .load i8 (.var p_5.1) fun ld =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_6 =>
      .let_ (Op.mk (.sext 8 32) (.var ld, ())) fun p_7 =>
      .let_ (Op.mk (.sext 8 32) (.var p_6.1, ())) fun p_8 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p_7.1, .var p_8.1, ())) fun p_9 =>
      .jnz (.var p_9.1) (.jump Js.1 ()) (
      .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p_12 =>
      .load i64 (.var p_12.1) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var (src ^^^ 1#32), ())) fun p_13b =>
      .let_ (Op.mk (.add i64) (.var vals_base, .var p_13b.1, ())) fun p_14 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p_15 => .store (.var p_15.1) (.var p_14.1) (
      .let_ (Op.mk (.zext 32 64) (.var src, ())) fun p_16 =>
      .let_ (Op.mk (.add i64) (.var vals_base, .var p_16.1, ())) fun p_17 =>
      .let_ (Op.mk (.neg i32) (.imm 1#32, ())) fun p_18 =>
      .let_ (Op.mk (.trunc 32 8) (.var p_18.1, ())) fun p_19 => .store (.var p_19.1) (.var p_17.1) (
      .let_ (Op.mk (.mul i64) (.var ld, .imm 4#64, ())) fun p_20 =>
      .let_ (Op.mk (.add i64) (.var trl_base, .var p_20.1, ())) fun p_21 =>
      .store (t := i32) (.var (src ^^^ 1#32)) (.var p_21.1) (
      .let_ (Op.mk (.add i64) (.var ld, .imm 1#64, ())) fun p_22 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p_23 =>
      .store (.var p_22.1) (.var p_23.1) (kBfs ld)))))))) m := by
  refine wp_join0 (fun mj => m = mj) ?_ ?_
  · intro _ mj hmj
    subst hmj
    exact head_wp_add (va := p) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl hSkip
  · intro Jsk hJsk
    refine head_wp_zext (va := dst) rfl (by decide) <|
      tl_jnz_uge (va := dst.setWidth 64) (vb := nlits) rfl rfl
        (fun hge => absurd hdst_nl (Nat.not_lt_of_ge (tr_bv32_setWidth64 dst ▸ hge)))
        fun _ => tl_jnz_ule (va := dst) (vb := src) rfl rfl
          (fun _ => head_wp_jump rfl rfl (hJsk m rfl)) fun hgt =>
          tl_lit_jnz_val_ne0 hval hdst_vlen hm
            (fun _ => head_wp_jump rfl rfl (hJsk m rfl)) fun hz =>
          tl_lit_ld_hdr (by decide) h.slice_trail_end hm <|
          tl_lit_st_vals_trunc hval hnot_lt hm fun m1 hm1 =>
          tl_lit_st_vals_neg1 hval (List.length_set.symm ▸ hsrc_lt) hm1 fun m2 hm2 => ?_
    let vals2 := (vs.values.set (src.toNat ^^^ 1) 1#8).set src.toNat 0xFF#8
    have hm2' : LitMem hp h (vs.set .values vals2) R_ctx R m2 := by
      have h1 := arrVals_set_idem vs .values (vs.values.set (src ^^^ 1#32).toNat 1#8)
        ((vs.values.set (src ^^^ 1#32).toNat 1#8).set src.toNat 0xFF#8)
      rw [tr_bv32_xor1 src] at h1
      exact h1 ▸ hm2
    refine tl_lit_st_trail (vs := vs.set .values vals2) htrl rfl hsaved_trl hm2' fun m3 hm3 =>
      head_wp_add (va := h.trail_end) (vb := 1#64) rfl rfl <|
      tl_lit_st_hdr (by decide) h.slice_trail_end (h.set_trail_end_toBytes _) rfl hm3
        fun m4 hm4 => ?_
    rw [tl_bv32_xor1_eq src] at hm4
    exact hGo hgt hz m4 hm4

private theorem tl_unroll_step {Ju : Cont []} {trl_base vals_base saved_v : BitVec 64}
    {kDel : Expr Val Cont [.bool]}
    (htrl : trl_base = h.trail) (hval : vals_base = h.values)
    (hm : LitMem hp h vs R_ctx R m)
    (hStep : saved_v.toNat < h.trail_end.toNat →
      ∃ hidx : (h.trail_end - 1#64).toNat < vs.trail.length,
        let ul := vs.trail[(h.trail_end - 1#64).toNat]'hidx
        ul.toNat < vs.values.length ∧ (ul ^^^ 1#32).toNat < vs.values.length ∧
        ∀ m3, LitMem hp (h.set_trail_end (h.trail_end - 1#64))
          (vs.set .values ((vs.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8)) R_ctx R m3 →
          Ju () m3)
    (hDone : h.trail_end.toNat ≤ saved_v.toNat → wp Γ Q X kDel m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p_71 =>
      .load i64 (.var p_71.1) fun ld_11 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld_11, .var saved_v, ())) fun p_72 =>
      .jnz (.var p_72.1) (
        .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p => .load i64 (.var p.1) fun ld =>
        .let_ (Op.mk (.sub i64) (.var ld, .imm 1#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p_73 =>
        .store (.var p.1) (.var p_73.1) (
        .let_ (Op.mk (.add i64) (.var hp, .imm 144#64, ())) fun p => .load i64 (.var p.1) fun ld =>
        .let_ (Op.mk (.mul i64) (.var ld, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var trl_base, .var p.1, ())) fun p =>
        .load i32 (.var p.1) fun ld =>
        .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var vals_base, .var p.1, ())) fun p =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_76 =>
        .store (.var p_76.1) (.var p.1) (
        .let_ (Op.mk (.xor i32) (.var ld, .imm 1#32, ())) fun p =>
        .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var vals_base, .var p.1, ())) fun p =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_77 =>
        .store (.var p_77.1) (.var p.1) (.jump Ju ())))) kDel) m := by
  refine tl_lit_ld_hdr (by decide) h.slice_trail_end hm <|
    tl_jnz_ugt (va := h.trail_end) (vb := saved_v) rfl rfl (fun hgt => ?_) hDone
  obtain ⟨hidx, hul_lt, hnot_lt, hJu⟩ := hStep hgt
  let h' := h.set_trail_end (h.trail_end - 1#64)
  let ul := vs.trail[(h.trail_end - 1#64).toNat]'hidx
  refine tl_lit_ld_hdr (by decide) h.slice_trail_end hm <|
    head_wp_sub (va := h.trail_end) (vb := 1#64) rfl rfl <|
    tl_lit_st_hdr (by decide) h.slice_trail_end (h.set_trail_end_toBytes _) rfl hm fun m1 hm1 =>
    tl_lit_ld_hdr (by decide) h'.slice_trail_end hm1 <|
    tl_ld32 rfl
      (htrl.symm ▸ tl_load_l3 hm1 fun h1 => tl_load_l h1 fun h2 => tl_load_l h2 fun h3 =>
        tl_arr_r (by decide) hidx h3) <|
    tl_lit_st_vals_trunc (h := h') hval hul_lt hm1 fun m2 hm2 =>
    head_wp_xor (va := ul) (vb := 1#32) rfl rfl <|
    tl_lit_st_vals_trunc (h := h') hval (List.length_set.symm ▸ hnot_lt) hm2 fun m3 hm3 => ?_
  have hm3' : LitMem hp h'
      (vs.set .values ((vs.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8)) R_ctx R m3 := by
    have h1 := arrVals_set_idem vs .values (vs.values.set ul.toNat 0#8)
      ((vs.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8)
    rw [← tr_bv32_xor1 ul] at h1 ⊢; exact h1 ▸ hm3
  exact head_wp_jump rfl rfl (hJu m3 hm3')

private theorem tl_del_phase
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec Ctx))
    {L_brk L_lp : Cont [.bool, i64, i64]} {wstk_base p_bv : BitVec 64}
    {src dst : BitVec 32} {fb hit : Bool} {p_v red : Nat}
    (P_fin : Nat → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hws : wstk_base = h.watch_stk) (hp_bv : p_bv.toNat = p_v)
    (hm : LitMem hp h vs R_ctx R m)
    (hExit : ∀ r' h_f vs_f R_ctx_f mf, P_fin r' h_f vs_f R_ctx_f →
      LitMem hp h_f vs_f R_ctx_f R mf →
      L_brk (fb, BitVec.ofNat 64 r', p_bv + 1#64, ()) mf ∧
      L_lp (fb, BitVec.ofNat 64 r', p_bv + 1#64, ()) mf)
    (hSkip : hit = false → P_fin red h vs R_ctx)
    (hHit : hit = true →
      DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      (dst.toNat < 2 * h.cur_vars.toNat →
        watchOff vs.watch_vec dst.toNat + watchSize vs.watch_vec dst.toNat ≤ h.wlen.toNat) ∧
      Ctx hp h vs R_ctx ∧
      ∀ wvec' wstk' wu' R_ctx' m_del,
        let h_del := h.set_wusable wu'
        let vs_del := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h_del transLitArrs vs_del →
        (dst.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' dst.toNat = watchOff vs.watch_vec dst.toNat ∧
          watchSize wvec' dst.toNat ≤ watchSize vs.watch_vec dst.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ dst.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l) →
        (∀ i < h.wcap.toNat,
          (i < watchOff vs.watch_vec dst.toNat ∨
            watchOff vs.watch_vec dst.toNat + watchSize vs.watch_vec dst.toNat ≤ i) →
          wstk'[i]? = vs.watch_stk[i]?) →
        (∀ F, WatchSliceOk F h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst.toNat
            (watchOff vs.watch_vec dst.toNat) (watchSize vs.watch_vec dst.toNat) →
          WatchSliceOk F h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' dst.toNat
            (watchOff wvec' dst.toNat) (watchSize wvec' dst.toNat)) →
        (∀ F, WatchSliceOk F h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst.toNat
            (watchOff vs.watch_vec dst.toNat) (watchSize vs.watch_vec dst.toNat) →
          (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' dst.toNat)
              (watchSize wvec' dst.toNat)).Sublist
            (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec dst.toNat)
              (watchSize vs.watch_vec dst.toNat))) →
        Ctx hp h_del vs_del R_ctx' →
        LitMem hp h_del vs_del R_ctx' R m_del →
        ∃ (h_src : src.toNat / 2 < vs_del.flags.length)
          (h_dst : dst.toNat / 2 < vs_del.flags.length),
          p_v < vs_del.watch_stk.length ∧
          let fl1 := vs_del.flags.set (src.toNat / 2)
            ((vs_del.flags[src.toNat / 2]'h_src) ||| 16#32)
          let fl2 := fl1.set (dst.toNat / 2)
            ((fl1[dst.toNat / 2]'(List.length_set.symm ▸ h_dst)) ||| 16#32)
          P_fin (red + 1) (h_del.set_trans_cnt (h_del.trans_cnt + 1#64))
            ((vs_del.set .flags fl2).set .watch_stk (wstk'.set p_v 0xFFFFFFFF#32)) R_ctx') :
    wp Γ Q X (
      .group (fun (_Js_7 : Tup Cont [[i64]]) => Blocks.cons (fun (p_73 : Tup Val [i64]) =>
        .let_ (Op.mk (.add i64) (.var p_bv, .imm 1#64, ())) fun p_74 =>
        .jnz (.var fb) (.jump L_brk (.var fb, .var p_73.1, .var p_74.1, ())) (
        .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p =>
        .load i64 (.var p.1) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0#64, ())) fun c =>
        .jnz (.var c.1) (.jump L_brk (.var fb, .var p_73.1, .var p_74.1, ()))
          (.jump L_lp (.var fb, .var p_73.1, .var p_74.1, ())))) Blocks.nil)
      fun Js => .jnz (.var hit) (
        .call (as := [i64, i32, i32]) (bs := []) "kissat_remove_binary_watch"
          (.var hp, .var dst, .var src, ()) fun _ =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 800#64, ())) fun p_74 =>
        .load i64 (.var p_74.1) fun ld =>
        .let_ (Op.mk (.lshr i32) (.var src, .imm 1#32, ())) fun p_75 =>
        .let_ (Op.mk (.zext 32 64) (.var p_75.1, ())) fun p_76 =>
        .let_ (Op.mk (.mul i64) (.var p_76.1, .imm 4#64, ())) fun p_77 =>
        .let_ (Op.mk (.add i64) (.var ld, .var p_77.1, ())) fun p_78 =>
        .let_ (Op.mk (.lshr i32) (.var src, .imm 1#32, ())) fun p_79 =>
        .let_ (Op.mk (.zext 32 64) (.var p_79.1, ())) fun p_80 =>
        .let_ (Op.mk (.mul i64) (.var p_80.1, .imm 4#64, ())) fun p_81 =>
        .let_ (Op.mk (.add i64) (.var ld, .var p_81.1, ())) fun p_82 =>
        .load i32 (.var p_82.1) fun ld_12 =>
        .let_ (Op.mk (.or i32) (.var ld_12, .imm 16#32, ())) fun p_83 =>
        .store (.var p_83.1) (.var p_78.1) (
        .let_ (Op.mk (.lshr i32) (.var dst, .imm 1#32, ())) fun p_84 =>
        .let_ (Op.mk (.zext 32 64) (.var p_84.1, ())) fun p_85 =>
        .let_ (Op.mk (.mul i64) (.var p_85.1, .imm 4#64, ())) fun p_86 =>
        .let_ (Op.mk (.add i64) (.var ld, .var p_86.1, ())) fun p_87 =>
        .let_ (Op.mk (.lshr i32) (.var dst, .imm 1#32, ())) fun p_88 =>
        .let_ (Op.mk (.zext 32 64) (.var p_88.1, ())) fun p_89 =>
        .let_ (Op.mk (.mul i64) (.var p_89.1, .imm 4#64, ())) fun p_90 =>
        .let_ (Op.mk (.add i64) (.var ld, .var p_90.1, ())) fun p_91 =>
        .load i32 (.var p_91.1) fun ld =>
        .let_ (Op.mk (.or i32) (.var ld, .imm 16#32, ())) fun p_92 =>
        .store (.var p_92.1) (.var p_87.1) (
        .let_ (Op.mk (.mul i64) (.var p_bv, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var wstk_base, .var p.1, ())) fun p =>
        .store (.imm (t := i32) 0xFFFFFFFF#32) (.var p.1) (
        .let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 red), .imm 1#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 1048#64, ())) fun p_93 =>
        .load i64 (.var p_93.1) fun ld =>
        .let_ (Op.mk (.add i64) (.var ld, .imm 1#64, ())) fun p_94 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 1048#64, ())) fun p_95 =>
        .store (.var p_94.1) (.var p_95.1) (.jump Js.1 (.var p.1, ()))))))
        (.jump Js.1 (.var (BitVec.ofNat 64 red), ()))) m := by
  refine wp_join_state1 (t := i64) (α := Nat) (fun r' => BitVec.ofNat 64 r')
    (fun r' mf => ∃ h_f vs_f R_ctx_f, P_fin r' h_f vs_f R_ctx_f ∧ LitMem hp h_f vs_f R_ctx_f R mf)
    ?_ ?_
  · rintro _ r' mf ⟨h_f, vs_f, R_ctx_f, hp_f, hmf⟩
    have hE := hExit r' h_f vs_f R_ctx_f mf hp_f hmf
    exact head_wp_add (va := p_bv) (vb := 1#64) rfl rfl <|
      head_wp_jnz (vc := fb) rfl (fun _ => head_wp_jump rfl rfl hE.1) fun _ =>
        tl_lit_ld_hdr (by decide) h_f.slice_ant_sz hmf <|
        tl_jnz_eq (va := h_f.ant_sz) (vb := 0#64) rfl rfl
          (fun _ => head_wp_jump rfl rfl hE.1) fun _ => head_wp_jump rfl rfl hE.2
  · intro Jfin hJfin
    refine head_wp_jnz (vc := hit) rfl (fun hh => ?_) fun hnh =>
      head_wp_jump rfl rfl (hJfin red m ⟨h, vs, R_ctx, hSkip hnh, hm⟩)
    have hH := hHit hh
    refine head_wp_call rfl (hDel (hp, dst, src, ()) m _ _ ⟨h, vs, R_ctx, R, hH.1, hH.2.1,
      hH.2.2.1, hH.2.2.2.1, litMem_eq_arrSet hp h vs R_ctx R ▸ hm,
      fun wvec' wstk' wu' R_ctx' m_del hl_del hws' hows' hout' hsl' _ hsub_l' hcx_del hm_del => ?_⟩)
    let h_del := h.set_wusable wu'
    let vs_del := (vs.set .watch_vec wvec').set .watch_stk wstk'
    have hm_del' : LitMem hp h_del vs_del R_ctx' R m_del :=
      (litMem_eq_arrSet hp h_del vs_del R_ctx' R).symm ▸ hm_del
    have hP := hH.2.2.2.2 wvec' wstk' wu' R_ctx' m_del hl_del hws' hows'
      (fun i hi ho => hout' i hi fun _ => ho) hsl' hsub_l' hcx_del hm_del'
    refine tl_elim_ex2 hP fun h_src h_dst hP2 => ?_
    refine tl_lit_ld_hdr (by decide) h_del.slice_flags hm_del' <|
      tl_lit_or_flag16 h_src hm_del' fun m1 hm1 =>
      tl_lit_or_flag16 (List.length_set.symm ▸ h_dst) hm1 fun m2 hm2 => ?_
    let fl1 := vs_del.flags.set (src.toNat / 2)
      ((vs_del.flags[src.toNat / 2]'h_src) ||| 16#32)
    let fl2 := fl1.set (dst.toNat / 2)
      ((fl1[dst.toNat / 2]'(List.length_set.symm ▸ h_dst)) ||| 16#32)
    have hm2' : LitMem hp h_del (vs_del.set .flags fl2) R_ctx' R m2 :=
      arrVals_set_idem vs_del .flags fl1 fl2 ▸ hm2
    exact tl_lit_st_wstk (h := h_del) (vs := vs_del.set .flags fl2) hws hp_bv hP2.1 hm2'
      fun m3 hm3 => head_wp_add (va := BitVec.ofNat 64 red) (vb := 1#64) rfl rfl <|
      tl_lit_ld_hdr (by decide) h_del.slice_trans_cnt hm3 <| head_wp_add rfl rfl <|
      tl_lit_st_hdr (by decide) h_del.slice_trans_cnt (h_del.set_trans_cnt_toBytes _) rfl hm3
        fun m4 hm4 => head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [tl_bv64_ofNat_add1])
          (hJfin (red + 1) m4 ⟨_, _, _, hP2.2, hm4⟩)

end HeadKit

end Kit

/-! ## 2. Post-Loop Wrapper & Public Soundness Theorems -/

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
  have h_wv_c : h_c.watch_vec = h0.watch_vec :=
    (by have hst := hto_c.base.hdr_step; rw [TransLitHdrStep] at hst; rw [hst]; rfl :
      h_c.watch_vec = h_init.watch_vec).trans h_init_wv
  have h_ws_c : h_c.watch_stk = h0.watch_stk :=
    (by have hst := hto_c.base.hdr_step; rw [TransLitHdrStep] at hst; rw [hst]; rfl :
      h_c.watch_stk = h_init.watch_stk).trans h_init_ws
  exact tl_eq2_subst (P := fun wv ws => wp Γ Q X (trLitPostExpr Val Cont (hp, src, stop_early, ())
    wv ws (w0_64, ()) (wend_64, ()) (failed, BitVec.ofNat 64 red, p_fin, ())) mb) h_wv_c h_ws_c
    (tr_lit_post_wp hCtx hAu hw_init hwat_init h_init_dm h_init_cl (h_init_cv ▸ hsrc_lt)
      hoff_def hsz_def hend_def (h_init_wl ▸ hend_le_wlen) hoff_nat hend_nat hred_le hto_c hfail_c
      hcx_c hmb fun ok h' vs' R' m' hf' ha' hb' hl' hw' hwat' hu' hcx' hm' =>
        hQ ok h' ext_c vs' R' m' hm6_c (m6ExtW2aRel_trans hrel_t hrel_c)
          (transLitFrame_of_hdrStep hst_init hdm0 hcl0 |>.trans hf')
          ha' hb' hl' hw' hwat' hu' hcx' (tl_arrSet_swap_ext hm'))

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
  have hcv0 := hb0.cur_vars_le
  have hsrc_mx : src.toNat < 2 * h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le hsrc_lt (Nat.mul_le_mul_left 2 hcv0)
  have hsrc_vlen : src.toNat < vs0.values.length := (hl0 .values (by decide)).symm ▸ hsrc_mx
  have hwv_len0 : vs0.watch_vec.length = 4 * h0.max_vars.toNat := hl0 .watch_vec (by decide)
  have hwv_b : 2 * src.toNat + 1 < vs0.watch_vec.length := hwv_len0.symm ▸ tl_2x_add1_lt hsrc_mx
  have hw0_b : 2 * src.toNat < vs0.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) hwv_b
  have hm_lit : LitMem hp h0 vs0 R_ctx0 (array64 (hp - 2304#64) ext0 ⋆ R) m0 :=
    arrSet_to_litMem hm0
  dsimp only [Func.wp, kissat_transitive_reduce_literal_body]
  refine tl_prelude hTicks hm6_0 hsrc_vlen hw0_b hwv_b hm_lit
    (fun _ => hQ true h0 ext0 vs0 R_ctx0 m0 hm6_0 (m6ExtW2aRel_refl ext0)
      (transLitFrame_of_hdrStep rfl hdm0 hcl0) rfl hb0 hl0 hw0 hwat0
      (fun h => Bool.noConfusion h) hcx0 hm0)
    fun hsrc_sxt m_in hm_in => ?_
  have hsrc0 : vs0.values[src.toNat]?.getD 0#8 = 0#8 := by
    have hg : vs0.values[src.toNat]?.getD 0#8 = vs0.values[src.toNat]'hsrc_vlen := by
      rw [List.getElem?_eq_getElem hsrc_vlen]; rfl
    exact hg ▸ tr_vals_zero_of_domain (hg ▸ hw0.vals_domain src.toNat hsrc_lt) rfl hsrc_sxt
  let off := watchOff vs0.watch_vec src.toNat
  let sz := watchSize vs0.watch_vec src.toNat
  let end_v := off + sz
  let off64 := (vs0.watch_vec[2 * src.toNat]'hw0_b).setWidth 64
  let sz64 := (vs0.watch_vec[2 * src.toNat + 1]'hwv_b).setWidth 64
  let src_ticks := 1#64 + ((sz64 + 31#64) >>> (5 : Nat))
  let ext_t := Spec.Tiers.addTicksExt h0.switched h0.probing h0.stable ext0 src_ticks
  let as_init := if h0.ant_sz > src_ticks then h0.ant_sz - src_ticks else 0#64
  let h_init := (Spec.Tiers.addTicksHdr h0 src_ticks).set_ant_sz as_init
  have hwm0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm
    rw [ite_pos' hdm0] at hm; exact hm
  have hend_le_wlen : off + sz ≤ h0.wlen.toNat := hwm0.layout.bounds src.toNat hsrc_lt
  have hoff_nat : off64.toNat = off := by
    dsimp only [off64, off, watchOff]
    rw [tr_bv32_setWidth64, List.getElem?_eq_getElem hw0_b]; rfl
  have hsz_nat : sz64.toNat = sz := by
    dsimp only [sz64, sz, watchSize]
    rw [tr_bv32_setWidth64, List.getElem?_eq_getElem hwv_b]; rfl
  have hend_lt64 : off + sz < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hend_le_wlen hb0.wlen_le)
      (Nat.lt_trans hb0.wcap_lt (by decide))
  have hend_nat : (off64 + sz64).toNat = end_v := by
    dsimp only [end_v]; rw [BitVec.toNat_add, hoff_nat, hsz_nat, Nat.mod_eq_of_lt hend_lt64]
  have hm6_t : M6Geom hp ext_t := m6Geom_addTicksExt hm6_0
  have hrel_t : M6ExtW2aRel ext0 ext_t :=
    m6ExtW2aRel_addTicksExt h0.switched h0.probing h0.stable ext0 src_ticks
  have hst_init : TransLitHdrStep h0 h_init :=
    transLitHdrStep_trans (transLitHdrStep_addTicksHdr h0 src_ticks)
      (transLitHdrStep_ant_sz _ as_init)
  have hb_init : DenseHdrBounds h_init := denseHdrBounds_of_transLitHdrStep hst_init hb0
  have hl_init : ArrLensOk h_init transLitArrs vs0 :=
    arrLensOk_congr_hdr (transLitHdrStep_cfgEq hst_init) hl0
  have h_init_cv : h_init.cur_vars = h0.cur_vars := by rw [hst_init]; rfl
  have h_init_mv : h_init.max_vars = h0.max_vars := by rw [hst_init]; rfl
  have h_init_al : h_init.arena_len = h0.arena_len := by rw [hst_init]; rfl
  have h_init_wl : h_init.wlen = h0.wlen := by rw [hst_init]; rfl
  have h_init_te : h_init.trail_end = h0.trail_end := by rw [hst_init]; rfl
  have h_init_oom : h_init.oom = h0.oom := by rw [hst_init]; rfl
  have h_init_cl_eq : h_init.cur_level = h0.cur_level := by rw [hst_init]; rfl
  have h_init_dm_eq : h_init.dense_mode = h0.dense_mode := by rw [hst_init]; rfl
  have h_init_inc : h_init.inconsistent = h0.inconsistent := by rw [hst_init]; rfl
  have hw_init : CoreWitnessInv F0 F_cur h_init vs0 :=
    coreWitnessInv_congr_hdr hw0 h_init_cv h_init_al h_init_wl h_init_te
      h_init_cl_eq h_init_dm_eq (by rw [h_init_inc]; exact id)
  have hwat_init : DenseWatchLargeOk h_init vs0 :=
    Proofs.Dense.denseWatchLargeOk_congr hwat0 h_init_dm_eq h_init_cv h_init_al h_init_oom
      rfl rfl rfl
  have hcx_init : Ctx hp h_init vs0 R_ctx0 := hCtx.hdr_step hst_init hcx0
  have h_init_dm : h_init.dense_mode = 0#64 := h_init_dm_eq.trans hdm0
  have h_init_cl : h_init.cur_level = 0#64 := h_init_cl_eq.trans hcl0
  have h_init_val : h_init.values = h0.values := by rw [hst_init]; rfl
  have h_init_trl : h_init.trail = h0.trail := by rw [hst_init]; rfl
  have h_init_wv : h_init.watch_vec = h0.watch_vec := by rw [hst_init]; rfl
  have h_init_ws : h_init.watch_stk = h0.watch_stk := by rw [hst_init]; rfl
  have h_init_wc : h_init.wcap = h0.wcap := by rw [hst_init]; rfl
  have h_nlits_u64 : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    tr_bv64_shl1 (Nat.lt_trans
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv0 hb0.max_vars_lt) Nat.zero_lt_two)
      (by decide))
  by_cases hsz0 : sz = 0
  · have hend0 : off64 + sz64 = off64 :=
      BitVec.eq_of_toNat_eq (by
        rw [hend_nat, hoff_nat]; dsimp only [end_v]; rw [hsz0, Nat.add_zero])
    exact tl_sz0_exit hend0 (hQ true h_init ext_t vs0 R_ctx0 m_in hm6_t hrel_t
      (transLitFrame_of_hdrStep hst_init hdm0 hcl0) rfl hb_init hl_init hw_init hwat_init
      (fun h => Bool.noConfusion h) hcx_init (litMem_folded_to_arrSet hm_in))
  · have hsz_pos : 0 < sz := Nat.pos_of_ne_zero hsz0
    refine tl_while_break_3
      (fun failed red p_fin mb => ∃ h_c ext_c vs_c R_ctx_c,
        M6Geom hp ext_c ∧ M6ExtW2aRel ext_t ext_c ∧ red ≤ end_v - off ∧
        TransOuterInv F0 F_cur h_init vs0 src.toNat off p_fin.toNat end_v red h_c vs_c ∧
        (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
        Ctx hp h_c vs_c R_ctx_c ∧
        LitMem hp h_c vs_c R_ctx_c (array64 (hp - 2304#64) ext_c ⋆ R) mb)
      (fun _ _ p => end_v - p.toNat)
      (fun failed red p ml => ∃ h_l ext_l vs_l R_ctx_l,
        M6Geom hp ext_l ∧ M6ExtW2aRel ext_t ext_l ∧
        TransOuterInv F0 F_cur h_init vs0 src.toNat off p.toNat end_v red h_l vs_l ∧
        (failed = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
        Ctx hp h_l vs_l R_ctx_l ∧
        LitMem hp h_l vs_l R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) ml)
      ?_ ?_ ?_
    · intro _ failed red p_fin mb hBrkI
      exact tl_elim_ex4 hBrkI fun h_c ext_c vs_c R_ctx_c h =>
        tr_lit_post_wrap_wp (stop_early := stop_early) hCtx hAu hst_init
          h_init_wv h_init_ws hw_init hwat_init hdm0 hcl0 h_init_dm h_init_cl h_init_cv
          h_init_wl hsrc_lt rfl rfl rfl hend_le_wlen hoff_nat hend_nat h.2.2.1 h.1
          hrel_t h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 hQ
    · intro B L failed red p ml hB hL hLpI
      refine tl_elim_ex4 hLpI fun h_l ext_l vs_l R_ctx_l hI => ?_
      have hm6_l := hI.1; have hrel_l := hI.2.1; have hto_l := hI.2.2.1
      have hfail_l := hI.2.2.2.1; have hcx_l := hI.2.2.2.2.1; have hml := hI.2.2.2.2.2
      have hb_l := hto_l.base
      have hst_l := hb_l.hdr_step
      have h_l_val : h_l.values = h0.values :=
        (by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl : h_l.values = h_init.values).trans
          h_init_val
      have h_l_trl : h_l.trail = h0.trail :=
        (by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl : h_l.trail = h_init.trail).trans
          h_init_trl
      have h_l_wv : h_l.watch_vec = h0.watch_vec :=
        (by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl :
          h_l.watch_vec = h_init.watch_vec).trans h_init_wv
      have h_l_ws : h_l.watch_stk = h0.watch_stk :=
        (by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl :
          h_l.watch_stk = h_init.watch_stk).trans h_init_ws
      have h_l_wc : h_l.wcap = h_init.wcap := by rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
      have h_l_cv : h_l.cur_vars = h_init.cur_vars := hb_l.cur_vars_eq
      have h_l_mv : h_l.max_vars = h_init.max_vars := by
        rw [TransLitHdrStep] at hst_l; rw [hst_l]; rfl
      have h_red_end : red ≤ end_v - off :=
        Nat.le_trans hto_l.red_le (Nat.sub_le_sub_right hto_l.p_le_end off)
      have hBrkHere := hB failed red p ml
        ⟨h_l, ext_l, vs_l, R_ctx_l, hm6_l, hrel_l, h_red_end, hto_l, hfail_l, hcx_l, hml⟩
      have hp_wc : p.toNat < (off64 + sz64).toNat → failed = false →
          p.toNat < vs_l.watch_stk.length := fun hlt _ =>
        (hb_l.lens .watch_stk (by decide)).symm ▸
          Nat.lt_of_lt_of_le (hend_nat ▸ hlt) (Nat.le_trans hb_l.end_le_wlen hb_l.bounds.wlen_le)
      refine tl_outer_dispatch h_l_ws.symm hml hBrkHere hp_wc
        (fun hlt hf => watchSliceOk_ne_sentinel hto_l.src_rem
          (Nat.sub_pos_of_lt (hend_nat ▸ hlt)) (List.getElem?_eq_getElem (hp_wc hlt hf)))
        (fun hlt hf hfl0 _ => by
          have hp_lt : p.toNat < end_v := hend_nat ▸ hlt
          have hp_wcap : p.toNat < h_l.wcap.toNat :=
            Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hb_l.end_le_wlen hb_l.bounds.wlen_le)
          have hp2_bv : (p + 2#64).toNat = p.toNat + 2 := tr_bv64_add2 (Nat.lt_trans
            (Nat.add_lt_add_right (Nat.lt_trans hp_wcap hb_l.bounds.wcap_lt) 2) (by decide))
          have hlg := hto_l.skip_large hp_lt (List.getElem?_eq_getElem (hp_wc hlt hf)) hfl0
          exact hL failed red (p + 2#64) ml (hp2_bv.symm ▸ tl_sub_add2 hp_lt)
            ⟨h_l, ext_l, vs_l, R_ctx_l, hm6_l, hrel_l, hp2_bv.symm ▸ hlg.2, hfail_l, hcx_l, hml⟩)
        fun hlt hf hfl_ne => ?_
      have hp_lt : p.toNat < end_v := hend_nat ▸ hlt
      have hp_wcap : p.toNat < h_l.wcap.toNat :=
        Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hb_l.end_le_wlen hb_l.bounds.wlen_le)
      have hp1_bv : (p + 1#64).toNat = p.toNat + 1 := tr_bv64_add1 (Nat.lt_trans
        (Nat.add_lt_add_right (Nat.lt_trans hp_wcap hb_l.bounds.wcap_lt) 1) (by decide))
      let w0 := vs_l.watch_stk[p.toNat]'(hp_wc hlt hf)
      have hw0_get : vs_l.watch_stk[p.toNat]? = some w0 := List.getElem?_eq_getElem (hp_wc hlt hf)
      let dst := w0 &&& 0x7FFFFFFF#32
      have hsb := hto_l.skip_bin hp_lt hw0_get hfl_ne
      have hdst_lt0 : dst.toNat < 2 * h0.cur_vars.toNat := h_init_cv ▸ h_l_cv ▸ hsb.2.1
      have hto_skip := hsb.2.2.2
      have hvl_l : vs_l.values.length = 2 * h0.max_vars.toNat :=
        h_init_mv ▸ h_l_mv ▸ hb_l.lens .values (by decide)
      have hdst_vlen : dst.toNat < vs_l.values.length :=
        hvl_l.symm ▸ Nat.lt_of_lt_of_le hdst_lt0 (Nat.mul_le_mul_left 2 hcv0)
      have hsrc_z : vs_l.values[src.toNat]?.getD 0#8 = 0#8 := hb_l.values_eq ▸ hsrc0
      have hinit := TransUnrollInv.init hw_init hb_l.bounds hb_l.lens hb_l.values_eq
        hb_l.trail_end_eq h_l_cv (h_l_cv.symm ▸ h_init_cv.symm ▸ hsrc_lt) hsrc_z
      have hnot_src_lt0 : (src ^^^ 1#32).toNat < vs_l.values.length := by
        rw [tr_bv32_xor1, hvl_l]
        exact Nat.lt_of_lt_of_le (tl_xor1_lt hsrc_lt) (Nat.mul_le_mul_left 2 hcv0)
      have hsrc_lt0 : src.toNat < vs_l.values.length :=
        hvl_l.symm ▸ Nat.lt_of_lt_of_le hsrc_lt (Nat.mul_le_mul_left 2 hcv0)
      have hsaved_trl : h_l.trail_end.toNat < vs_l.trail.length :=
        (hb_l.lens .trail (by decide)).symm ▸ Nat.lt_of_lt_of_le hinit.1 hb_l.bounds.cur_vars_le
      refine tl_bin_guard_init h_l_val.symm h_l_trl.symm (h_nlits_u64.symm ▸ hdst_lt0) hdst_vlen
        hnot_src_lt0 hsrc_lt0 hsaved_trl hml
        (hL failed red (p + 1#64) ml (hp1_bv.symm ▸ tl_sub_succ hp_lt)
          ⟨h_l, ext_l, vs_l, R_ctx_l, hm6_l, hrel_l, hp1_bv.symm ▸ hto_skip, hfail_l, hcx_l, hml⟩)
        fun hdst_gt _ m_b0 hm_b0 => ?_
      refine tl_while_4
        (fun _ _ qhb _ => h_l.cur_vars.toNat - qhb.toNat)
        (fun fb _ qhb _ mb => ∃ h_b vs_b,
          TransUnrollInv F0 F_cur h_init vs0 h_l vs_l src.toNat h_l.trail_end.toNat h_b vs_b ∧
          h_l.trail_end.toNat ≤ qhb.toNat ∧ qhb.toNat ≤ h_b.trail_end.toNat ∧
          h_l.trail_end.toNat < h_b.trail_end.toNat ∧
          (fb = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
          LitMem hp h_b vs_b R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) mb)
        (fun Jlp hJlp => head_wp_jump rfl rfl
          (hJlp failed 0#64 h_l.trail_end false m_b0
            ⟨_, _, hinit.2.1, Nat.le_refl _, Nat.le_of_lt hinit.2.2, hinit.2.2, hfail_l, hm_b0⟩))
        ?_
      intro Jlp fb tb qhb hb_hit mb hBfsI ihbfs
      refine tl_elim_ex2 hBfsI fun h_b vs_b hBI => ?_
      have hu_b := hBI.1; have hqh_ge := hBI.2.1; have hqh_le := hBI.2.2.1
      have hte_gt := hBI.2.2.2.1; have hfail_b := hBI.2.2.2.2.1; have hm_b := hBI.2.2.2.2.2
      refine wp_join0 (fun mc =>
          LitMem hp h_b vs_b R_ctx_l (array64 (hp - 2304#64) ext_l ⋆ R) mc) ?_ ?_
      · intro _ mc hmc
        refine tl_add_ticks_ant_sz hTicks hm6_l hmc fun m_u hm_u => ?_
        let ext_tk := Spec.Tiers.addTicksExt h_b.switched h_b.probing h_b.stable ext_l tb
        let as_new := if h_b.ant_sz > tb then h_b.ant_sz - tb else 0#64
        let h_l' := (Spec.Tiers.addTicksHdr h_l tb).set_ant_sz as_new
        let h_c' := (Spec.Tiers.addTicksHdr h_b tb).set_ant_sz as_new
        have hm6_tk : M6Geom hp ext_tk := m6Geom_addTicksExt hm6_l
        have hrel_tk : M6ExtW2aRel ext_t ext_tk :=
          m6ExtW2aRel_trans hrel_l
            (m6ExtW2aRel_addTicksExt h_b.switched h_b.probing h_b.stable ext_l tb)
        have h_l'_step : TransLitHdrStep h_l h_l' :=
          transLitHdrStep_trans (transLitHdrStep_addTicksHdr h_l tb)
            (transLitHdrStep_ant_sz _ as_new)
        have h_l'_val : h_l'.values = h0.values := by rw [h_l'_step]; exact h_l_val
        have h_l'_trl : h_l'.trail = h0.trail := by rw [h_l'_step]; exact h_l_trl
        have h_l'_stk : h_l'.watch_stk = h0.watch_stk := by rw [h_l'_step]; exact h_l_ws
        have h_l'_wc : h_l'.wcap = h_init.wcap := by rw [h_l'_step]; exact h_l_wc
        have h_l'_cv : h_l'.cur_vars = h_init.cur_vars := by rw [h_l'_step]; exact h_l_cv
        have h_l'_mv : h_l'.max_vars = h_init.max_vars := by rw [h_l'_step]; exact h_l_mv
        have hto_l' := transOuterInv_hdrStep hst_l h_l'_step hto_l
        have hto_skip' := transOuterInv_hdrStep hst_l h_l'_step hto_skip
        have hu_u := transUnrollInv_addTicks_ant_sz tb as_new hu_b
        have h_c'_te : h_c'.trail_end = h_b.trail_end := tl_addTicks_trail_end h_b tb
        have hte_l' : h_l'.trail_end = h_l.trail_end := tl_addTicks_trail_end h_l tb
        have hcx_l' : Ctx hp h_l' vs_l R_ctx_l := hCtx.hdr_step h_l'_step hcx_l
        refine wp_while_state0 (α := Nat) id
          (fun d mr => ∃ h_r vs_r, d = h_r.trail_end.toNat - h_l.trail_end.toNat ∧
            h_l.trail_end.toNat ≤ h_r.trail_end.toNat ∧
            TransUnrollInv F0 F_cur h_init vs0 h_l' vs_l src.toNat h_l.trail_end.toNat h_r vs_r ∧
            LitMem hp h_r vs_r R_ctx_l (array64 (hp - 2304#64) ext_tk ⋆ R) mr)
          (fun Ju hJu => head_wp_jump rfl rfl
            (hJu _ m_u ⟨h_c', vs_b, rfl, h_c'_te ▸ Nat.le_of_lt hte_gt, hu_u, hm_u⟩))
          ?_
        intro Ju d mr hUnrI ihu
        refine tl_elim_ex2 hUnrI fun h_r vs_r hU => ?_
        have hd_eq := hU.1; have hle := hU.2.1; have hu_r := hU.2.2.1; have hmr := hU.2.2.2
        have h_r_val : h_r.values = h0.values := by rw [hu_r.hdr_eq]; exact h_l'_val
        have h_r_trl : h_r.trail = h0.trail := by rw [hu_r.hdr_eq]; exact h_l'_trl
        refine tl_unroll_step h_r_trl.symm h_r_val.symm hmr (fun hgt => by
          obtain ⟨hidx, hul_lt, hnot_lt, hte1, hu_r'⟩ :=
            tr_lit_unroll_step_eq (h_pre := h_l') hw_init hto_l'.base.values_eq h_l'_cv
              hto_l'.base.bounds hu_r hgt
          have h_te_r' :
              (h_r.set_trail_end (h_r.trail_end - 1#64)).trail_end.toNat =
                h_r.trail_end.toNat - 1 := hte1
          refine ⟨hidx, hul_lt, hnot_lt, fun m3 hm3 =>
            ihu _ m3 (by rw [hd_eq, h_te_r']; exact tl_sub1_sub_lt hgt)
              ⟨_, _, rfl, by rw [h_te_r']; exact Nat.le_sub_one_of_lt hgt, hu_r', hm3⟩⟩)
          fun hle_te => ?_
        have hte_eq : h_r.trail_end = h_l'.trail_end :=
          hte_l'.symm ▸ BitVec.eq_of_toNat_eq (Nat.le_antisymm hle_te hle)
        have hr_eq : h_r = h_l' := by rw [hu_r.hdr_eq, hte_eq]; rfl
        have hvs_r_eq := tr_unroll_done_arrVals_eq hto_l'.base.lens hu_r hte_eq
        have htrl_r_len : vs_r.trail.length = vs_l.trail.length := by
          have hmv_r : h_r.max_vars = h_l.max_vars := hr_eq ▸ h_l'_mv.trans h_l_mv.symm
          have h1 : vs_r.trail.length = h_l.max_vars.toNat := hmv_r ▸ hu_r.lens .trail (by decide)
          exact h1.trans (hb_l.lens .trail (by decide)).symm
        have hto_r :
            TransOuterInv F0 F_cur h_init vs0 src.toNat off p.toNat end_v red h_r vs_r :=
          hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_l' hte_eq
        have hto_skip_r :
            TransOuterInv F0 F_cur h_init vs0 src.toNat off (p.toNat + 1) end_v red h_r vs_r :=
          hr_eq ▸ hvs_r_eq ▸ hu_r.done hto_skip' hte_eq
        have hcx_r : Ctx hp h_r vs_r R_ctx_l :=
          hr_eq ▸ hvs_r_eq ▸ hCtx.set_trail htrl_r_len hcx_l'
        have h_r_stk : h_r.watch_stk = h0.watch_stk := hr_eq ▸ h_l'_stk
        have h_r_wc : h_r.wcap = h_init.wcap := hr_eq ▸ h_l'_wc
        have hw0_get_r : vs_r.watch_stk[p.toNat]? = some w0 := by
          have : vs_r.watch_stk = vs_l.watch_stk := by rw [hvs_r_eq]; rfl
          rw [this]; exact hw0_get
        refine tl_del_phase hDel
          (fun r' h_f vs_f R_ctx_f =>
            TransOuterInv F0 F_cur h_init vs0 src.toNat off (p.toNat + 1) end_v r' h_f vs_f ∧
            Ctx hp h_f vs_f R_ctx_f)
          h_r_stk.symm rfl hmr
          (fun r' h_f vs_f R_ctx_f mf ⟨hto_f, hcx_f⟩ hmf =>
            ⟨hB fb r' (p + 1#64) mf
              ⟨h_f, ext_tk, vs_f, R_ctx_f, hm6_tk, hrel_tk,
                Nat.le_trans hto_f.red_le (Nat.sub_le_sub_right hto_f.p_le_end off),
                hp1_bv.symm ▸ hto_f, hfail_b, hcx_f, hmf⟩,
             hL fb r' (p + 1#64) mf (hp1_bv.symm ▸ tl_sub_succ hp_lt)
              ⟨h_f, ext_tk, vs_f, R_ctx_f, hm6_tk, hrel_tk,
                hp1_bv.symm ▸ hto_f, hfail_b, hcx_f, hmf⟩⟩)
          (fun _ => ⟨hto_skip_r, hcx_r⟩)
          fun _ => ⟨hto_r.base.bounds, hto_r.base.lens,
            fun hdl => hto_r.base.other_bounds dst.toNat hdl (Nat.ne_of_gt hdst_gt),
            hcx_r, fun wvec' wstk' wu' R_ctx' _ hl_del hws' hows' hout' hsl' hsub_l' hcx_del _ => by
              let h_del := h_r.set_wusable wu'
              let vs_del := (vs_r.set .watch_vec wvec').set .watch_stk wstk'
              have h_flg_len : vs_del.flags.length = h_r.max_vars.toNat :=
                hl_del .flags (by decide)
              have h_wstk_len : vs_del.watch_stk.length = h_init.wcap.toNat :=
                h_r_wc ▸ hl_del .watch_stk (by decide)
              have h_r_cv : h_r.cur_vars = h_init.cur_vars := hto_r.base.cur_vars_eq
              have h_src_sh : src.toNat / 2 < vs_del.flags.length := by
                rw [h_flg_len]
                exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (h_r_cv ▸ h_init_cv ▸ hsrc_lt)
                  (Nat.mul_le_mul_left 2 hto_r.base.bounds.cur_vars_le))
              have h_dst_sh : dst.toNat / 2 < vs_del.flags.length := by
                rw [h_flg_len]
                exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (h_r_cv ▸ h_init_cv ▸ hdst_lt0)
                  (Nat.mul_le_mul_left 2 hto_r.base.bounds.cur_vars_le))
              have hp_lt_wc : p.toNat < h_init.wcap.toNat :=
                Nat.lt_of_lt_of_le hp_lt
                  (Nat.le_trans hto_r.base.end_le_wlen (h_r_wc ▸ hto_r.base.bounds.wlen_le))
              let fl1 := vs_del.flags.set (src.toNat / 2)
                ((vs_del.flags[src.toNat / 2]'h_src_sh) ||| 16#32)
              let fl2 := fl1.set (dst.toNat / 2)
                ((fl1[dst.toNat / 2]'(List.length_set.symm ▸ h_dst_sh)) ||| 16#32)
              have hfl2_len : fl2.length = vs_del.flags.length :=
                List.length_set.trans List.length_set
              exact ⟨h_src_sh, h_dst_sh, h_wstk_len.symm ▸ hp_lt_wc,
                tr_lit_del_side_and_tomb_eq (wu' := wu') (tc' := h_del.trans_cnt + 1#64)
                  hp_lt (h_r_wc.symm ▸ hp_lt_wc) (h_r_cv.symm ▸ h_init_cv.symm ▸ hsrc_lt)
                  (h_r_cv.symm ▸ h_init_cv.symm ▸ hdst_lt0) (Nat.ne_of_gt hdst_gt) ⟨rfl, rfl⟩
                  hw0_get_r hfl_ne hto_r hl_del
                  (hfl2_len.trans (h_flg_len.trans (hto_r.base.lens .flags (by decide)).symm))
                  (hws' (h_r_cv.symm ▸ h_init_cv.symm ▸ hdst_lt0)) hows' hout'
                  (hsl' F_cur) (hsub_l' F_cur),
                hCtx.hdr_step (h := h_del) (h' := h_del.set_trans_cnt (h_del.trans_cnt + 1#64)) rfl
                  (hCtx.set_watch_stk (ws' := wstk'.set p.toNat 0xFFFFFFFF#32) List.length_set
                    (hCtx.set_flags hfl2_len hcx_del))⟩⟩
      · intro Jex hJex
        exact tl_eq4_subst (P := fun v wv ws t => wp Γ Q X (trLitBfsExpr Val Cont (Jlp, ())
            (Jex, ()) (hp, src, stop_early, ()) v wv ws t (h0.cur_vars <<< (1 : Nat), ())
            (failed, BitVec.ofNat 64 red, p, ()) (dst, ()) (fb, tb, qhb, hb_hit, ())) mb)
          h_l_val h_l_wv h_l_ws h_l_trl
          (tr_lit_bfs_wp (stop_early := stop_early) (ticks_b := tb) (qhead_b := qhb)
            (hit_b := hb_hit) hw_init h_init_cl (h_init_cv ▸ hsrc_lt) hto_l
            (h_init_cv ▸ h_nlits_u64) hu_b hqh_ge hqh_le hte_gt hfail_b hm_b (fun _ => hJex)
            ihbfs)
    · intro B L _ hL
      refine head_wp_jump rfl rfl (hL false 0 off64 m_in
        ⟨h_init, ext_t, vs0, R_ctx0, hm6_t, m6ExtW2aRel_refl ext_t, ?_,
          (fun h => Bool.noConfusion h), hcx_init, hm_in⟩)
      rw [hoff_nat]
      exact TransOuterInv.init hb_init hl_init hw_init hwat_init h_init_dm
        (h_init_cv ▸ hsrc_lt) hsz_pos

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
      tl_emp_ins hm, fun ok h' ext' vs' R' m' hf hm6' hrel ha hb' hl' hw' hwat' hu hc' hm' => ?_⟩
  exact hQ ok h' ext' vs' m' hf hm6' hrel ha hb' hl' hw' hwat' hu (tl_emp_del (hc' ▸ hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
