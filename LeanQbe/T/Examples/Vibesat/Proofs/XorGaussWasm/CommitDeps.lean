/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.MemLemmas

/-!
# Framing Adapters & Pure Helpers for `vibesat_commit_vxg1`
(`Proofs.XorGaussWasm.CommitDeps`)

Adapts `Kissat.Spec.Clause.{assignUnitSpec, addBinTopSpec, newClauseSpec}` from their
small `ArrSet` footprints (`14`, `10`, `6` arrays) to `SearchPrepMem` (`39` arrays + `M6HdrExt`)
and `XgHdrInv`, plus pure BitVec/XOR helpers for `CommitCases` and `vibesat_commit_vxg1`
(`0` `Proof.*` imports, `0` hub imports, `0` `public section`, `framecalc.check = true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

/-! ## 1. Pure BitVec & XOR Materialization Helpers -/

public theorem trunc16_rdU16At_toNat (wmem : List UInt8) (off : Nat) :
    (BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem off))).toNat =
      (rdU16At wmem off).toNat := by
  unfold rdU16At
  have h0 : (rdU8 wmem off).toNat < 256 := (rdU8 wmem off).toNat_lt
  have h1 : (rdU8 wmem (off + 1)).toNat < 256 := (rdU8 wmem (off + 1)).toNat_lt
  have hlt : (BitVec.ofNat 32 ((rdU8 wmem off).toNat + 256 * (rdU8 wmem (off + 1)).toNat)).toNat <
      65536 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  change (BitVec.setWidth 32 (BitVec.setWidth 16
    (BitVec.ofNat 32 ((rdU8 wmem off).toNat + 256 * (rdU8 wmem (off + 1)).toNat)))).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega)]

public theorem pairwise_lt_len_le {xs : List Nat} {n : Nat}
    (hp : xs.Pairwise (· < ·)) (hlt : ∀ v ∈ xs, v < n) : xs.length ≤ n := by
  suffices ∀ lo (xs : List Nat), xs.Pairwise (· < ·) → (∀ v ∈ xs, lo ≤ v ∧ v < n) →
      xs.length ≤ n - lo by
    exact this 0 xs hp (fun v hv => ⟨Nat.zero_le _, hlt v hv⟩)
  intro lo xs hpx hbounds
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpx with ⟨hx, hpx'⟩
    have hlo : lo ≤ x := (hbounds x (by simp)).1
    have hxn : x < n := (hbounds x (by simp)).2
    have ih' := ih (x + 1) hpx'
      (fun v hv => ⟨by have := hx v hv; omega, (hbounds v (by simp [hv])).2⟩)
    simp; omega

public theorem bv32_shl1_lor_bit (v b : BitVec 32) (hv : v.toNat < 2 ^ 30) (hb : b.toNat ≤ 1) :
    ((v <<< 1) ||| b).toNat = 2 * v.toNat + b.toNat := by
  have hb01 : b = 0#32 ∨ b = 1#32 := by
    by_cases h0 : b.toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simp; omega))
  have hshl : (v <<< 1).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have hlor : (2 * v.toNat) ||| b.toNat = 2 * v.toNat + b.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or]
      rcases hb01 with rfl | rfl <;> simp [Nat.testBit_zero]
    | succ i =>
      have hbs : b.toNat.testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i); rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_or, hbs, Bool.or_false]
      rcases hb01 with rfl | rfl
      · simp
      · rw [Nat.testBit_succ, Nat.testBit_succ, show (1#32).toNat = 1 from rfl,
          show (2 * v.toNat + 1) / 2 = v.toNat by omega,
          show (2 * v.toNat) / 2 = v.toNat by omega]
  rw [BitVec.toNat_or, hshl, hlor]

public theorem commitStep_outK1_sound {F_cur : List (List Nat)}
    {rhs : BitVec 8} {v0 : BitVec 32}
    (hrhs : rhs.toNat ≤ 1) (hv0 : v0.toNat < 2 ^ 30)
    (hxs : XorVarsSound (cnfOfClauses F_cur) [v0.toNat] (rhs == 1#8)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1#32)).toNat]) := by
  have he := entails_unit_of_xorVarsSound hxs
  have hbit : (BitVec.ofNat 32 rhs.toNat ^^^ 1#32).toNat ≤ 1 := by
    by_cases h0 : rhs = 0#8
    · subst h0; simp
    · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
        have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        simp; omega)
      subst h1; simp
  rw [bv32_shl1_lor_bit v0 _ hv0 hbit]
  by_cases h0 : rhs = 0#8
  · subst h0; simpa [mkLit] using he
  · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
      have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp; omega)
    subst h1; simpa [mkLit] using he

public theorem commitStep_outK2_sound {F_cur : List (List Nat)}
    {v0 v1 : Nat} {rhs : BitVec 8}
    (hrhs : rhs.toNat ≤ 1) (hv0 : v0 < 2 ^ 30) (hv1 : v1 < 2 ^ 30)
    (hxs : XorVarsSound (cnfOfClauses F_cur) [v0, v1] (rhs == 1#8)) :
    let rBv : BitVec 32 := if rhs ≠ 0#8 then 0#32 else 1#32
    let rBv' : BitVec 32 := if rhs ≠ 0#8 then 1#32 else 0#32
    (cnfOfClauses F_cur).EntailsClause
        (cnfClause [((BitVec.ofNat 32 v0 <<< 1) ||| 0#32).toNat,
          ((BitVec.ofNat 32 v1 <<< 1) ||| rBv).toNat]) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [((BitVec.ofNat 32 v0 <<< 1) ||| 1#32).toNat,
          ((BitVec.ofNat 32 v1 <<< 1) ||| rBv').toNat]) := by
  have hbins := entails_bins_of_xorVarsSound hxs
  have hv0' : (BitVec.ofNat 32 v0).toNat = v0 := Nat.mod_eq_of_lt (by omega)
  have hv1' : (BitVec.ofNat 32 v1).toNat = v1 := Nat.mod_eq_of_lt (by omega)
  rw [bv32_shl1_lor_bit _ 0#32 (by omega) (by decide),
    bv32_shl1_lor_bit _ 1#32 (by omega) (by decide), hv0']
  by_cases h0 : rhs = 0#8
  · subst h0
    dsimp only
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 1#32 (by omega) (by decide),
      bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 0#32 (by omega) (by decide), hv1']
    simpa [mkLit] using hbins
  · have h1 : rhs = 1#8 := BitVec.eq_of_toNat_eq (by
      have : rhs.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      simp; omega)
    subst h1
    dsimp only
    simp only [ne_eq, BitVec.reduceEq, not_false_eq_true, ↓reduceIte]
    rw [bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 0#32 (by omega) (by decide),
      bv32_shl1_lor_bit (BitVec.ofNat 32 v1) 1#32 (by omega) (by decide), hv1']
    simpa [mkLit] using And.intro hbins.2 hbins.1

public theorem commitStep_mask_clause_eq {ovs : List Nat} {m : BitVec 32}
    {tmp : List (BitVec 32)} {k : Nat}
    (hk : ovs.length = k) (hvs : ∀ v ∈ ovs, v < 2 ^ 30) (htake : k ≤ tmp.length)
    (hvals : ∀ j < k, tmp[j]?.getD 0#32 =
      ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m >>> j) &&& 1#32))) :
    List.map BitVec.toNat (List.take k tmp) = xorMaskClause ovs m.toNat := by
  unfold xorMaskClause
  rw [hk]
  apply List.ext_getElem
  · simp [Nat.min_eq_left htake]
  · intro j hj1 hj2
    have hjk : j < k := by simp [Nat.min_eq_left htake] at hj1; exact hj1
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    have htmpj : tmp[j] = tmp[j]?.getD 0#32 := by
      have hj_len : j < tmp.length := by omega
      simp [List.getElem?_eq_getElem hj_len]
    rw [htmpj, hvals j hjk]
    have hovj : ovs[j]?.getD 0 < 2 ^ 30 := hvs _ (by
      have hj_ovs : j < ovs.length := by omega
      rw [List.getElem?_eq_getElem hj_ovs]; exact List.getElem_mem hj_ovs)
    have hb_le : ((m >>> j) &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]; omega
    have hbv : (BitVec.ofNat 32 (ovs[j]?.getD 0)).toNat = ovs[j]?.getD 0 :=
      Nat.mod_eq_of_lt (by omega)
    rw [bv32_shl1_lor_bit _ _ (by omega) hb_le, hbv]
    have hbit : ((m >>> j) &&& 1#32).toNat = (m.toNat >>> j) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
      simp [Nat.and_one_is_mod]
    rw [hbit]
    unfold mkLit
    rcases Nat.mod_two_eq_zero_or_one (m.toNat >>> j) with h0 | h1
    · simp [h0]
    · simp [h1]

public theorem maskParity_5_eq_of_lt {k m : Nat} (hk : k = 3 ∨ k = 4) (hm : m < 2 ^ k) :
    maskParity 5 m = maskParity k m := by
  have hfin : ∀ (k : Fin 5) (m : Fin 16), k.1 = 3 ∨ k.1 = 4 → m.1 < 2 ^ k.1 →
      maskParity 5 m.1 = maskParity k.1 m.1 := by decide
  rcases hk with rfl | rfl
  · exact hfin ⟨3, by omega⟩ ⟨m, by omega⟩ (Or.inl rfl) hm
  · exact hfin ⟨4, by omega⟩ ⟨m, by omega⟩ (Or.inr rfl) hm

public theorem xorMaskClause_vars_eq {vs : List Nat} {mask : Nat} :
    (xorMaskClause vs mask).map (· / 2) = vs := by
  unfold xorMaskClause mkLit
  apply List.ext_getElem
  · simp
  · intro i hi1 hi
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi, Option.getD_some]
    split <;> omega

public theorem xorMaskClause_lits_lt {vs : List Nat} {mask n : Nat}
    (hv : ∀ v ∈ vs, v < n) : ∀ l ∈ xorMaskClause vs mask, l < 2 * n := by
  unfold xorMaskClause mkLit
  intro l hl
  simp only [List.mem_map, List.mem_range] at hl
  rcases hl with ⟨j, hj, rfl⟩
  have hvn : vs[j]?.getD 0 < n := by
    rw [List.getElem?_eq_getElem hj]
    exact hv _ (List.getElem_mem hj)
  split <;> omega

/-! ## 2. `SearchPrepMem` Carving, Merging & `XgHdrInv` Maintenance -/

public theorem preprocessArrs_has_tmp_lits : ArrayFieldTag.tmp_lits ∈ preprocessArrs := by decide
public theorem assignUnitArrs_sub_preprocess : assignUnitArrs ⊆ preprocessArrs := by decide
public theorem addBinArrs_sub_preprocess : addBinArrs ⊆ preprocessArrs := by decide
public theorem newClauseArrs_sub_preprocess : newClauseArrs ⊆ preprocessArrs := by decide

/-- Carve out `h.tmp_lits` from `SearchPrepMem` for writing clause literals. -/
public theorem searchPrepMem_carve_tmp (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .tmp_lits) preprocessArrs_has_tmp_lits]
  simp only [arrAtom]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- Restore `SearchPrepMem` after updating only `vs.tmp_lits` to `tmp'`. -/
public theorem searchPrepMem_set_tmp {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp' ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    (SearchPrepMem hp h ext (vs.set .tmp_lits tmp') ⋆ R) m := by
  have hnot : ArrayFieldTag.tmp_lits ∉ preprocessArrs.erase .tmp_lits := by decide
  have hrest : ArrSet h (preprocessArrs.erase .tmp_lits) vs =
      ArrSet h (preprocessArrs.erase .tmp_lits) (vs.set .tmp_lits tmp') := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .tmp_lits := fun he => hnot (he ▸ ha)
    exact (ArrVals.get_set_ne vs hne tmp').symm
  have htl_eq : (vs.set .tmp_lits tmp').tmp_lits = tmp' := rfl
  rw [searchPrepMem_carve_tmp, htl_eq, ← hrest]
  exact sep_cast hm (by ac_rfl)

/-- `XgHdrInv` is preserved when replacing `vs.tmp_lits` with a same-length list `tmp'`. -/
public theorem xgHdrInv_set_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {tmp' : List (BitVec 32)}
    (hx : XgHdrInv F0 F_cur hp h ext vs) (hlen : tmp'.length = h.max_vars.toNat) :
    XgHdrInv F0 F_cur hp h ext (vs.set .tmp_lits tmp') :=
  { geom := hx.geom
    bounds := hx.bounds
    lens := fun a ha => by
      by_cases htl : a = .tmp_lits
      · subst htl; change tmp'.length = h.max_vars.toNat; exact hlen
      · rw [ArrVals.get_set_ne vs htl tmp']
        exact hx.lens a ha
    inv :=
      { witness :=
          { ext_sound := hx.inv.witness.ext_sound
            inconsistent_sound := hx.inv.witness.inconsistent_sound
            arena := hx.inv.witness.arena
            watches := hx.inv.witness.watches
            cur_level_le := hx.inv.witness.cur_level_le
            trail_lits_lt := hx.inv.witness.trail_lits_lt
            trail_vars_nodup := hx.inv.witness.trail_vars_nodup
            vals_domain := hx.inv.witness.vals_domain
            vals_neg_iff := hx.inv.witness.vals_neg_iff
            trail_vals_true := hx.inv.witness.trail_vals_true
            vals_pos_on_trail := hx.inv.witness.vals_pos_on_trail
            vals_lvl_le := hx.inv.witness.vals_lvl_le
            dec_earliest := hx.inv.witness.dec_earliest
            levels_inhabited := hx.inv.witness.levels_inhabited
            vals_level0_sound := hx.inv.witness.vals_level0_sound
            trail_pos_inv := hx.inv.witness.trail_pos_inv
            vals_level0_rsn_none := hx.inv.witness.vals_level0_rsn_none
            frame_trail_lt := hx.inv.witness.frame_trail_lt
            frame_trail_mono := hx.inv.witness.frame_trail_mono
            frame_trail_before_lt := hx.inv.witness.frame_trail_before_lt
            reason_inv := hx.inv.witness.reason_inv
            reason_lit_mem := hx.inv.witness.reason_lit_mem
            srch_ok := hx.inv.witness.srch_ok }
        watch_ok := hx.inv.watch_ok
        frame_dec_ok := hx.inv.frame_dec_ok
        marks_clear := hx.inv.marks_clear
        arena_nodup := hx.inv.arena_nodup
        last_learned := hx.inv.last_learned
        extend_len_le := hx.inv.extend_len_le
        dense_zero := hx.inv.dense_zero
        swp_sched_len_le := hx.inv.swp_sched_len_le }
    level0 := hx.level0 }

/-- Setting `h.inconsistent = 1#64` preserves `SearchHdrBounds`, `ArrLensOk`, `cur_level = 0`,
and `fuel` when `(cnfOfClauses F_cur).Unsat`. -/
public theorem xgHdrInv_set_inconsistent_bounds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) :
    let h' := h.set_inconsistent 1#64
    h.CfgEq h' ∧ SearchHdrBounds h' ∧ ArrLensOk h' preprocessArrs vs ∧
      h'.cur_level = 0#64 ∧ h'.fuel = h.fuel := by
  refine ⟨rfl, ?_, Kissat.Proofs.Search.arrLensOk_of_cfgEq rfl hx.lens, hx.level0, rfl⟩
  exact
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt
          arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt
          cur_vars_le := hx.bounds.dense.cur_vars_le
          arena_len_le := hx.bounds.dense.arena_len_le
          wlen_le := hx.bounds.dense.wlen_le
          trail_end_le := hx.bounds.dense.trail_end_le
          propagated_le := hx.bounds.dense.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le
      min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt
      nc_lt := hx.bounds.nc_lt
      bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt
      red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt
      scratch_cap_lt := hx.bounds.scratch_cap_lt }

private theorem searchPrepMem_carve_sub {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (sub : List ArrayFieldTag)
    (hsub : sub ⊆ preprocessArrs) (hnd : sub.Nodup) :
    SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ sub)) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.carve sub hsub preprocessArrs_nodup hnd]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem searchPrepMem_merge_sub {hp : BitVec 64} {h h' : FullHdr}
    {ext : List (BitVec 64)} {vs vs' : ArrVals} (sub : List ArrayFieldTag)
    (hsub : sub ⊆ preprocessArrs) (hnd : sub.Nodup) (hc : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    let vs'' := ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a
    (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ sub)) vs ⋆
        swpSchedRegion h)) =
      SearchPrepMem hp h' ext vs'' := by
  intro vs''
  have heq_sub : ∀ a ∈ sub, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ sub, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hset_in : ArrSet h' sub vs' = ArrSet h' sub vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (preprocessArrs.filter (· ∉ sub)) vs =
      ArrSet h' (preprocessArrs.filter (· ∉ sub)) vs'' := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have _ := hun
  unfold SearchPrepMem
  rw [← ArrSet.merge sub hsub preprocessArrs_nodup hnd, ← hset_in, ← hset_rest,
    ← (Kissat.Spec.Compact.CompactCfgCompat.of_cfgEq hc).swpSchedRegion_eq]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem arrLensOk_merge_sub {h h' : FullHdr} {vs vs' : ArrVals}
    (sub : List ArrayFieldTag) (hc : h.CfgEq h')
    (hl0 : ArrLensOk h preprocessArrs vs) (hl_sub : ArrLensOk h' sub vs') :
    let vs'' := ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a
    ArrLensOk h' preprocessArrs vs'' := by
  intro vs'' a ha
  by_cases hm : a ∈ sub
  · rw [Kissat.Proofs.Search.arrVals_merge_eq_left hm]; exact hl_sub a hm
  · rw [Kissat.Proofs.Search.arrVals_merge_eq_right hm, expectedArrLen_congr_hdr hc a]
    exact hl0 a ha

/-! ## 3. Framed `SearchPrepMem` Adapters for `Clause` Callees -/

private theorem coreWitnessInv_of_clauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (ht : ClauseTrailOk F0 F_cur h' vs')
    (hcl0 : h'.cur_level = 0#64)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  have hcl_nat : h'.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hnone : ∀ idx < h'.trail_end.toNat,
      vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => ht.level0_rsn_none idx hi (Nat.le_zero.mp (hcl_nat ▸ ht.lvl_le idx hi))
  { ext_sound := ht.ext_sound
    inconsistent_sound := ht.inconsistent_sound
    arena := hcv ▸ hal ▸ har ▸ hw.arena
    watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ har ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := ht.cur_level_le
    trail_lits_lt := ht.trail_lits_lt
    trail_vars_nodup := ht.trail_vars_nodup
    vals_domain := ht.vals_domain
    vals_neg_iff := ht.vals_neg_iff
    trail_vals_true := ht.trail_vals_true
    vals_pos_on_trail := ht.vals_pos_on_trail
    vals_lvl_le := ht.vals_lvl_le
    dec_earliest := ht.dec_earliest
    levels_inhabited := ht.levels_inhabited
    vals_level0_sound := ht.vals_level0_sound
    trail_pos_inv := ht.trail_pos_inv
    vals_level0_rsn_none := ht.vals_level0_rsn_none
    frame_trail_lt := ht.frame_trail_lt
    frame_trail_mono := ht.frame_trail_mono
    frame_trail_before_lt := ht.frame_trail_before_lt
    reason_inv := fun idx hi hne => absurd (hnone idx hi) hne
    reason_lit_mem := fun idx hi hne _ => absurd (hnone idx hi) hne
    srch_ok := hal ▸ har ▸ hw.srch_ok }

/-- Framed `kissat_assign_unit` call over `SearchPrepMem hp h ext vs ⋆ R`, preserving `XgHdrInv`. -/
public theorem prep_assignUnit_call {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_assign_unit" [i64, i32] [.bool] (hp, lit, ()) m
      (fun r m' => ∃ h' vs',
        h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.cur_level = 0#64 ∧ h'.fuel = h.fuel ∧
        XgHdrInv F0 F_cur hp h' ext vs' ∧
        (r.1 = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) ∧
        (SearchPrepMem hp h' ext vs' ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ assignUnitArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub assignUnitArrs assignUnitArrs_sub_preprocess
      Kissat.Proofs.Clause.assignUnitArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hok : AssignUnitOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le
      trail_end_le := hx.bounds.dense.trail_end_le
      propagated_le := hx.bounds.dense.propagated_le
      cur_level_lt := h.cur_level.isLt
      arr_lens := fun a ha => hx.lens a (assignUnitArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness }
  refine hAddU (hp, lit, ()) m _ _ ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ assignUnitArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, fun _ => hent, hm_c, fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
      qf' ql' vs' m' hpost hm' => ?_⟩
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  let vs'' := ArrVals.ofFn fun a => if a ∈ assignUnitArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ assignUnitArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ assignUnitArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) assignUnitArrs
      assignUnitArrs_sub_preprocess Kissat.Proofs.Clause.assignUnitArrs_nodup hcfg
      hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt
          arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt
          cur_vars_le := hpost.ok_post.cur_vars_le
          arena_len_le := hx.bounds.dense.arena_len_le
          wlen_le := hx.bounds.dense.wlen_le
          trail_end_le := hpost.ok_post.trail_end_le
          propagated_le := hpost.ok_post.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le
      min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt
      nc_lt := hx.bounds.nc_lt
      bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt
      red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt
      scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub assignUnitArrs hcfg hx.lens hpost.ok_post.arr_lens
  have htr'' : ClauseTrailOk F0 F_cur h' vs'' :=
    have hv : vs''.values = vs'.values := heq_sub .values (by decide)
    have hl : vs''.level = vs'.level := heq_sub .level (by decide)
    have hr : vs''.reason = vs'.reason := heq_sub .reason (by decide)
    have ht : vs''.trail = vs'.trail := heq_sub .trail (by decide)
    have htp : vs''.trail_pos = vs'.trail_pos := heq_sub .trail_pos (by decide)
    have hft : vs''.frame_trail = vs'.frame_trail := heq_sub .frame_trail (by decide)
    have ht0 := hpost.ok_post.trail_ok
    { ext_sound := ht0.ext_sound, inconsistent_sound := ht0.inconsistent_sound
      cur_level_le := ht0.cur_level_le, trail_lits_lt := ht ▸ ht0.trail_lits_lt
      trail_vars_nodup := ht ▸ ht0.trail_vars_nodup, vals_domain := hv ▸ ht0.vals_domain
      vals_neg_iff := hv ▸ ht0.vals_neg_iff
      trail_vals_true := hv ▸ ht ▸ ht0.trail_vals_true
      vals_pos_on_trail := hv ▸ hl ▸ ht ▸ ht0.vals_pos_on_trail
      vals_lvl_le := hv ▸ hl ▸ ht0.vals_lvl_le
      dec_earliest := ht ▸ hl ▸ hr ▸ ht0.dec_earliest
      levels_inhabited := ht ▸ hl ▸ ht0.levels_inhabited
      vals_level0_sound := hv ▸ hl ▸ ht0.vals_level0_sound
      trail_pos_inv := ht ▸ htp ▸ ht0.trail_pos_inv
      vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ ht0.vals_level0_rsn_none
      frame_trail_lt := hft ▸ ht0.frame_trail_lt
      frame_trail_mono := hft ▸ ht0.frame_trail_mono
      frame_trail_before_lt := hft ▸ ht ▸ hl ▸ ht0.frame_trail_before_lt }
  have har'' : vs''.arena = vs.arena := heq_out .arena (by decide)
  have hwv'' : vs''.watch_vec = vs.watch_vec := heq_out .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs.watch_stk := heq_out .watch_stk (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs.glue_used := heq_out .glue_used (by decide)
  have hcw'' := coreWitnessInv_of_clauseTrailOk hx.inv.witness htr'' hpost.cur_level_zero
    rfl rfl rfl rfl har'' hwv'' hws''
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom
      bounds := hb'
      lens := hl'
      inv :=
        { witness := hcw''
          watch_ok := Kissat.Proofs.Dense.denseWatchLargeOk_congr hx.inv.watch_ok rfl rfl rfl rfl
            har'' hwv'' hws''
          frame_dec_ok := searchFrameDecOk_of_zero hpost.cur_level_zero vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          extend_len_le := hx.inv.extend_len_le
          dense_zero := hx.inv.dense_zero
          swp_sched_len_le := hgu'' ▸ hx.inv.swp_sched_len_le }
      level0 := hpost.cur_level_zero }
  exact ⟨h', vs'', hcfg, rfl, hpost.cur_level_zero, rfl, hx',
    fun hf => hpost.on_false_lt hlit hf, hm''⟩

private theorem watchSliceOk_binExtend_aux {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hpre : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) :
    ∀ d,
      (∀ k, rem ≤ k → k < rem + d → ∃ w0 : BitVec 32,
        wstk'[p' + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      WatchSliceOk F_cur cv al ar wstk' lit p' (rem + d)
  | 0, _ => by simpa using Kissat.Proofs.Clause.watchSliceOk_relocate_refs (fun _ hr => hr) hpre hs
  | d + 1, htail => by
    have ih := watchSliceOk_binExtend_aux hs hpre d (fun k hk1 hk2 => htail k hk1 (by omega))
    obtain ⟨w0, hw0, hhi, hne, hlt, hent⟩ := htail (rem + d) (by omega) (by omega)
    rw [show rem + (d + 1) = (rem + d) + 1 by omega]
    exact Kissat.Proofs.Clause.watchSliceOk_append_bin (fun _ _ => rfl) ih hw0 hhi hne hlt hent

private theorem watchesInv_of_watchBinExtendOk {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals}
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hwe : WatchBinExtendOk F_cur h vs vs')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (har : vs'.arena = vs.arena) :
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
  refine ⟨hlay, fun l hl => ?_⟩
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  obtain ⟨hsz, hpre, htail⟩ := hwe l hl0
  have hsz_eq : watchSize vs.watch_vec l + (watchSize vs'.watch_vec l - watchSize vs.watch_vec l) =
      watchSize vs'.watch_vec l := by omega
  rw [hcv, hal, har, ← hsz_eq]
  exact watchSliceOk_binExtend_aux (hwat.slices l hl0) hpre _
    fun k hk1 hk2 => by
      obtain ⟨w0, hw0, hhi, hne, hlt, hent⟩ := htail k hk1 (hsz_eq ▸ hk2)
      exact ⟨w0, hw0, hhi, hne, hlt, hent⟩

/-- Framed `kissat_new_binary_clause` call over `SearchPrepMem hp h ext vs ⋆ R`,
preserving `XgHdrInv`. -/
public theorem prep_addBin_call {Γ : Env}
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b : BitVec 32}
    (hent : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_new_binary_clause" [i64, i32, i32] [i64] (hp, a, b, ()) m
      (fun r m' => ∃ h' vs',
        h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.cur_level = 0#64 ∧ h'.fuel = h.fuel ∧
        (r.1 = 0#64 ∨ r.1 = 1#64 ∨ r.1 = 2#64 ∨ r.1 = 20#64) ∧
        (r.1 = 20#64 → F0.Unsat) ∧
        XgHdrInv F0 F_cur hp h' ext vs' ∧
        (SearchPrepMem hp h' ext vs' ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ addBinArrs)) vs ⋆ swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub addBinArrs addBinArrs_sub_preprocess
      Kissat.Proofs.Clause.addBinArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hwt : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hx.inv.witness.watches
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hmw
  have hok : AddBinOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt
      wcap_lt := hx.bounds.dense.wcap_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le
      wlen_le := hx.bounds.dense.wlen_le
      trail_end_le := hx.bounds.dense.trail_end_le
      propagated_le := hx.bounds.dense.propagated_le
      cur_level_zero := hx.level0
      arr_lens := fun a ha => hx.lens a (addBinArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness
      layout := hwt.layout }
  refine hAddB (hp, a, b, ()) m _ _ ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ addBinArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, ⟨F_cur, h.arena_len.toNat, vs.arena, hx.inv.witness.watches⟩, hent, hm_c,
    fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
      vs' m' hpost hm' => ?_⟩
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  let vs'' := ArrVals.ofFn fun a => if a ∈ addBinArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ addBinArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ addBinArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) addBinArrs
      addBinArrs_sub_preprocess Kissat.Proofs.Clause.addBinArrs_nodup hcfg hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt
          arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt
          cur_vars_le := hpost.ok.cur_vars_le
          arena_len_le := hx.bounds.dense.arena_len_le
          wlen_le := hpost.ok.wlen_le
          trail_end_le := hpost.ok.trail_end_le
          propagated_le := hpost.ok.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le
      min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt
      nc_lt := hx.bounds.nc_lt
      bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt
      red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt
      scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub addBinArrs hcfg hx.lens hpost.ok.arr_lens
  have hft_eq : vs''.frame_trail = vs'.frame_trail :=
    (heq_out .frame_trail (by decide)).trans (hpost.unowned_eq .frame_trail (by decide)).symm
  have htr'' : ClauseTrailOk F0 F_cur h' vs'' :=
    have hv : vs''.values = vs'.values := heq_sub .values (by decide)
    have hl : vs''.level = vs'.level := heq_sub .level (by decide)
    have hr : vs''.reason = vs'.reason := heq_sub .reason (by decide)
    have ht : vs''.trail = vs'.trail := heq_sub .trail (by decide)
    have htp : vs''.trail_pos = vs'.trail_pos := heq_sub .trail_pos (by decide)
    have ht0 := hpost.ok.trail_ok
    { ext_sound := ht0.ext_sound, inconsistent_sound := ht0.inconsistent_sound
      cur_level_le := ht0.cur_level_le, trail_lits_lt := ht ▸ ht0.trail_lits_lt
      trail_vars_nodup := ht ▸ ht0.trail_vars_nodup, vals_domain := hv ▸ ht0.vals_domain
      vals_neg_iff := hv ▸ ht0.vals_neg_iff
      trail_vals_true := hv ▸ ht ▸ ht0.trail_vals_true
      vals_pos_on_trail := hv ▸ hl ▸ ht ▸ ht0.vals_pos_on_trail
      vals_lvl_le := hv ▸ hl ▸ ht0.vals_lvl_le
      dec_earliest := ht ▸ hl ▸ hr ▸ ht0.dec_earliest
      levels_inhabited := ht ▸ hl ▸ ht0.levels_inhabited
      vals_level0_sound := hv ▸ hl ▸ ht0.vals_level0_sound
      trail_pos_inv := ht ▸ htp ▸ ht0.trail_pos_inv
      vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ ht0.vals_level0_rsn_none
      frame_trail_lt := hft_eq ▸ ht0.frame_trail_lt
      frame_trail_mono := hft_eq ▸ ht0.frame_trail_mono
      frame_trail_before_lt := hft_eq ▸ ht ▸ hl ▸ ht0.frame_trail_before_lt }
  have hwv'' : vs''.watch_vec = vs'.watch_vec := heq_sub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := heq_sub .watch_stk (by decide)
  have har'' : vs''.arena = vs.arena := heq_out .arena (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [hgu'', hpost.glue_used_23_eq]
  have hwe'' : WatchBinExtendOk F_cur h vs vs'' := fun l hl => by
    rw [hwv'', hws'']
    exact hpost.watch_ext l hl
  have hlay'' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs''.watch_vec vs''.watch_stk := by
    rw [hwv'', hws'']
    exact hpost.ok.layout
  have hwt'' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs''.arena vs''.watch_vec vs''.watch_stk :=
    watchesInv_of_watchBinExtendOk hwt hlay'' hwe'' rfl rfl har''
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hwt''
  have hdw'' : DenseWatchLargeOk h' vs'' :=
    Kissat.Proofs.Clause.watchBinExtendOk_denseWatchLargeOk hwt hx.inv.watch_ok hwe'' rfl rfl
      rfl hpost.oom_zero har''
  have hcl_nat' : h'.cur_level.toNat = 0 := by
    change h.cur_level.toNat = 0; rw [hx.level0]; rfl
  have hnone' : ∀ idx < h'.trail_end.toNat,
      vs''.reason[(vs''.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => htr''.level0_rsn_none idx hi (Nat.le_zero.mp (hcl_nat' ▸ htr''.lvl_le idx hi))
  have hcw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    { ext_sound := htr''.ext_sound, inconsistent_sound := htr''.inconsistent_sound
      arena := har'' ▸ hx.inv.witness.arena, watches := hmw''
      cur_level_le := htr''.cur_level_le, trail_lits_lt := htr''.trail_lits_lt
      trail_vars_nodup := htr''.trail_vars_nodup, vals_domain := htr''.vals_domain
      vals_neg_iff := htr''.vals_neg_iff, trail_vals_true := htr''.trail_vals_true
      vals_pos_on_trail := htr''.vals_pos_on_trail, vals_lvl_le := htr''.vals_lvl_le
      dec_earliest := htr''.dec_earliest, levels_inhabited := htr''.levels_inhabited
      vals_level0_sound := htr''.vals_level0_sound, trail_pos_inv := htr''.trail_pos_inv
      vals_level0_rsn_none := htr''.vals_level0_rsn_none
      frame_trail_lt := htr''.frame_trail_lt, frame_trail_mono := htr''.frame_trail_mono
      frame_trail_before_lt := htr''.frame_trail_before_lt
      reason_inv := fun idx hi hne => absurd (hnone' idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone' idx hi) hne
      srch_ok := har'' ▸ hx.inv.witness.srch_ok }
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom, bounds := hb', lens := hl'
      inv :=
        { witness := hcw'', watch_ok := hdw''
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu23'']; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact ⟨h', vs'', hcfg, rfl, hx.level0, rfl, hpost.ret, fun h20 => (hpost.on_20 h20).1, hx', hm''⟩

/-- Framed `kissat_new_clause` call (`len ≥ 3`) over `SearchPrepMem hp h ext vs ⋆ R`,
preserving `XgHdrInv`. -/
public theorem prep_newClause_call {Γ : Env}
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {len glue : BitVec 32} {red : Bool} (hge3 : 3 ≤ len.toNat)
    (hlen_le : len.toNat ≤ h.max_vars.toNat)
    (hlits : ∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat)
    (hnodup : ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat)))
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] (hp, len, glue, red, ()) m
      (fun r m' => ∃ h' vs',
        h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.cur_level = 0#64 ∧ h'.fuel = h.fuel ∧
        (r.1 = 0xFFFFFFFF#64 ∨ r.1 = h.arena_len) ∧
        XgHdrInv F0 F_cur hp h' ext vs' ∧
        (SearchPrepMem hp h' ext vs' ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ newClauseArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub newClauseArrs newClauseArrs_sub_preprocess
      Kissat.Proofs.Clause.newClauseArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hwt : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hx.inv.witness.watches
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hmw
  have hok : NewClauseOk F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt
      arena_cap_lt := hx.bounds.dense.arena_cap_lt
      wcap_lt := hx.bounds.dense.wcap_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le
      arena_len_le := hx.bounds.dense.arena_len_le
      wlen_le := hx.bounds.dense.wlen_le
      dense_zero := hx.inv.dense_zero
      arr_lens := fun a ha => hx.lens a (newClauseArrs_sub_preprocess ha)
      arena := hx.inv.witness.arena
      watches := hwt }
  have htmp : NewClauseTmpOk F_cur h vs len :=
    { len_le := hlen_le
      on_ge2 := fun _ => ⟨hlits, hnodup, hent⟩ }
  refine hAddC (hp, len, glue, red, ()) m _ _ ⟨F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ newClauseArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, htmp, hm_c, ?_⟩
  have hnot2 : ¬ len.toNat < 2 := by omega
  have hne2 : ¬ len.toNat = 2 := by omega
  simp only [hnot2, ↓reduceIte, hne2]
  intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost hm'
  let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
  let vs'' := ArrVals.ofFn fun a => if a ∈ newClauseArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ newClauseArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ newClauseArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) newClauseArrs
      newClauseArrs_sub_preprocess Kissat.Proofs.Clause.newClauseArrs_nodup hcfg hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt
          arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt
          cur_vars_le := hpost.ok.cur_vars_le
          arena_len_le := hpost.ok.arena_len_le
          wlen_le := hpost.ok.wlen_le
          trail_end_le := hx.bounds.dense.trail_end_le
          propagated_le := hx.bounds.dense.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le
      min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt
      nc_lt := hx.bounds.nc_lt
      bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt
      red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt
      scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub newClauseArrs hcfg hx.lens hpost.ok.arr_lens
  have har'' : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hwv'' : vs''.watch_vec = vs'.watch_vec := heq_sub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := heq_sub .watch_stk (by decide)
  have hval'' : vs''.values = vs.values := heq_out .values (by decide)
  have hlvl'' : vs''.level = vs.level := heq_out .level (by decide)
  have hrsn'' : vs''.reason = vs.reason := heq_out .reason (by decide)
  have htrl'' : vs''.trail = vs.trail := heq_out .trail (by decide)
  have htp'' : vs''.trail_pos = vs.trail_pos := heq_out .trail_pos (by decide)
  have hft'' : vs''.frame_trail = vs.frame_trail := heq_out .frame_trail (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [hgu'', hpost.glue_used_23_eq]
  have hsrch_dw := Kissat.Proofs.Clause.newClauseLarge_srch_watchOk
    (fun a ha => hx.lens a (newClauseArrs_sub_preprocess ha))
    hx.inv.witness.arena hwt hx.inv.witness.srch_ok hx.inv.watch_ok htmp hge3
    hpost.on_fail_alen (fun hr => (hpost.on_ok hr).1) rfl rfl rfl rfl hpost
  have hdw'' : DenseWatchLargeOk h' vs'' :=
    Kissat.Proofs.Dense.denseWatchLargeOk_congr hsrch_dw.2 rfl rfl rfl rfl
      har''.symm hwv''.symm hws''.symm
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    have hdm' : h'.dense_mode = 0#64 := hx.inv.dense_zero
    rw [ModeWatchesInv, ite_eq_left hdm', har'', hwv'', hws'']
    exact hpost.ok.watches
  have hcl_nat' : h'.cur_level.toNat = 0 := by
    change h.cur_level.toNat = 0; rw [hx.level0]; rfl
  have hnone' : ∀ idx < h'.trail_end.toNat,
      vs''.reason[(vs''.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => by
      have hl0 := hx.inv.witness.lvl_le idx hi
      have hlv : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        change h.cur_level.toNat = 0 at hcl_nat'; omega
      rw [hrsn'', htrl'']
      exact hx.inv.witness.level0_rsn_none idx hi hlv
  have hcw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    { ext_sound := hx.inv.witness.ext_sound
      inconsistent_sound := hx.inv.witness.inconsistent_sound
      arena := har'' ▸ hpost.ok.arena
      watches := hmw''
      cur_level_le := hx.inv.witness.cur_level_le
      trail_lits_lt := htrl'' ▸ hx.inv.witness.trail_lits_lt
      trail_vars_nodup := htrl'' ▸ hx.inv.witness.trail_vars_nodup
      vals_domain := hval'' ▸ hx.inv.witness.vals_domain
      vals_neg_iff := hval'' ▸ hx.inv.witness.vals_neg_iff
      trail_vals_true := hval'' ▸ htrl'' ▸ hx.inv.witness.trail_vals_true
      vals_pos_on_trail := hval'' ▸ hlvl'' ▸ htrl'' ▸ hx.inv.witness.vals_pos_on_trail
      vals_lvl_le := hval'' ▸ hlvl'' ▸ hx.inv.witness.vals_lvl_le
      dec_earliest := htrl'' ▸ hlvl'' ▸ hrsn'' ▸ hx.inv.witness.dec_earliest
      levels_inhabited := htrl'' ▸ hlvl'' ▸ hx.inv.witness.levels_inhabited
      vals_level0_sound := hval'' ▸ hlvl'' ▸ hx.inv.witness.vals_level0_sound
      trail_pos_inv := htrl'' ▸ htp'' ▸ hx.inv.witness.trail_pos_inv
      vals_level0_rsn_none := hval'' ▸ hlvl'' ▸ hrsn'' ▸ hx.inv.witness.vals_level0_rsn_none
      frame_trail_lt := hft'' ▸ hx.inv.witness.frame_trail_lt
      frame_trail_mono := hft'' ▸ hx.inv.witness.frame_trail_mono
      frame_trail_before_lt := hft'' ▸ htrl'' ▸ hlvl'' ▸ hx.inv.witness.frame_trail_before_lt
      reason_inv := fun idx hi hne => absurd (hnone' idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone' idx hi) hne
      srch_ok := har'' ▸ hsrch_dw.1 }
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    intro i hi
    rw [hll'', har'']
    rcases hx.inv.last_learned i hi with heq | hmem
    · exact Or.inl heq
    · exact Or.inr (hpost.old_refs _ hmem).1
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom, bounds := hb', lens := hl'
      inv :=
        { witness := hcw'', watch_ok := hdw''
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hpost.nodup_pres hx.inv.arena_nodup
          last_learned := hll_wf
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu23'']; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact ⟨h', vs'', hcfg, rfl, hx.level0, rfl, hpost.ret, hx', hm''⟩

/-- `c0_hcall`-compatible wrapper for `kissat_has_binary` over `SearchPrepMem`. -/
public theorem prep_hasBinary_call_wp {Γ : Env}
    (hBin : Γ.Has "kissat_has_binary" Kissat.Spec.Watch.hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ ok : Bool, Q (ok, ()) m) :
    Γ "kissat_has_binary" [i64, i32, i32] [.bool] (hp, a, b, ()) m Q X := by
  have hCarve : SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h)) := by
    unfold SearchPrepMem
    rw [ArrSet.carve watchBaseArrs preprocessArrs_has_watchBase preprocessArrs_nodup (by decide)]
    funext mx; apply propext
    exact ⟨fun hmx => sep_cast hmx (by ac_rfl), fun hmx => sep_cast hmx (by ac_rfl)⟩
  refine hBin (hp, a, b, ()) m Q X ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchHdrBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_watchBase htag)),
    hx.inv.witness.watches, ?_, fun ok _ => hQ ok⟩
  rw [hCarve] at hm
  exact sep_cast hm (by ac_rfl)

/-- `c0_hcall`-compatible wrapper for `kissat_has_ternary` over `SearchPrepMem`. -/
public theorem prep_hasTernary_call_wp {Γ : Env}
    (hTern : Γ.Has "kissat_has_ternary" Kissat.Spec.Watch.hasTernarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b cl : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (ha : a.toNat < 2 * h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ ok : Bool, Q (ok, ()) m) :
    Γ "kissat_has_ternary" [i64, i32, i32, i32] [.bool] (hp, a, b, cl, ()) m Q X := by
  have hCarve : SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h)) := by
    unfold SearchPrepMem
    rw [ArrSet.carve hasTernaryArrs preprocessArrs_has_hasTernary preprocessArrs_nodup (by decide)]
    funext mx; apply propext
    exact ⟨fun hmx => sep_cast hmx (by ac_rfl), fun hmx => sep_cast hmx (by ac_rfl)⟩
  refine hTern (hp, a, b, cl, ()) m Q X ⟨h, F_cur, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchArenaBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_hasTernary htag)),
    hx.inv.witness.arena, hx.inv.arena_nodup, hx.inv.witness.watches,
    XgHdrInv.watchLevel0ValsSound hx, ha, ?_, fun ok _ => hQ ok⟩
  rw [hCarve] at hm
  exact sep_cast hm (by ac_rfl)

/-- `c0_hcall`-compatible wrapper for `prep_assignUnit_call`. -/
public theorem prep_assignUnit_call_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {lit : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.cur_level = 0#64 → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (SearchPrepMem hp h' ext vs' ⋆ R) m' → Q (ok, ()) m') :
    Γ "kissat_assign_unit" [i64, i32] [.bool] (hp, lit, ()) m Q X := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ assignUnitArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub assignUnitArrs assignUnitArrs_sub_preprocess
      Kissat.Proofs.Clause.assignUnitArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hok : AssignUnitOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le
      trail_end_le := hx.bounds.dense.trail_end_le
      propagated_le := hx.bounds.dense.propagated_le
      cur_level_lt := h.cur_level.isLt
      arr_lens := fun a ha => hx.lens a (assignUnitArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness }
  refine hAddU (hp, lit, ()) m Q X ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ assignUnitArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, fun _ => hent, hm_c, fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
      qf' ql' vs' m' hpost hm' => ?_⟩
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  let vs'' := ArrVals.ofFn fun a => if a ∈ assignUnitArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ assignUnitArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ assignUnitArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) assignUnitArrs
      assignUnitArrs_sub_preprocess Kissat.Proofs.Clause.assignUnitArrs_nodup hcfg
      hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt
          arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt
          cur_vars_le := hpost.ok_post.cur_vars_le
          arena_len_le := hx.bounds.dense.arena_len_le
          wlen_le := hx.bounds.dense.wlen_le
          trail_end_le := hpost.ok_post.trail_end_le
          propagated_le := hpost.ok_post.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le, min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt, nc_lt := hx.bounds.nc_lt, bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt, red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt, scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub assignUnitArrs hcfg hx.lens hpost.ok_post.arr_lens
  have htr'' : ClauseTrailOk F0 F_cur h' vs'' :=
    have hv : vs''.values = vs'.values := heq_sub .values (by decide)
    have hl : vs''.level = vs'.level := heq_sub .level (by decide)
    have hr : vs''.reason = vs'.reason := heq_sub .reason (by decide)
    have ht : vs''.trail = vs'.trail := heq_sub .trail (by decide)
    have htp : vs''.trail_pos = vs'.trail_pos := heq_sub .trail_pos (by decide)
    have hft : vs''.frame_trail = vs'.frame_trail := heq_sub .frame_trail (by decide)
    have ht0 := hpost.ok_post.trail_ok
    { ext_sound := ht0.ext_sound, inconsistent_sound := ht0.inconsistent_sound
      cur_level_le := ht0.cur_level_le, trail_lits_lt := ht ▸ ht0.trail_lits_lt
      trail_vars_nodup := ht ▸ ht0.trail_vars_nodup, vals_domain := hv ▸ ht0.vals_domain
      vals_neg_iff := hv ▸ ht0.vals_neg_iff
      trail_vals_true := hv ▸ ht ▸ ht0.trail_vals_true
      vals_pos_on_trail := hv ▸ hl ▸ ht ▸ ht0.vals_pos_on_trail
      vals_lvl_le := hv ▸ hl ▸ ht0.vals_lvl_le
      dec_earliest := ht ▸ hl ▸ hr ▸ ht0.dec_earliest
      levels_inhabited := ht ▸ hl ▸ ht0.levels_inhabited
      vals_level0_sound := hv ▸ hl ▸ ht0.vals_level0_sound
      trail_pos_inv := ht ▸ htp ▸ ht0.trail_pos_inv
      vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ ht0.vals_level0_rsn_none
      frame_trail_lt := hft ▸ ht0.frame_trail_lt
      frame_trail_mono := hft ▸ ht0.frame_trail_mono
      frame_trail_before_lt := hft ▸ ht ▸ hl ▸ ht0.frame_trail_before_lt }
  have har'' : vs''.arena = vs.arena := heq_out .arena (by decide)
  have hwv'' : vs''.watch_vec = vs.watch_vec := heq_out .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs.watch_stk := heq_out .watch_stk (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs.glue_used := heq_out .glue_used (by decide)
  have hcw'' := coreWitnessInv_of_clauseTrailOk hx.inv.witness htr'' hpost.cur_level_zero
    rfl rfl rfl rfl har'' hwv'' hws''
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom, bounds := hb', lens := hl'
      inv :=
        { witness := hcw''
          watch_ok := Kissat.Proofs.Dense.denseWatchLargeOk_congr hx.inv.watch_ok rfl rfl rfl rfl
            har'' hwv'' hws''
          frame_dec_ok := searchFrameDecOk_of_zero hpost.cur_level_zero vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := hgu'' ▸ hx.inv.swp_sched_len_le }
      level0 := hpost.cur_level_zero }
  exact hQ ok h' vs'' m' hcfg rfl hpost.cur_level_zero rfl hx'
    (fun hf => hpost.on_false_lt hlit hf) hm''

/-- `c0_hcall`-compatible wrapper for `prep_addBin_call`. -/
public theorem prep_addBin_call_wp {Γ : Env}
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hent : a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.cur_level = 0#64 → h'.fuel = h.fuel →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ R) m' → Q (r, ()) m') :
    Γ "kissat_new_binary_clause" [i64, i32, i32] [i64] (hp, a, b, ()) m Q X := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ addBinArrs)) vs ⋆ swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub addBinArrs addBinArrs_sub_preprocess
      Kissat.Proofs.Clause.addBinArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hwt : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hx.inv.witness.watches
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hmw
  have hok : AddBinOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt, wcap_lt := hx.bounds.dense.wcap_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le, wlen_le := hx.bounds.dense.wlen_le
      trail_end_le := hx.bounds.dense.trail_end_le
      propagated_le := hx.bounds.dense.propagated_le, cur_level_zero := hx.level0
      arr_lens := fun a ha => hx.lens a (addBinArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness
      layout := hwt.layout }
  refine hAddB (hp, a, b, ()) m Q X ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ addBinArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, ⟨F_cur, h.arena_len.toNat, vs.arena, hx.inv.witness.watches⟩, hent, hm_c,
    fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
      vs' m' hpost hm' => ?_⟩
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  let vs'' := ArrVals.ofFn fun a => if a ∈ addBinArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ addBinArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ addBinArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) addBinArrs
      addBinArrs_sub_preprocess Kissat.Proofs.Clause.addBinArrs_nodup hcfg hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt, arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt, cur_vars_le := hpost.ok.cur_vars_le
          arena_len_le := hx.bounds.dense.arena_len_le, wlen_le := hpost.ok.wlen_le
          trail_end_le := hpost.ok.trail_end_le, propagated_le := hpost.ok.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le, min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt, nc_lt := hx.bounds.nc_lt, bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt, red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt, scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub addBinArrs hcfg hx.lens hpost.ok.arr_lens
  have hft_eq : vs''.frame_trail = vs'.frame_trail :=
    (heq_out .frame_trail (by decide)).trans (hpost.unowned_eq .frame_trail (by decide)).symm
  have htr'' : ClauseTrailOk F0 F_cur h' vs'' :=
    have hv : vs''.values = vs'.values := heq_sub .values (by decide)
    have hl : vs''.level = vs'.level := heq_sub .level (by decide)
    have hr : vs''.reason = vs'.reason := heq_sub .reason (by decide)
    have ht : vs''.trail = vs'.trail := heq_sub .trail (by decide)
    have htp : vs''.trail_pos = vs'.trail_pos := heq_sub .trail_pos (by decide)
    have ht0 := hpost.ok.trail_ok
    { ext_sound := ht0.ext_sound, inconsistent_sound := ht0.inconsistent_sound
      cur_level_le := ht0.cur_level_le, trail_lits_lt := ht ▸ ht0.trail_lits_lt
      trail_vars_nodup := ht ▸ ht0.trail_vars_nodup, vals_domain := hv ▸ ht0.vals_domain
      vals_neg_iff := hv ▸ ht0.vals_neg_iff
      trail_vals_true := hv ▸ ht ▸ ht0.trail_vals_true
      vals_pos_on_trail := hv ▸ hl ▸ ht ▸ ht0.vals_pos_on_trail
      vals_lvl_le := hv ▸ hl ▸ ht0.vals_lvl_le
      dec_earliest := ht ▸ hl ▸ hr ▸ ht0.dec_earliest
      levels_inhabited := ht ▸ hl ▸ ht0.levels_inhabited
      vals_level0_sound := hv ▸ hl ▸ ht0.vals_level0_sound
      trail_pos_inv := ht ▸ htp ▸ ht0.trail_pos_inv
      vals_level0_rsn_none := hv ▸ hl ▸ hr ▸ ht0.vals_level0_rsn_none
      frame_trail_lt := hft_eq ▸ ht0.frame_trail_lt
      frame_trail_mono := hft_eq ▸ ht0.frame_trail_mono
      frame_trail_before_lt := hft_eq ▸ ht ▸ hl ▸ ht0.frame_trail_before_lt }
  have hwv'' : vs''.watch_vec = vs'.watch_vec := heq_sub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := heq_sub .watch_stk (by decide)
  have har'' : vs''.arena = vs.arena := heq_out .arena (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [hgu'', hpost.glue_used_23_eq]
  have hwe'' : WatchBinExtendOk F_cur h vs vs'' := fun l hl => by
    rw [hwv'', hws'']; exact hpost.watch_ext l hl
  have hlay'' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs''.watch_vec vs''.watch_stk := by
    rw [hwv'', hws'']; exact hpost.ok.layout
  have hwt'' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs''.arena vs''.watch_vec vs''.watch_stk :=
    watchesInv_of_watchBinExtendOk hwt hlay'' hwe'' rfl rfl har''
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hwt''
  have hdw'' : DenseWatchLargeOk h' vs'' :=
    Kissat.Proofs.Clause.watchBinExtendOk_denseWatchLargeOk hwt hx.inv.watch_ok hwe'' rfl rfl
      rfl hpost.oom_zero har''
  have hcl_nat' : h'.cur_level.toNat = 0 := by
    change h.cur_level.toNat = 0; rw [hx.level0]; rfl
  have hnone' : ∀ idx < h'.trail_end.toNat,
      vs''.reason[(vs''.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => htr''.level0_rsn_none idx hi (Nat.le_zero.mp (hcl_nat' ▸ htr''.lvl_le idx hi))
  have hcw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    { ext_sound := htr''.ext_sound, inconsistent_sound := htr''.inconsistent_sound
      arena := har'' ▸ hx.inv.witness.arena, watches := hmw''
      cur_level_le := htr''.cur_level_le, trail_lits_lt := htr''.trail_lits_lt
      trail_vars_nodup := htr''.trail_vars_nodup, vals_domain := htr''.vals_domain
      vals_neg_iff := htr''.vals_neg_iff, trail_vals_true := htr''.trail_vals_true
      vals_pos_on_trail := htr''.vals_pos_on_trail, vals_lvl_le := htr''.vals_lvl_le
      dec_earliest := htr''.dec_earliest, levels_inhabited := htr''.levels_inhabited
      vals_level0_sound := htr''.vals_level0_sound, trail_pos_inv := htr''.trail_pos_inv
      vals_level0_rsn_none := htr''.vals_level0_rsn_none
      frame_trail_lt := htr''.frame_trail_lt, frame_trail_mono := htr''.frame_trail_mono
      frame_trail_before_lt := htr''.frame_trail_before_lt
      reason_inv := fun idx hi hne => absurd (hnone' idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone' idx hi) hne
      srch_ok := har'' ▸ hx.inv.witness.srch_ok }
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom, bounds := hb', lens := hl'
      inv :=
        { witness := hcw'', watch_ok := hdw''
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu23'']; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact hQ r h' vs'' m' hcfg rfl hx.level0 rfl hpost.ret (fun h20 => (hpost.on_20 h20).1) hx' hm''

/-- `c0_hcall`-compatible wrapper for `prep_newClause_call`. -/
public theorem prep_newClause_call_wp {Γ : Env}
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {len glue : BitVec 32} {red : Bool} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hge3 : 3 ≤ len.toNat) (hlen_le : len.toNat ≤ h.max_vars.toNat)
    (hlits : ∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat)
    (hnodup : ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat)))
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.cur_level = 0#64 → h'.fuel = h.fuel →
      (r = 0xFFFFFFFF#64 ∨ r = h.arena_len) →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ R) m' → Q (r, ()) m') :
    Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] (hp, len, glue, red, ()) m Q X := by
  have hm_c : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ newClauseArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
    rw [searchPrepMem_carve_sub newClauseArrs newClauseArrs_sub_preprocess
      Kissat.Proofs.Clause.newClauseArrs_nodup] at hm
    exact sep_cast hm (by ac_rfl)
  have hwt : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hx.inv.witness.watches
    simpa only [ModeWatchesInv, hx.inv.dense_zero, ↓reduceIte] using hmw
  have hok : NewClauseOk F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt, arena_cap_lt := hx.bounds.dense.arena_cap_lt
      wcap_lt := hx.bounds.dense.wcap_lt, cur_vars_le := hx.bounds.dense.cur_vars_le
      arena_len_le := hx.bounds.dense.arena_len_le, wlen_le := hx.bounds.dense.wlen_le
      dense_zero := hx.inv.dense_zero
      arr_lens := fun a ha => hx.lens a (newClauseArrs_sub_preprocess ha)
      arena := hx.inv.witness.arena, watches := hwt }
  have htmp : NewClauseTmpOk F_cur h vs len :=
    { len_le := hlen_le, on_ge2 := fun _ => ⟨hlits, hnodup, hent⟩ }
  refine hAddC (hp, len, glue, red, ()) m Q X ⟨F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ newClauseArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, htmp, hm_c, ?_⟩
  have hnot2 : ¬ len.toNat < 2 := by omega
  have hne2 : ¬ len.toNat = 2 := by omega
  simp only [hnot2, ↓reduceIte, hne2]
  intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost hm'
  let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
  let vs'' := ArrVals.ofFn fun a => if a ∈ newClauseArrs then vs' a else vs a
  have hcfg : h.CfgEq h' := rfl
  have heq_sub : ∀ a ∈ newClauseArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ newClauseArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have hm'' : (SearchPrepMem hp h' ext vs'' ⋆ R) m' := by
    have hme := searchPrepMem_merge_sub (hp := hp) (ext := ext) newClauseArrs
      newClauseArrs_sub_preprocess Kissat.Proofs.Clause.newClauseArrs_nodup hcfg hpost.unowned_eq
    rw [← hme]
    exact sep_cast hm' (by ac_rfl)
  have hb' : SearchHdrBounds h' :=
    { dense :=
        { max_vars_lt := hx.bounds.dense.max_vars_lt, arena_cap_lt := hx.bounds.dense.arena_cap_lt
          wcap_lt := hx.bounds.dense.wcap_lt, cur_vars_le := hpost.ok.cur_vars_le
          arena_len_le := hpost.ok.arena_len_le, wlen_le := hpost.ok.wlen_le
          trail_end_le := hx.bounds.dense.trail_end_le
          propagated_le := hx.bounds.dense.propagated_le }
      tmp_len_le := hx.bounds.tmp_len_le, min_clr_len_le := hx.bounds.min_clr_len_le
      mv_lt := hx.bounds.mv_lt, nc_lt := hx.bounds.nc_lt, bva_sum := hx.bounds.bva_sum
      delayed_cap_lt := hx.bounds.delayed_cap_lt, red_cap_lt := hx.bounds.red_cap_lt
      extend_cap_lt := hx.bounds.extend_cap_lt, scratch_cap_lt := hx.bounds.scratch_cap_lt }
  have hl' := arrLensOk_merge_sub newClauseArrs hcfg hx.lens hpost.ok.arr_lens
  have har'' : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hwv'' : vs''.watch_vec = vs'.watch_vec := heq_sub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := heq_sub .watch_stk (by decide)
  have hval'' : vs''.values = vs.values := heq_out .values (by decide)
  have hlvl'' : vs''.level = vs.level := heq_out .level (by decide)
  have hrsn'' : vs''.reason = vs.reason := heq_out .reason (by decide)
  have htrl'' : vs''.trail = vs.trail := heq_out .trail (by decide)
  have htp'' : vs''.trail_pos = vs.trail_pos := heq_out .trail_pos (by decide)
  have hft'' : vs''.frame_trail = vs.frame_trail := heq_out .frame_trail (by decide)
  have hmk'' : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := heq_out .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
    rw [hgu'', hpost.glue_used_23_eq]
  have hsrch_dw := Kissat.Proofs.Clause.newClauseLarge_srch_watchOk
    (fun a ha => hx.lens a (newClauseArrs_sub_preprocess ha))
    hx.inv.witness.arena hwt hx.inv.witness.srch_ok hx.inv.watch_ok htmp hge3
    hpost.on_fail_alen (fun hr => (hpost.on_ok hr).1) rfl rfl rfl rfl hpost
  have hdw'' : DenseWatchLargeOk h' vs'' :=
    Kissat.Proofs.Dense.denseWatchLargeOk_congr hsrch_dw.2 rfl rfl rfl rfl
      har''.symm hwv''.symm hws''.symm
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    have hdm' : h'.dense_mode = 0#64 := hx.inv.dense_zero
    rw [ModeWatchesInv, ite_eq_left hdm', har'', hwv'', hws'']
    exact hpost.ok.watches
  have hcl_nat' : h'.cur_level.toNat = 0 := by
    change h.cur_level.toNat = 0; rw [hx.level0]; rfl
  have hnone' : ∀ idx < h'.trail_end.toNat,
      vs''.reason[(vs''.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => by
      have hl0 := hx.inv.witness.lvl_le idx hi
      have hlv : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        change h.cur_level.toNat = 0 at hcl_nat'; omega
      rw [hrsn'', htrl'']
      exact hx.inv.witness.level0_rsn_none idx hi hlv
  have hcw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    { ext_sound := hx.inv.witness.ext_sound
      inconsistent_sound := hx.inv.witness.inconsistent_sound
      arena := har'' ▸ hpost.ok.arena, watches := hmw''
      cur_level_le := hx.inv.witness.cur_level_le
      trail_lits_lt := htrl'' ▸ hx.inv.witness.trail_lits_lt
      trail_vars_nodup := htrl'' ▸ hx.inv.witness.trail_vars_nodup
      vals_domain := hval'' ▸ hx.inv.witness.vals_domain
      vals_neg_iff := hval'' ▸ hx.inv.witness.vals_neg_iff
      trail_vals_true := hval'' ▸ htrl'' ▸ hx.inv.witness.trail_vals_true
      vals_pos_on_trail := hval'' ▸ hlvl'' ▸ htrl'' ▸ hx.inv.witness.vals_pos_on_trail
      vals_lvl_le := hval'' ▸ hlvl'' ▸ hx.inv.witness.vals_lvl_le
      dec_earliest := htrl'' ▸ hlvl'' ▸ hrsn'' ▸ hx.inv.witness.dec_earliest
      levels_inhabited := htrl'' ▸ hlvl'' ▸ hx.inv.witness.levels_inhabited
      vals_level0_sound := hval'' ▸ hlvl'' ▸ hx.inv.witness.vals_level0_sound
      trail_pos_inv := htrl'' ▸ htp'' ▸ hx.inv.witness.trail_pos_inv
      vals_level0_rsn_none := hval'' ▸ hlvl'' ▸ hrsn'' ▸ hx.inv.witness.vals_level0_rsn_none
      frame_trail_lt := hft'' ▸ hx.inv.witness.frame_trail_lt
      frame_trail_mono := hft'' ▸ hx.inv.witness.frame_trail_mono
      frame_trail_before_lt := hft'' ▸ htrl'' ▸ hlvl'' ▸ hx.inv.witness.frame_trail_before_lt
      reason_inv := fun idx hi hne => absurd (hnone' idx hi) hne
      reason_lit_mem := fun idx hi hne _ => absurd (hnone' idx hi) hne
      srch_ok := har'' ▸ hsrch_dw.1 }
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
    intro i hi; rw [hll'', har'']
    rcases hx.inv.last_learned i hi with heq | hmem
    · exact Or.inl heq
    · exact Or.inr (hpost.old_refs _ hmem).1
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom, bounds := hb', lens := hl'
      inv :=
        { witness := hcw'', watch_ok := hdw''
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hpost.nodup_pres hx.inv.arena_nodup
          last_learned := hll_wf
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu23'']; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact hQ r h' vs'' m' hcfg rfl hx.level0 rfl hpost.ret hx' hm''

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
