/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic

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

open Std Std.Internal.Sat Std.ExtHashMap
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

private theorem bv8_eq_zero_or_one {x : BitVec 8} (hx : x.toNat ≤ 1) : x = 0#8 ∨ x = 1#8 :=
  (Nat.le_one_iff_eq_zero_or_eq_one.mp hx).imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

public theorem trunc16_rdU16At_toNat (wmem : List UInt8) (off : Nat) :
    (BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem off))).toNat =
      (rdU16At wmem off).toNat := by
  have h16 := rdU16At_lt16 wmem off
  rw [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (Nat.lt_trans h16 (by decide))]

public theorem pairwise_lt_len_le {xs : List Nat} {n : Nat}
    (hp : xs.Pairwise (· < ·)) (hlt : ∀ v ∈ xs, v < n) : xs.length ≤ n := by
  suffices ∀ lo (xs : List Nat), xs.Pairwise (· < ·) → (∀ v ∈ xs, lo ≤ v ∧ v < n) →
      xs.length ≤ n - lo from this 0 xs hp (fun v hv => ⟨Nat.zero_le _, hlt v hv⟩)
  intro lo xs hpx hbounds
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpx with ⟨hx, hpx'⟩
    have ⟨hlo, hxn⟩ := hbounds x List.mem_cons_self
    have ih' := ih (x + 1) hpx'
      (fun v hv => ⟨hx v hv, (hbounds v (List.mem_cons_of_mem _ hv)).2⟩)
    have hstep : n - (x + 1) + 1 = n - x := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hxn)]
    exact Nat.le_trans (Nat.add_le_add_right ih' 1) (hstep ▸ Nat.sub_le_sub_left hlo n)

public theorem bv32_shl1_lor_bit (v b : BitVec 32) (hv : v.toNat < 2 ^ 30) (hb : b.toNat ≤ 1) :
    ((v <<< 1) ||| b).toNat = 2 * v.toNat + b.toNat := by
  have h2v : v.toNat <<< 1 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv (by decide)) (by decide)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h2v,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.lt_succ_of_le hb), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mul_comm]

public theorem commitStep_outK1_sound {F_cur : List (List Nat)}
    {rhs : BitVec 8} {v0 : BitVec 32}
    (hrhs : rhs.toNat ≤ 1) (hv0 : v0.toNat < 2 ^ 30)
    (hxs : XorVarsSound (cnfOfClauses F_cur) [v0.toNat] (rhs == 1#8)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1#32)).toNat]) := by
  have he := entails_unit_of_xorVarsSound hxs
  rcases bv8_eq_zero_or_one hrhs with rfl | rfl
  · rw [bv32_shl1_lor_bit v0 _ hv0 (by decide)]; exact he
  · rw [bv32_shl1_lor_bit v0 _ hv0 (by decide)]; exact he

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
  have hv0' : (BitVec.ofNat 32 v0).toNat = v0 :=
    Nat.mod_eq_of_lt (Nat.lt_trans hv0 (by decide))
  have hv1' : (BitVec.ofNat 32 v1).toNat = v1 :=
    Nat.mod_eq_of_lt (Nat.lt_trans hv1 (by decide))
  have hv0lt : (BitVec.ofNat 32 v0).toNat < 2 ^ 30 := hv0'.symm ▸ hv0
  have hv1lt : (BitVec.ofNat 32 v1).toNat < 2 ^ 30 := hv1'.symm ▸ hv1
  rw [bv32_shl1_lor_bit _ 0#32 hv0lt (by decide),
    bv32_shl1_lor_bit _ 1#32 hv0lt (by decide), hv0']
  rcases bv8_eq_zero_or_one hrhs with rfl | rfl
  · dsimp only
    rw [ite_eq_right (fun h => h rfl), ite_eq_right (fun h => h rfl),
      bv32_shl1_lor_bit _ 1#32 hv1lt (by decide),
      bv32_shl1_lor_bit _ 0#32 hv1lt (by decide), hv1']
    exact hbins
  · dsimp only
    rw [ite_eq_left (by decide), ite_eq_left (by decide),
      bv32_shl1_lor_bit _ 0#32 hv1lt (by decide),
      bv32_shl1_lor_bit _ 1#32 hv1lt (by decide), hv1']
    exact ⟨hbins.2, hbins.1⟩

public theorem commitStep_mask_clause_eq {ovs : List Nat} {m : BitVec 32}
    {tmp : List (BitVec 32)} {k : Nat}
    (hk : ovs.length = k) (hvs : ∀ v ∈ ovs, v < 2 ^ 30) (htake : k ≤ tmp.length)
    (hvals : ∀ j < k, tmp[j]?.getD 0#32 =
      ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m >>> j) &&& 1#32))) :
    List.map BitVec.toNat (List.take k tmp) = xorMaskClause ovs m.toNat := by
  unfold xorMaskClause
  rw [hk]
  apply List.ext_getElem
  · rw [List.length_map, List.length_take, Nat.min_eq_left htake, List.length_map,
      List.length_range]
  · intro j hj1 _
    have hjk : j < k := by
      rw [List.length_map, List.length_take, Nat.min_eq_left htake] at hj1; exact hj1
    rw [List.getElem_map, List.getElem_take, List.getElem_map, List.getElem_range]
    have htmpj : tmp[j] = tmp[j]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjk htake), Option.getD_some]
    rw [htmpj, hvals j hjk]
    have hj_ovs : j < ovs.length := hk.symm ▸ hjk
    have hovj : ovs[j]?.getD 0 < 2 ^ 30 := by
      rw [List.getElem?_eq_getElem hj_ovs, Option.getD_some]; exact hvs _ (List.getElem_mem hj_ovs)
    have hbit : ((m >>> j) &&& 1#32).toNat = (m.toNat >>> j) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hb_le : ((m >>> j) &&& 1#32).toNat ≤ 1 :=
      hbit.symm ▸ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    have hbv : (BitVec.ofNat 32 (ovs[j]?.getD 0)).toNat = ovs[j]?.getD 0 :=
      Nat.mod_eq_of_lt (Nat.lt_trans hovj (by decide))
    rw [bv32_shl1_lor_bit _ _ (hbv.symm ▸ hovj) hb_le, hbv, hbit]
    unfold mkLit
    rcases Nat.mod_two_eq_zero_or_one (m.toNat >>> j) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl

public theorem maskParity_5_eq_of_lt {k m : Nat} (hk : k = 3 ∨ k = 4) (hm : m < 2 ^ k) :
    maskParity 5 m = maskParity k m := by
  have hfin : ∀ (k : Fin 5) (m : Fin 16), k.1 = 3 ∨ k.1 = 4 → m.1 < 2 ^ k.1 →
      maskParity 5 m.1 = maskParity k.1 m.1 := by decide
  rcases hk with rfl | rfl
  · exact hfin ⟨3, by decide⟩ ⟨m, Nat.lt_trans hm (by decide)⟩ (Or.inl rfl) hm
  · exact hfin ⟨4, by decide⟩ ⟨m, hm⟩ (Or.inr rfl) hm

private theorem mkLit_div2 (v : Nat) (b : Bool) : mkLit v b / 2 = v := by
  cases b
  · exact Nat.mul_add_div (by decide : 0 < 2) v 1
  · exact Nat.mul_div_cancel_left v (by decide)

private theorem mkLit_lt {v n : Nat} (h : v < n) (b : Bool) : mkLit v b < 2 * n := by
  cases b
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
      (Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 h)
  · exact Nat.mul_lt_mul_of_pos_left h (by decide)

public theorem xorMaskClause_vars_eq {vs : List Nat} {mask : Nat} :
    (xorMaskClause vs mask).map (· / 2) = vs := by
  unfold xorMaskClause
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, List.length_range]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact mkLit_div2 _ _

public theorem xorMaskClause_lits_lt {vs : List Nat} {mask n : Nat}
    (hv : ∀ v ∈ vs, v < n) : ∀ l ∈ xorMaskClause vs mask, l < 2 * n := by
  unfold xorMaskClause
  intro l hl
  rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
  have hjl : j < vs.length := List.mem_range.mp hj
  have hvn : vs[j]?.getD 0 < n := by
    rw [List.getElem?_eq_getElem hjl, Option.getD_some]; exact hv _ (List.getElem_mem hjl)
  exact mkLit_lt hvn _

/-! ## 2. `SearchPrepMem` Carving, Merging & `XgHdrInv` Maintenance -/

public theorem preprocessArrs_has_tmp_lits : ArrayFieldTag.tmp_lits ∈ preprocessArrs := by decide
private theorem assignUnitArrs_sub_preprocess : assignUnitArrs ⊆ preprocessArrs := by decide
private theorem addBinArrs_sub_preprocess : addBinArrs ⊆ preprocessArrs := by decide
private theorem newClauseArrs_sub_preprocess : newClauseArrs ⊆ preprocessArrs := by decide

private theorem sep_pull3 {A B T C D : Mem 64 → Prop} :
    (((A ⋆ B) ⋆ (T ⋆ C)) ⋆ D) = (T ⋆ (((A ⋆ B) ⋆ C) ⋆ D)) := by
  rw [← sep_assoc (A ⋆ B) T C, sep_comm (A ⋆ B) T, sep_assoc T (A ⋆ B) C,
    sep_assoc T ((A ⋆ B) ⋆ C) D]

private theorem sep_pull2 {A B S C D : Mem 64 → Prop} :
    (((A ⋆ B) ⋆ (S ⋆ C)) ⋆ D) = ((A ⋆ S) ⋆ ((B ⋆ C) ⋆ D)) := by
  rw [← sep_assoc (A ⋆ B) S C, sep_assoc A B S, sep_comm B S, ← sep_assoc A S B,
    sep_assoc (A ⋆ S) B C, sep_assoc (A ⋆ S) (B ⋆ C) D]

/-- Carve out `h.tmp_lits` from `SearchPrepMem` for writing clause literals. -/
public theorem searchPrepMem_carve_tmp (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .tmp_lits) preprocessArrs_has_tmp_lits,
    show arrAtom h .tmp_lits vs = array (t := i32) h.tmp_lits vs.tmp_lits from rfl]
  exact sep_pull3

/-- Restore `SearchPrepMem` after updating only `vs.tmp_lits` to `tmp'`. -/
public theorem searchPrepMem_set_tmp {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp' ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    (SearchPrepMem hp h ext (vs.set .tmp_lits tmp') ⋆ R) m := by
  have hnot : ArrayFieldTag.tmp_lits ∉ preprocessArrs.erase .tmp_lits := by decide
  have hrest : ArrSet h (preprocessArrs.erase .tmp_lits) vs =
      ArrSet h (preprocessArrs.erase .tmp_lits) (vs.set .tmp_lits tmp') :=
    ArrSet.congr_vals fun a ha =>
      (ArrVals.get_set_ne vs (fun he : a = .tmp_lits => hnot (he ▸ ha)) tmp').symm
  rw [searchPrepMem_carve_tmp, show (vs.set .tmp_lits tmp').tmp_lits = tmp' from rfl, ← hrest,
    sep_assoc]
  exact hm

/-- `XgHdrInv` is preserved when replacing `vs.tmp_lits` with a same-length list `tmp'`. -/
public theorem xgHdrInv_set_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {tmp' : List (BitVec 32)}
    (hx : XgHdrInv F0 F_cur hp h ext vs) (hlen : tmp'.length = h.max_vars.toNat) :
    XgHdrInv F0 F_cur hp h ext (vs.set .tmp_lits tmp') :=
  { hx with
    lens := fun a ha => by
      by_cases htl : a = .tmp_lits
      · subst htl; exact hlen
      · rw [ArrVals.get_set_ne vs htl tmp']; exact hx.lens a ha
    inv :=
      { witness := { hx.inv.witness with ext_sound := hx.inv.witness.ext_sound }
        watch_ok := hx.inv.watch_ok, frame_dec_ok := hx.inv.frame_dec_ok
        marks_clear := hx.inv.marks_clear, arena_nodup := hx.inv.arena_nodup
        last_learned := hx.inv.last_learned, first_red_ok := hx.inv.first_red_ok
        extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
        swp_sched_len_le := hx.inv.swp_sched_len_le } }

private theorem searchHdrBounds_upd {h h' : FullHdr} (hb : SearchHdrBounds h) (hc : h.CfgEq h')
    (hcv : h'.cur_vars.toNat ≤ h'.max_vars.toNat)
    (hal : h'.arena_len.toNat ≤ h'.arena_cap.toNat)
    (hwl : h'.wlen.toNat ≤ h'.wcap.toNat)
    (hte : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hpr : h'.propagated.toNat ≤ h'.trail_end.toNat)
    (htl : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hml : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) : SearchHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hc
  have har : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hc
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hnc : h'.d.nc = h.d.nc := congrArg FullHdrCfg.nc hc
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  { dense :=
      { max_vars_lt := hmax ▸ hb.dense.max_vars_lt
        arena_cap_lt := har ▸ hb.dense.arena_cap_lt
        wcap_lt := hwc ▸ hb.dense.wcap_lt
        cur_vars_le := hcv, arena_len_le := hal, wlen_le := hwl
        trail_end_le := hte, propagated_le := hpr }
    tmp_len_le := htl, min_clr_len_le := hml
    mv_lt := hmv ▸ hb.mv_lt, nc_lt := hnc ▸ hb.nc_lt
    bva_sum := hmax ▸ hmv ▸ hbva ▸ hb.bva_sum
    delayed_cap_lt := hdl ▸ hb.delayed_cap_lt, red_cap_lt := hrd ▸ hb.red_cap_lt
    extend_cap_lt := hex ▸ hb.extend_cap_lt, scratch_cap_lt := hsc ▸ hb.scratch_cap_lt }

/-- Setting `h.inconsistent = 1#64` preserves `SearchHdrBounds`, `ArrLensOk`, `cur_level = 0`,
and `fuel` when `(cnfOfClauses F_cur).Unsat`. -/
public theorem xgHdrInv_set_inconsistent_bounds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) :
    let h' := h.set_inconsistent 1#64
    h.CfgEq h' ∧ SearchHdrBounds h' ∧ ArrLensOk h' preprocessArrs vs ∧
      h'.cur_level = 0#64 ∧ h'.fuel = h.fuel :=
  ⟨rfl,
    searchHdrBounds_upd hx.bounds rfl hx.bounds.dense.cur_vars_le hx.bounds.dense.arena_len_le
      hx.bounds.dense.wlen_le hx.bounds.dense.trail_end_le hx.bounds.dense.propagated_le
      hx.bounds.tmp_len_le hx.bounds.min_clr_len_le,
    Kissat.Proofs.Search.arrLensOk_of_cfgEq rfl hx.lens, hx.level0, rfl⟩

private theorem searchPrepMem_carve_sub_m {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ preprocessArrs) (hnd : sub.Nodup)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ sub)) vs ⋆ swpSchedRegion h ⋆ R)) m := by
  unfold SearchPrepMem at hm
  rw [ArrSet.carve sub hsub preprocessArrs_nodup hnd, sep_pull2, sep_assoc] at hm
  exact hm

private theorem searchPrepMem_merge_sub_m {hp : BitVec 64} {h h' : FullHdr}
    {ext : List (BitVec 64)} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ preprocessArrs) (hnd : sub.Nodup) (hc : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ sub)) vs ⋆ swpSchedRegion h ⋆ R)) m') :
    (SearchPrepMem hp h' ext (ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a) ⋆ R) m' := by
  let vs'' := ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a
  have hset_in : ArrSet h' sub vs' = ArrSet h' sub vs'' :=
    ArrSet.congr_vals fun _ ha => (Kissat.Proofs.Search.arrVals_merge_eq_left ha).symm
  have hset_rest : ArrSet h (preprocessArrs.filter (· ∉ sub)) vs =
      ArrSet h' (preprocessArrs.filter (· ∉ sub)) vs'' := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun _ ha =>
      (Kissat.Proofs.Search.arrVals_merge_eq_right
        (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  unfold SearchPrepMem
  rw [← ArrSet.merge sub hsub preprocessArrs_nodup hnd, ← hset_in, ← hset_rest,
    (Kissat.Spec.Compact.CompactCfgCompat.of_cfgEq hc).swpSchedRegion_eq, sep_pull2, sep_assoc]
  exact hm'

private theorem arrLensOk_merge_sub {h h' : FullHdr} {vs vs' : ArrVals}
    (sub : List ArrayFieldTag) (hc : h.CfgEq h')
    (hl0 : ArrLensOk h preprocessArrs vs) (hl_sub : ArrLensOk h' sub vs') :
    ArrLensOk h' preprocessArrs (ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a) := by
  intro a ha
  by_cases hm : a ∈ sub
  · rw [Kissat.Proofs.Search.arrVals_merge_eq_left hm]; exact hl_sub a hm
  · rw [Kissat.Proofs.Search.arrVals_merge_eq_right hm]
    exact Kissat.Proofs.Search.arrLensOk_of_cfgEq hc hl0 a ha

/-! ## 3. Framed `SearchPrepMem` Adapters for `Clause` Callees -/

private theorem watchesInv_of_xg {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hmw := hx.inv.witness.watches
  rwa [ModeWatchesInv, ite_eq_left hx.inv.dense_zero] at hmw

private theorem clauseTrailOk_congr {F0 : CNF Nat} {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs1 vs2 : ArrVals} (ht0 : ClauseTrailOk F0 F_cur h vs1)
    (hcv : h'.cur_vars = h.cur_vars) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hinc : h'.inconsistent = h.inconsistent)
    (hv : vs2.values = vs1.values) (hl : vs2.level = vs1.level)
    (hr : vs2.reason = vs1.reason) (ht : vs2.trail = vs1.trail)
    (htp : vs2.trail_pos = vs1.trail_pos) (hft : vs2.frame_trail = vs1.frame_trail) :
    ClauseTrailOk F0 F_cur h' vs2 :=
  { ext_sound := hcv ▸ ht0.ext_sound, inconsistent_sound := hinc ▸ ht0.inconsistent_sound
    cur_level_le := hcl ▸ hte ▸ ht0.cur_level_le
    trail_lits_lt := hte ▸ hcv ▸ ht ▸ ht0.trail_lits_lt
    trail_vars_nodup := hte ▸ ht ▸ ht0.trail_vars_nodup
    vals_domain := hcv ▸ hv ▸ ht0.vals_domain, vals_neg_iff := hcv ▸ hv ▸ ht0.vals_neg_iff
    trail_vals_true := hte ▸ hv ▸ ht ▸ ht0.trail_vals_true
    vals_pos_on_trail := hte ▸ hcv ▸ hv ▸ hl ▸ ht ▸ ht0.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hv ▸ hl ▸ ht0.vals_lvl_le
    dec_earliest := hte ▸ ht ▸ hl ▸ hr ▸ ht0.dec_earliest
    levels_inhabited := hte ▸ hcl ▸ ht ▸ hl ▸ ht0.levels_inhabited
    vals_level0_sound := hcv ▸ hv ▸ hl ▸ ht0.vals_level0_sound
    trail_pos_inv := hte ▸ ht ▸ htp ▸ ht0.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hv ▸ hl ▸ hr ▸ ht0.vals_level0_rsn_none
    frame_trail_lt := hte ▸ hcl ▸ hft ▸ ht0.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ ht0.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ ht ▸ hl ▸ ht0.frame_trail_before_lt }

private theorem coreWitnessInv_of_clauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs' : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h' vs') (hcl0 : h'.cur_level = 0#64)
    (harena : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hwat : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena) :
    CoreWitnessInv F0 F_cur h' vs' :=
  have hcl_nat : h'.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hnone : ∀ idx < h'.trail_end.toNat,
      vs'.reason[(vs'.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hi => ht.level0_rsn_none idx hi (Nat.le_zero.mp (hcl_nat ▸ ht.lvl_le idx hi))
  { ext_sound := ht.ext_sound, inconsistent_sound := ht.inconsistent_sound
    arena := harena, watches := hwat, cur_level_le := ht.cur_level_le
    trail_lits_lt := ht.trail_lits_lt, trail_vars_nodup := ht.trail_vars_nodup
    vals_domain := ht.vals_domain, vals_neg_iff := ht.vals_neg_iff
    trail_vals_true := ht.trail_vals_true, vals_pos_on_trail := ht.vals_pos_on_trail
    vals_lvl_le := ht.vals_lvl_le, dec_earliest := ht.dec_earliest
    levels_inhabited := ht.levels_inhabited, vals_level0_sound := ht.vals_level0_sound
    trail_pos_inv := ht.trail_pos_inv, vals_level0_rsn_none := ht.vals_level0_rsn_none
    frame_trail_lt := ht.frame_trail_lt, frame_trail_mono := ht.frame_trail_mono
    frame_trail_before_lt := ht.frame_trail_before_lt
    reason_inv := fun idx hi hne => absurd (hnone idx hi) hne
    reason_lit_mem := fun idx hi hne _ => absurd (hnone idx hi) hne
    srch_ok := hsrch }

private theorem watchSliceOk_binExtend_aux {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hpre : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) (d : Nat)
    (htail : ∀ k, rem ≤ k → k < rem + d → ∃ w0 : BitVec 32,
      wstk'[p' + k]? = some w0 ∧
      (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceOk F_cur cv al ar wstk' lit p' (rem + d) := by
  induction d with
  | zero => exact Kissat.Proofs.Clause.watchSliceOk_relocate_refs (fun _ hr => hr) hpre hs
  | succ d ih =>
    obtain ⟨w0, hw0, hhi, hne, hlt, hent⟩ :=
      htail (rem + d) (Nat.le_add_right rem d) (Nat.lt_succ_self _)
    rw [← Nat.add_assoc]
    exact Kissat.Proofs.Clause.watchSliceOk_append_bin (fun _ _ => rfl)
      (ih fun k hk1 hk2 => htail k hk1 (Nat.lt_trans hk2 (Nat.lt_succ_self _)))
      hw0 hhi hne hlt hent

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
      watchSize vs'.watch_vec l := Nat.add_sub_of_le hsz
  rw [hcv, hal, har, ← hsz_eq]
  exact watchSliceOk_binExtend_aux (hwat.slices l hl0) hpre _
    fun k hk1 hk2 => htail k hk1 (hsz_eq ▸ hk2)

/-- `c0_hcall`-compatible wrapper for `kissat_has_binary` over `SearchPrepMem`. -/
public theorem prep_hasBinary_call_wp {Γ : Env}
    (hBin : Γ.Has "kissat_has_binary" Kissat.Spec.Watch.hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hQ : ∀ ok : Bool, Q (ok, ()) m) :
    Γ "kissat_has_binary" [i64, i32, i32] [.bool] (hp, a, b, ()) m Q X :=
  hBin (hp, a, b, ()) m Q X ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchHdrBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_watchBase htag)),
    hx.inv.witness.watches,
    searchPrepMem_carve_sub_m watchBaseArrs preprocessArrs_has_watchBase (by decide) hm,
    fun ok _ => hQ ok⟩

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
    Γ "kissat_has_ternary" [i64, i32, i32, i32] [.bool] (hp, a, b, cl, ()) m Q X :=
  hTern (hp, a, b, cl, ()) m Q X ⟨h, F_cur, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchArenaBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_hasTernary htag)),
    hx.inv.witness.arena, hx.inv.arena_nodup, hx.inv.witness.watches,
    XgHdrInv.watchLevel0ValsSound hx, ha,
    searchPrepMem_carve_sub_m hasTernaryArrs preprocessArrs_has_hasTernary (by decide) hm,
    fun ok _ => hQ ok⟩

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
  have hok : AssignUnitOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt, cur_vars_le := hx.bounds.dense.cur_vars_le
      trail_end_le := hx.bounds.dense.trail_end_le, propagated_le := hx.bounds.dense.propagated_le
      cur_level_lt := h.cur_level.isLt
      arr_lens := fun a ha => hx.lens a (assignUnitArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness }
  refine hAddU (hp, lit, ()) m Q X ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ assignUnitArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, fun _ => hent,
    searchPrepMem_carve_sub_m assignUnitArrs assignUnitArrs_sub_preprocess
      Kissat.Proofs.Clause.assignUnitArrs_nodup hm,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost hm' => ?_⟩
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  let vs'' := ArrVals.ofFn fun a => if a ∈ assignUnitArrs then vs' a else vs a
  have hsub : ∀ a ∈ assignUnitArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have hout : ∀ a ∉ assignUnitArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have htr'' := clauseTrailOk_congr hpost.ok_post.trail_ok rfl rfl rfl rfl
    (hsub .values (by decide)) (hsub .level (by decide)) (hsub .reason (by decide))
    (hsub .trail (by decide)) (hsub .trail_pos (by decide)) (hsub .frame_trail (by decide))
  have har'' : vs''.arena = vs.arena := hout .arena (by decide)
  have hwv'' : vs''.watch_vec = vs.watch_vec := hout .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs.watch_stk := hout .watch_stk (by decide)
  have hmk'' : vs''.mark = vs.mark := hout .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs.glue_used := hout .glue_used (by decide)
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom
      bounds := searchHdrBounds_upd hx.bounds rfl hpost.ok_post.cur_vars_le
        hx.bounds.dense.arena_len_le hx.bounds.dense.wlen_le hpost.ok_post.trail_end_le
        hpost.ok_post.propagated_le hx.bounds.tmp_len_le hx.bounds.min_clr_len_le
      lens := arrLensOk_merge_sub assignUnitArrs rfl hx.lens hpost.ok_post.arr_lens
      inv :=
        { witness := coreWitnessInv_of_clauseTrailOk htr'' hpost.cur_level_zero
            (har'' ▸ hx.inv.witness.arena) (har'' ▸ hwv'' ▸ hws'' ▸ hx.inv.witness.watches)
            (har'' ▸ hx.inv.witness.srch_ok)
          watch_ok := Kissat.Proofs.Dense.denseWatchLargeOk_congr hx.inv.watch_ok rfl rfl rfl rfl
            har'' hwv'' hws''
          frame_dec_ok := searchFrameDecOk_of_zero hpost.cur_level_zero vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          first_red_ok := har'' ▸ hx.inv.first_red_ok
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := hgu'' ▸ hx.inv.swp_sched_len_le }
      level0 := hpost.cur_level_zero }
  exact hQ ok h' vs'' m' rfl rfl hpost.cur_level_zero rfl hx' (hpost.on_false_lt hlit)
    (searchPrepMem_merge_sub_m assignUnitArrs assignUnitArrs_sub_preprocess
      Kissat.Proofs.Clause.assignUnitArrs_nodup rfl hm')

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
  have hwt := watchesInv_of_xg hx
  have hok : AddBinOk F0 F_cur h vs :=
    { max_vars_lt := hx.bounds.dense.max_vars_lt, wcap_lt := hx.bounds.dense.wcap_lt
      cur_vars_le := hx.bounds.dense.cur_vars_le, wlen_le := hx.bounds.dense.wlen_le
      trail_end_le := hx.bounds.dense.trail_end_le, propagated_le := hx.bounds.dense.propagated_le
      cur_level_zero := hx.level0, arr_lens := fun a ha => hx.lens a (addBinArrs_sub_preprocess ha)
      trail_ok := Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness
      layout := hwt.layout }
  refine hAddB (hp, a, b, ()) m Q X ⟨F0, F_cur, h, vs,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.filter (· ∉ addBinArrs)) vs ⋆
      swpSchedRegion h ⋆ R),
    hok, ⟨F_cur, h.arena_len.toNat, vs.arena, hx.inv.witness.watches⟩, hent,
    searchPrepMem_carve_sub_m addBinArrs addBinArrs_sub_preprocess
      Kissat.Proofs.Clause.addBinArrs_nodup hm,
    fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
      vs' m' hpost hm' => ?_⟩
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  let vs'' := ArrVals.ofFn fun a => if a ∈ addBinArrs then vs' a else vs a
  have hsub : ∀ a ∈ addBinArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have hout : ∀ a ∉ addBinArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have htr'' := clauseTrailOk_congr hpost.ok.trail_ok rfl rfl rfl rfl
    (hsub .values (by decide)) (hsub .level (by decide)) (hsub .reason (by decide))
    (hsub .trail (by decide)) (hsub .trail_pos (by decide))
    ((hout .frame_trail (by decide)).trans (hpost.unowned_eq .frame_trail (by decide)).symm)
  have hwv'' : vs''.watch_vec = vs'.watch_vec := hsub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := hsub .watch_stk (by decide)
  have har'' : vs''.arena = vs.arena := hout .arena (by decide)
  have hmk'' : vs''.mark = vs.mark := hout .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := hsub .glue_used (by decide)
  have hwe'' : WatchBinExtendOk F_cur h vs vs'' := fun l hl => by
    rw [hwv'', hws'']; exact hpost.watch_ext l hl
  have hlay'' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs''.watch_vec vs''.watch_stk := by
    rw [hwv'', hws'']; exact hpost.ok.layout
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    have hdm' : h'.dense_mode = 0#64 := hx.inv.dense_zero
    rw [ModeWatchesInv, ite_eq_left hdm']
    exact watchesInv_of_watchBinExtendOk hwt hlay'' hwe'' rfl rfl har''
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom
      bounds := searchHdrBounds_upd hx.bounds rfl hpost.ok.cur_vars_le hx.bounds.dense.arena_len_le
        hpost.ok.wlen_le hpost.ok.trail_end_le hpost.ok.propagated_le hx.bounds.tmp_len_le
        hx.bounds.min_clr_len_le
      lens := arrLensOk_merge_sub addBinArrs rfl hx.lens hpost.ok.arr_lens
      inv :=
        { witness := coreWitnessInv_of_clauseTrailOk htr'' hx.level0
            (har'' ▸ hx.inv.witness.arena) hmw'' (har'' ▸ hx.inv.witness.srch_ok)
          watch_ok := Kissat.Proofs.Clause.watchBinExtendOk_denseWatchLargeOk hwt hx.inv.watch_ok
            hwe'' rfl rfl rfl hpost.oom_zero har''
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hx.inv.arena_nodup
          last_learned := har'' ▸ hll'' ▸ hx.inv.last_learned
          first_red_ok := har'' ▸ hx.inv.first_red_ok
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu'', hpost.glue_used_23_eq]; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact hQ r h' vs'' m' rfl rfl hx.level0 rfl hpost.ret (fun h20 => (hpost.on_20 h20).1) hx'
    (searchPrepMem_merge_sub_m addBinArrs addBinArrs_sub_preprocess
      Kissat.Proofs.Clause.addBinArrs_nodup rfl hm')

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
  have hwt := watchesInv_of_xg hx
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
    hok, htmp,
    searchPrepMem_carve_sub_m newClauseArrs newClauseArrs_sub_preprocess
      Kissat.Proofs.Clause.newClauseArrs_nodup hm,
    ?_⟩
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (by decide) hge3)),
    ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge3))]
  intro r alen' wlen' wu' fred' ni' nr' vs' m' h' hpost hm'
  let vs'' := ArrVals.ofFn fun a => if a ∈ newClauseArrs then vs' a else vs a
  have hsub : ∀ a ∈ newClauseArrs, vs'' a = vs' a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_left ha
  have hout : ∀ a ∉ newClauseArrs, vs'' a = vs a := fun _ ha =>
    Kissat.Proofs.Search.arrVals_merge_eq_right ha
  have har'' : vs''.arena = vs'.arena := hsub .arena (by decide)
  have hwv'' : vs''.watch_vec = vs'.watch_vec := hsub .watch_vec (by decide)
  have hws'' : vs''.watch_stk = vs'.watch_stk := hsub .watch_stk (by decide)
  have hmk'' : vs''.mark = vs.mark := hout .mark (by decide)
  have hlm'' : vs''.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hll'' : vs''.last_learned = vs.last_learned := hout .last_learned (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := hsub .glue_used (by decide)
  have hsrch_dw := Kissat.Proofs.Clause.newClauseLarge_srch_watchOk
    (fun a ha => hx.lens a (newClauseArrs_sub_preprocess ha))
    hx.inv.witness.arena hwt hx.inv.witness.srch_ok hx.inv.watch_ok htmp hge3
    hpost.on_fail_alen (fun hr => (hpost.on_ok hr).1) rfl rfl rfl rfl hpost
  have hmw'' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs''.arena vs''.watch_vec vs''.watch_stk := by
    have hdm' : h'.dense_mode = 0#64 := hx.inv.dense_zero
    rw [ModeWatchesInv, ite_eq_left hdm', har'', hwv'', hws'']; exact hpost.ok.watches
  have htr'' := clauseTrailOk_congr (h' := h')
    (Kissat.Proofs.Clause.coreWitnessInv_toClauseTrailOk hx.inv.witness) rfl rfl rfl rfl
    (hout .values (by decide)) (hout .level (by decide)) (hout .reason (by decide))
    (hout .trail (by decide)) (hout .trail_pos (by decide)) (hout .frame_trail (by decide))
  have hx' : XgHdrInv F0 F_cur hp h' ext vs'' :=
    { geom := hx.geom
      bounds := searchHdrBounds_upd hx.bounds rfl hpost.ok.cur_vars_le hpost.ok.arena_len_le
        hpost.ok.wlen_le hx.bounds.dense.trail_end_le hx.bounds.dense.propagated_le
        hx.bounds.tmp_len_le hx.bounds.min_clr_len_le
      lens := arrLensOk_merge_sub newClauseArrs rfl hx.lens hpost.ok.arr_lens
      inv :=
        { witness := coreWitnessInv_of_clauseTrailOk htr'' hx.level0
            (har'' ▸ hpost.ok.arena) hmw'' (har'' ▸ hsrch_dw.1)
          watch_ok := Kissat.Proofs.Dense.denseWatchLargeOk_congr hsrch_dw.2 rfl rfl rfl rfl
            har''.symm hwv''.symm hws''.symm
          frame_dec_ok := searchFrameDecOk_of_zero hx.level0 vs''.frame_dec
          marks_clear := ⟨hmk'' ▸ hx.inv.marks_clear.1, hlm'' ▸ hx.inv.marks_clear.2⟩
          arena_nodup := har'' ▸ hpost.nodup_pres hx.inv.arena_nodup
          last_learned := fun i hi => by
            rw [hll'', har'']
            exact (hx.inv.last_learned i hi).imp id fun hmem => (hpost.old_refs _ hmem).1
          first_red_ok := har'' ▸ hpost.first_red_pres hx.inv.first_red_ok
          extend_len_le := hx.inv.extend_len_le, dense_zero := hx.inv.dense_zero
          swp_sched_len_le := by
            change (vs''.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
            rw [hgu'', hpost.glue_used_23_eq]; exact hx.inv.swp_sched_len_le }
      level0 := hx.level0 }
  exact hQ r h' vs'' m' rfl rfl hx.level0 rfl hpost.ret hx'
    (searchPrepMem_merge_sub_m newClauseArrs newClauseArrs_sub_preprocess
      Kissat.Proofs.Clause.newClauseArrs_nodup rfl hm')

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
