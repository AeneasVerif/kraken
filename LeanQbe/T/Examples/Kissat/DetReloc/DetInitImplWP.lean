/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.kissat_init_state_impl
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Relocation-Aware `kissat_init_state_impl` Post-Arenas WP (`Kissat.DetReloc.DetInitImplWP`)

Adapts the `init_arenas → init_header → zero_tables_part1 → zero_tables_part2` tail of
`kissat_init_state_impl_wp_gen` so `kissat_zero_tables_part1` and `kissat_zero_tables_part2`
receive `AllDataArrsInRData ρ₁ hd3` from `AllDataArrsInRData_of_initStateHdrOk`.
Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Internal

/-! ## 1. `detZeroTables1Spec` & `detZeroTables2Spec` -/

@[expose] public def detZeroTables1Spec (ρ₁ : Placement) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals wvals lmrk : List (BitVec 8))
      (wvec repr tmk trc wstk mstk gu ll : List (BitVec 32)) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      let mx := h.max_vars.toNat
      let mdepth := h.min_depth.toNat
      let wcap := h.wcap.toNat
      mx < 2 * dimacsBound ∧ mdepth ≤ 1000 ∧ wcap < 2 * dimacsBound ∧
      vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx ∧
      wstk.length = wcap ∧ mstk.length = 2 * mdepth ∧ gu.length = 64 ∧ ll.length = 16 ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.walk_vals wvals ⋆
        array (t := i8) h.lit_mark lmrk ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.repr repr ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        array (t := i32) h.tarjan_reach trc ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.min_stk mstk ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.last_learned ll ⋆ R) m ∧
      ∀ m',
        let wstk' := if 0 < wcap then wstk.set 0 0#32 else wstk
        (Eq (h.At hp) ⋆ array (t := i8) h.values (List.replicate (2 * mx) 0#8) ⋆
          array (t := i8) h.walk_vals (List.replicate (2 * mx) 0#8) ⋆
          array (t := i8) h.lit_mark (List.replicate (2 * mx) 0#8) ⋆
          array (t := i32) h.watch_vec (List.replicate (4 * mx) 0#32) ⋆
          array (t := i32) h.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
          array (t := i32) h.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
          array (t := i32) h.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆
          array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.min_stk (List.replicate (2 * mdepth) 0#32) ⋆
          array (t := i32) h.glue_used (List.replicate 64 0#32) ⋆
          array (t := i32) h.last_learned (List.replicate 16 0xFFFFFFFF#32) ⋆ R) m' →
        Q () m'

@[expose] public def detZeroTables2Spec (ρ₁ : Placement) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (mrk ph ptgt pbst wbst : List (BitVec 8))
      (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
      (sc sig : List (BitVec 64)) (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      let mx := h.max_vars.toNat
      mx < 2 * dimacsBound ∧
      mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
      wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
      hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
      qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
      sc.length = mx ∧ sig.length = mx ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i8) h.phases ph ⋆
        array (t := i8) h.phases_target ptgt ⋆ array (t := i8) h.phases_best pbst ⋆
        array (t := i8) h.walk_best wbst ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos pos ⋆
        array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.frame_trail ftrl ⋆
        array (t := i32) h.frame_dec fdec ⋆ array64 h.score sc ⋆
        array64 h.sim_sig sig ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i8) h.mark (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases_target (List.replicate mx 0#8) ⋆
          array (t := i8) h.phases_best (List.replicate mx 0#8) ⋆
          array (t := i8) h.walk_best (List.replicate mx 1#8) ⋆
          array (t := i32) h.flags (List.replicate mx 0#32) ⋆
          array (t := i32) h.level (List.replicate mx 0#32) ⋆
          array (t := i32) h.reason (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.heap (List.replicate mx 0#32) ⋆
          array (t := i32) h.pos (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_prev (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_next (List.replicate mx 0xFFFFFFFF#32) ⋆
          array (t := i32) h.q_stamp (List.replicate mx 0#32) ⋆
          array (t := i32) h.frame_trail (List.replicate (mx + 1) 0#32) ⋆
          array (t := i32) h.frame_dec (List.replicate (mx + 1) 0xFFFFFFFF#32) ⋆
          array64 h.score (List.replicate mx 0#64) ⋆
          array64 h.sim_sig (List.replicate mx 0#64) ⋆ R) m' → Q () m'

public theorem detZeroTables1Spec_le (ρ₁ : Placement) :
    (detZeroTables1Spec ρ₁).Le kissatZeroTables1Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
    _, hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm, hQ⟩
  exact ⟨h, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
    hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm, hQ⟩

public theorem detZeroTables2Spec_le (ρ₁ : Placement) :
    (detZeroTables2Spec ρ₁).Le kissatZeroTables2Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs,
    ftrl, fdec, sc, sig, R, _, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13,
    l14, l15, l16, l17, hm, hQ⟩
  exact ⟨h, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs,
    ftrl, fdec, sc, sig, R, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13,
    l14, l15, l16, l17, hm, hQ⟩

/-! ## 2. Private Separation & `InitStateHdrOk` Builders -/

private theorem sep_st_unfocus_hdr {H B1 R2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (B1 ⋆ R2 ⋆ R)) m) : (B1 ⋆ H ⋆ (R2 ⋆ R)) m := sep_ac h

private theorem sep_st_pull_reg {B1 H R2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ H ⋆ (R2 ⋆ R)) m) : (R2 ⋆ (B1 ⋆ H ⋆ R)) m := sep_ac h

private theorem sep_st_for_zt1 {P1 P2 DYN PAD B1 H R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2 ⋆ DYN ⋆ PAD) ⋆ (B1 ⋆ H ⋆ R)) m) :
    ((H ⋆ P1) ⋆ (B1 ⋆ P2 ⋆ DYN ⋆ PAD ⋆ R)) m := sep_ac h

private theorem sep_st_for_zt2 {H P1 B1 P2 DYN PAD R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ P1) ⋆ (B1 ⋆ P2 ⋆ DYN ⋆ PAD ⋆ R)) m) :
    ((H ⋆ P2) ⋆ (B1 ⋆ P1 ⋆ DYN ⋆ PAD ⋆ R)) m := sep_ac h

private theorem sep_st_finish {H P2 B1 P1 DYN PAD R : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ P2) ⋆ (B1 ⋆ P1 ⋆ DYN ⋆ PAD ⋆ R)) m) :
    (B1 ⋆ H ⋆ (P1 ⋆ P2 ⋆ DYN ⋆ PAD) ⋆ R) m := sep_ac h

private theorem sep_st_zt1_call
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 Rest : Mem 64 → Prop} {m : Mem 64}
    (h : ((H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11)) ⋆ Rest) m) :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ Rest) m := sep_ac h

private theorem sep_st_zt1_ret
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ Rest) m) :
    ((H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11)) ⋆ Rest) m := sep_ac h

private theorem sep_st_zt2_call
    {H B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 Rest : Mem 64 → Prop}
    {m : Mem 64}
    (h : ((H ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17)) ⋆ Rest) m) :
    (H ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17 ⋆ Rest) m := sep_ac h

private theorem sep_st_zt2_ret
    {H B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 Rest : Mem 64 → Prop}
    {m : Mem 64}
    (h : (H ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17 ⋆ Rest) m) :
    ((H ⋆ (B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9 ⋆ B10 ⋆ B11 ⋆ B12 ⋆ B13 ⋆
      B14 ⋆ B15 ⋆ B16 ⋆ B17)) ⋆ Rest) m := sep_ac h

private theorem wcap_pos_of_avail_dyn {adyn : Nat} (had : 40 ≤ adyn) :
    1 ≤ fullInitWp adyn := by
  have h1 : fullInitAp adyn ≤ (adyn / 8 * 3) / 5 := Nat.min_le_left _ _
  unfold fullInitWp fullInitRp
  omega

private theorem initArenas_initHeader_hdrOk_det
    {hd0 : FullHdr} {d' : KissatDimacs}
    {hdr_addr cnf_ptr fuel max_v del_cap ext_cap scr_cap : BitVec 64}
    {avail avail_dyn mv nc j : Nat} {cnfBytes rest : List UInt8}
    (hd_eq : hd0.d = d')
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hdcur : d'.cur = cnf_ptr + BitVec.ofNat 64 j) (hdval : d'.val = BitVec.ofNat 64 nc)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (havail_ge : fullHdrBytes ≤ avail) (hhp_fit : hdr_addr.toNat + avail < 2 ^ 64)
    (hmax_ge : mv ≤ max_v.toNat) (hmax_lt : max_v.toNat < 2 * dimacsBound)
    (hdel_lt : del_cap.toNat < dimacsBound) (hext_lt : ext_cap.toNat < dimacsBound)
    (hscr_lt : scr_cap.toNat < dimacsBound)
    (hadyn_ge : 40 ≤ avail_dyn)
    (hsize : Spec.Internal.fullFixedBytes max_v.toNat + 12 * del_cap.toNat + 4 * ext_cap.toNat +
      4 * scr_cap.toNat + avail_dyn ≤ avail) :
    let hd1 := ((hd0.set_delayed_cap del_cap).set_extend_cap ext_cap).set_scratch_cap scr_cap
    let hd2 := initArenasUpd hd1 hdr_addr max_v.toNat avail_dyn
    let hd3 := initHeaderUpd hd2 (BitVec.ofNat 64 mv) max_v fuel
    InitStateHdrOk hd3 hdr_addr avail cnf_ptr cnfBytes j rest fuel := by
  intro hd1 hd2 hd3
  have hdim_lt : 2 * dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have had_lt : avail_dyn < 2 ^ 64 := by
    have : avail < 2 ^ 64 := by omega
    omega
  have hap_bnd : fullInitAp avail_dyn ≤ 134217727 := Nat.min_le_right _ _
  have hrp_bnd : fullInitRp avail_dyn ≤ 22369622 := by unfold fullInitRp; omega
  have hwp_bnd : fullInitWp avail_dyn ≤ 134217727 := Nat.min_le_right _ _
  have hap_rp := fullInitAp_add_rp_le avail_dyn
  have hwp_pos : 1 ≤ fullInitWp avail_dyn := wcap_pos_of_avail_dyn hadyn_ge
  have hwp_le : fullInitWp avail_dyn ≤
      avail_dyn / 8 - fullInitAp avail_dyn - fullInitRp avail_dyn :=
    Nat.min_le_left _ _
  have hdyn_sum : 8 * fullInitAp avail_dyn + 8 * fullInitWp avail_dyn +
      8 * fullInitRp avail_dyn ≤ avail_dyn := by
    omega
  have hdb_eq : 2 * 134217727 < 2 * dimacsBound := by unfold dimacsBound; decide
  have hrp_eq : 2 * 22369622 < 2 * dimacsBound := by unfold dimacsBound; decide
  have hd3_d : hd3.d = d' := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd]
    simpa [FullHdr.set_delayed_cap, FullHdr.set_extend_cap, FullHdr.set_scratch_cap] using hd_eq
  have hd3_mv : hd3.d.mv = BitVec.ofNat 64 mv := by rw [hd3_d, hdmv]
  have hd3_nc : hd3.d.nc = BitVec.ofNat 64 nc := by rw [hd3_d, hdnc]
  have hd3_cur : hd3.d.cur = cnf_ptr + BitVec.ofNat 64 j := by rw [hd3_d, hdcur]
  have hd3_val : hd3.d.val = BitVec.ofNat 64 nc := by rw [hd3_d, hdval]
  have hmv_to : (BitVec.ofNat 64 mv).toNat = mv := by grind
  have hnc_to : (BitVec.ofNat 64 nc).toNat = nc := by grind
  have hd3_maxv : hd3.max_vars = max_v := rfl
  have hd3_bva : hd3.bva_cap = max_v - BitVec.ofNat 64 mv := rfl
  have hd3_del : hd3.delayed_cap = del_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hd3_ext : hd3.extend_cap = ext_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hd3_scr : hd3.scratch_cap = scr_cap := by
    dsimp only [hd3, hd2, hd1, initHeaderUpd, initArenasUpd, initPtrsUpd,
      FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
  have hd3_ac : hd3.arena_cap = BitVec.ofNat 64 (2 * fullInitAp avail_dyn) := rfl
  have hd3_wc : hd3.wcap = BitVec.ofNat 64 (2 * fullInitWp avail_dyn) := rfl
  have hd3_rc : hd3.red_cap = BitVec.ofNat 64 (2 * fullInitRp avail_dyn) := rfl
  have hac_to : hd3.arena_cap.toNat = 2 * fullInitAp avail_dyn := by grind
  have hwc_to : hd3.wcap.toNat = 2 * fullInitWp avail_dyn := by grind
  have hrc_to : hd3.red_cap.toNat = 2 * fullInitRp avail_dyn := by grind
  have hbva_to : hd3.bva_cap.toNat = max_v.toNat - mv := by grind
  have hec_shl : ext_cap <<< (2 : Nat) = BitVec.ofNat 64 (4 * ext_cap.toNat) := by grind
  have hdel_mul : del_cap * 12#64 = BitVec.ofNat 64 (12 * del_cap.toNat) := by grind
  have hd3_wstk_eq : hd3.watch_stk = hd3.arena + BitVec.ofNat 64 (4 * hd3.arena_cap.toNat) := by
    rw [hac_to, show 4 * (2 * fullInitAp avail_dyn) = 8 * fullInitAp avail_dyn by omega]
    rfl
  have hd3_del_eq : hd3.delayed = hd3.watch_stk + BitVec.ofNat 64 (4 * hd3.wcap.toNat) := by
    rw [hwc_to, show 4 * (2 * fullInitWp avail_dyn) = 8 * fullInitWp avail_dyn by omega]
    rfl
  have hd3_red_eq : hd3.red_refs = hd3.delayed + BitVec.ofNat 64 (12 * hd3.delayed_cap.toNat) := by
    have h1d : hd1.delayed_cap = del_cap := by
      dsimp only [hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
    have h1pd : (initPtrsUpd hd1 hdr_addr max_v.toNat).delayed_cap = del_cap := by
      dsimp only [initPtrsUpd, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
        FullHdr.set_delayed_cap]
    dsimp only [hd3, hd2, initHeaderUpd, initArenasUpd]
    rw [h1pd, h1d, hdel_mul]
  have hd3_ext_eq : hd3.extend_stk = hd3.red_refs + BitVec.ofNat 64 (4 * hd3.red_cap.toNat) := by
    rw [hrc_to, show 4 * (2 * fullInitRp avail_dyn) = 8 * fullInitRp avail_dyn by omega]
    rfl
  have hd3_scr_eq : hd3.scratch_buf =
      hd3.extend_stk + BitVec.ofNat 64 (4 * hd3.extend_cap.toNat) := by
    have he1 : (initPtrsUpd hd1 hdr_addr max_v.toNat).extend_cap = ext_cap := by
      dsimp only [initPtrsUpd, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
        FullHdr.set_delayed_cap]
    have he2 : hd1.extend_cap = ext_cap := by
      dsimp only [hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap, FullHdr.set_delayed_cap]
    dsimp only [hd3, hd2, initHeaderUpd, initArenasUpd]
    rw [he1, he2, hec_shl]
  have hd3_ptrs_eq : initPtrsUpd hd3 hdr_addr hd3.max_vars.toNat = hd3 := by
    rw [hd3_maxv]
    dsimp only [initPtrsUpd, hd3, hd2, initHeaderUpd, initArenasUpd]
  have hd3_hdr_eq : initHeaderUpd hd3 hd3.d.mv hd3.max_vars fuel = hd3 := by
    rw [hd3_mv, hd3_maxv]
    dsimp only [hd3, initHeaderUpd]
  exact
    { mv_lt := by rw [hd3_mv, hmv_to]; exact hmv_lt
    , max_vars_eq := by rw [hd3_maxv, hd3_mv, hmv_to, hbva_to]; omega
    , max_vars_lt := by rw [hd3_maxv]; exact hmax_lt
    , nc_lt := by rw [hd3_nc, hnc_to]; exact hnc_lt
    , arena_cap_lt := by rw [hac_to]; omega
    , wcap_pos := by rw [hwc_to]; omega
    , wcap_lt := by rw [hwc_to]; omega
    , delayed_cap_lt := by rw [hd3_del]; exact hdel_lt
    , red_cap_lt := by rw [hrc_to]; omega
    , extend_cap_lt := by rw [hd3_ext]; exact hext_lt
    , scratch_cap_lt := by rw [hd3_scr]; exact hscr_lt
    , avail_ge := havail_ge
    , hp_fit := hhp_fit
    , hsize := by rw [hd3_maxv, hac_to, hwc_to, hd3_del, hrc_to, hd3_ext, hd3_scr]; omega
    , ptrs_eq := hd3_ptrs_eq
    , watch_stk_eq := hd3_wstk_eq
    , delayed_eq := hd3_del_eq
    , red_refs_eq := hd3_red_eq
    , extend_stk_eq := hd3_ext_eq
    , scratch_buf_eq := hd3_scr_eq
    , header_eq := hd3_hdr_eq
    , parse_ok := by rw [hd3_mv, hd3_nc, hmv_to, hnc_to]; exact hparse
    , j_le := hj
    , drop_eq := hdrop
    , d_cur_eq := hd3_cur
    , d_val_eq := by rw [hd3_val, hd3_nc] }

private theorem init_state_pack_arrs_det {hd3 : FullHdr} {hdr_addr : BitVec 64} {avail : Nat}
    {wstk' : List (BitVec 32)}
    {a : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
      hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat}
    (hwl : wstk'.length = hd3.wcap.toNat)
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Eq (hd3.At hdr_addr) ⋆ initZeroedPart2Arrs hd3) ⋆
      (bytes cnf_ptr cnfBytes ⋆ initZeroedPart1Arrs hd3 wstk' ⋆
        initDynArrsMem hd3 a ⋆ initPad hd3 avail ⋆ R)) m) :
    ∃ a' : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
        hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat,
      (bytes cnf_ptr cnfBytes ⋆ Eq (hd3.At hdr_addr) ⋆
        initStateArrsMem hd3 avail a' ⋆ R) m := by
  let a' : InitDynArrs hd3.max_vars.toNat hd3.arena_cap.toNat hd3.wcap.toNat
      hd3.delayed_cap.toNat hd3.red_cap.toNat hd3.extend_cap.toNat hd3.scratch_cap.toNat :=
    { trl := a.trl, tpos := a.tpos, tmp := a.tmp, mclr := a.mclr, shrk := a.shrk
    , wsort := a.wsort, ws1 := a.ws1, ws2 := a.ws2, arena := a.arena, wstk := wstk'
    , del := a.del, red := a.red, ext := a.ext, sbuf := a.sbuf
    , ok := ⟨a.ok.1, a.ok.2.1, a.ok.2.2.1, a.ok.2.2.2.1, a.ok.2.2.2.2.1, a.ok.2.2.2.2.2.1,
        a.ok.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.1, hwl,
        a.ok.2.2.2.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.2.2.2.1,
        a.ok.2.2.2.2.2.2.2.2.2.2.2.2.1, a.ok.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  refine ⟨a', ?_⟩
  have hdyneq : initDynArrsMem hd3 a = initDynArrsMem hd3 a' := rfl
  rw [hdyneq] at hm
  unfold initStateArrsMem
  exact sep_st_finish hm

/-! ## 3. Public Post-Arenas Tail for `detEnv ρ₁` -/

public theorem init_state_post_arenas_det (Γ : Env) (ρ₁ : Placement)
    (hArenas : Γ.Has "kissat_init_arenas" kissatInitArenasSpec)
    (hInitHdr : Γ.Has "kissat_init_header" kissatInitHeaderSpec)
    (hZt1 : Γ.Has "kissat_zero_tables_part1" (detZeroTables1Spec ρ₁))
    (hZt2 : Γ.Has "kissat_zero_tables_part2" (detZeroTables2Spec ρ₁))
    {cnf_ptr hdr_addr avail fuel max_v dc ec sc dn : Val i64}
    {cnfBytes rest : List UInt8} {R : Mem 64 → Prop} {mv nc j : Nat}
    {hd0 : FullHdr} {Q : Post [Ty.bool]} {X : XPost} {m2 : Mem 64}
    (hcarve : ρ₁.base 2 = hdr_addr + fullHdrBytes64)
    (hav_rdata : avail.toNat ≤ fullHdrBytes + ρ₁.size 2)
    (hd_eq : hd0.d =
      { mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc
      , cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc })
    (hmv_lt : mv < dimacsBound) (hnc_lt : nc < dimacsBound)
    (hparse : parseHeader cnfBytes = some (mv, nc, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : List.drop j cnfBytes = rest)
    (h1152 : fullHdrBytes ≤ avail.toNat) (hfit : hdr_addr.toNat + avail.toNat < 2 ^ 64)
    (hmax_ge : mv ≤ max_v.toNat) (hmax_lt : max_v.toNat < 2 * dimacsBound)
    (hdc_lt : dc.toNat < dimacsBound) (hec_lt : ec.toNat < dimacsBound)
    (hsc_lt : sc.toNat < dimacsBound)
    (hsz_max : Spec.Internal.fullFixedBytes max_v.toNat + nc * 40 + 136 ≤ avail.toNat)
    (hdn_eq : dn.toNat = 12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat)
    (hdn_le : dn.toNat + 40 ≤ avail.toNat - Spec.Internal.fullFixedBytes max_v.toNat)
    (hm : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).toBytes.At
        hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆
        (region (hdr_addr + fullHdrBytes64) (avail.toNat - fullHdrBytes) ⋆ R))) m2)
    (hOk : ∀ (hd : FullHdr)
        (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_arenas"
        (Arg.var hdr_addr, Arg.var hdr_addr, Arg.var max_v,
          Arg.var (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn),
          PUnit.unit)
        fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := []) "kissat_init_header"
          (Arg.var hdr_addr, Arg.var (BitVec.ofNat 64 mv), Arg.var max_v, Arg.var fuel, PUnit.unit)
          fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part1"
            (Arg.var hdr_addr, PUnit.unit)
            fun _ =>
            Expr.call (as := [i64]) (bs := []) "kissat_zero_tables_part2"
              (Arg.var hdr_addr, PUnit.unit)
              fun _ =>
              Expr.ret (Arg.imm true, PUnit.unit)) m2 := by
  have hm' : (Eq ((((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc).At hdr_addr) ⋆
      (bytes cnf_ptr cnfBytes ⋆
        region (hdr_addr + fullHdrBytes64) (avail.toNat - fullHdrBytes) ⋆ R)) m2 := sep_ac hm
  have hfx_lt : Spec.Internal.fullFixedBytes max_v.toNat < 2 ^ 64 :=
    Nat.lt_trans (fullFixedBytes_lt hmax_lt) (by decide)
  have hadyn_to : (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat =
      avail.toNat - Spec.Internal.fullFixedBytes max_v.toNat - dn.toNat := by grind
  c0_hcall hArenas
  refine ⟨_, _, hmax_lt, hdc_lt, hec_lt, hm', ?_⟩
  intro m1 hm1
  c0_hfast_nogrp
  c0_hcall hInitHdr
  refine ⟨_, _, hm1, ?_⟩
  intro m3 hm3
  have hadyn_40 :
      40 ≤ (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat := by
    grind
  have hsz_ok : Spec.Internal.fullFixedBytes max_v.toNat +
      12 * dc.toNat + 4 * ec.toNat + 4 * sc.toNat +
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat ≤
      avail.toNat := by grind
  have hsOk := initArenas_initHeader_hdrOk_det (fuel := fuel) hd_eq hmv_lt hnc_lt
    rfl rfl rfl rfl hparse hj hdrop h1152 hfit
    hmax_ge hmax_lt hdc_lt hec_lt hsc_lt hadyn_40 hsz_ok
  have hAll : AllDataArrsInRData ρ₁ _ :=
    AllDataArrsInRData_of_initStateHdrOk hcarve hav_rdata hsOk
  have hm3_un := sep_st_pull_reg (sep_st_unfocus_hdr hm3)
  obtain ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    wvec, repr, tmk, trc, mstk, gu, ll, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
    sc_arr, sig_arr, dynArr,
    hv, hwv, hlm, hwvc, hrp, htm, htr, hms, hgu, hll, hmk, hph, hpt, hpb, hwb,
    hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs, hft, hfd, hsc_l, hsg_l, hm_pre⟩ :=
    sep_mono (fun _ hr => full_avail_to_pre_arrays (initGeom_of_hdrOk hsOk) hr)
      hm3_un |> fun h => by
        simp only [sep_ex_l, sep_pure_l] at h
        exact h
  have hm_zt1 := sep_st_for_zt1 hm_pre
  rw [prePart1Arrs_eq] at hm_zt1
  have hmdepth_eq : ((initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel).min_depth).toNat =
      Spec.Internal.fullMinDepthOf max_v.toNat := by
    have hpt : (initHeaderUpd (initArenasUpd
        (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
        hdr_addr max_v.toNat
        (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
        (BitVec.ofNat 64 mv) max_v fuel).min_depth =
        BitVec.ofNat 64 (Spec.Internal.fullMinDepthOf max_v.toNat) := by
      have hp := hsOk.ptrs_eq
      rw [← hp]
      rfl
    rw [hpt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Proofs.Internal.fullMinDepthOf_le max_v.toNat)
        (by decide : 1000 < 2 ^ 64))]
  c0_hfast_nogrp
  c0_hcall hZt1
  refine ⟨_, vals, wvals, lmrk, wvec, repr, tmk, trc, dynArr.wstk, mstk, gu, ll, _,
    hAll, hsOk.max_vars_lt, by rw [hmdepth_eq]; exact Proofs.Internal.fullMinDepthOf_le _,
    hsOk.wcap_lt, hv, hwv, hlm, hwvc, hrp, htm, htr, dynArr.ok.2.2.2.2.2.2.2.2.2.1,
    by rw [hmdepth_eq]; exact hms, hgu, hll, sep_st_zt1_call hm_zt1, ?_⟩
  intro m4 _ hm4
  have hm4_z := sep_st_zt1_ret hm4
  rw [hmdepth_eq] at hm4_z
  change ((Eq ((initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel).At hdr_addr) ⋆
    initZeroedPart1Arrs (initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel)
      (if 0 < (initHeaderUpd (initArenasUpd
        (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
        hdr_addr max_v.toNat
        (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
        (BitVec.ofNat 64 mv) max_v fuel).wcap.toNat
       then dynArr.wstk.set 0 0#32 else dynArr.wstk)) ⋆ _) m4 at hm4_z
  have hm4_zt2 := sep_st_for_zt2 hm4_z
  rw [prePart2Arrs_eq] at hm4_zt2
  c0_hfast_nogrp
  c0_hcall hZt2
  refine ⟨_, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl,
    fdec, sc_arr, sig_arr, _, hAll, hsOk.max_vars_lt,
    hmk, hph, hpt, hpb, hwb, hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs, hft, hfd,
    hsc_l, hsg_l, sep_st_zt2_call hm4_zt2, ?_⟩
  intro m5 hm5
  have hm5_z := sep_st_zt2_ret hm5
  change ((Eq ((initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel).At hdr_addr) ⋆
    initZeroedPart2Arrs (initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel)) ⋆ _) m5 at hm5_z
  have hwl' : (if 0 < (initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel).wcap.toNat
      then dynArr.wstk.set 0 0#32 else dynArr.wstk).length =
      (initHeaderUpd (initArenasUpd
      (((hd0.set_delayed_cap dc).set_extend_cap ec).set_scratch_cap sc)
      hdr_addr max_v.toNat
      (avail - BitVec.ofNat 64 (Spec.Internal.fullFixedBytes max_v.toNat) - dn).toNat)
      (BitVec.ofNat 64 mv) max_v fuel).wcap.toNat := by
    split <;> simp [dynArr.ok.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨a', hm_final⟩ := init_state_pack_arrs_det hwl' hm5_z
  c0_hfast_nogrp
  exact hOk _ a' j rest m5 hsOk hm_final

end LeanQbe.T.Examples.Kissat.DetReloc
