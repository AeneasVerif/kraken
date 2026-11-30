/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Helper Invariants & Step Lemmas for `kissat_move_redundant_buffered`
(`Proofs.Collect.MoveRedBufferedHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect

private theorem val_pair_of_div2 {vals : List (BitVec 8)} {lit v : Nat}
    (hdiv : lit / 2 = v) (hval : vals[lit]?.getD 0#8 = 1#8) :
    vals[2 * v]?.getD 0#8 = 1#8 ∨ vals[2 * v + 1]?.getD 0#8 = 1#8 := by
  have hm : lit = 2 * v ∨ lit = 2 * v + 1 := by omega
  rcases hm with hm | hm
  · left; rw [← hm]; exact hval
  · right; rw [← hm]; exact hval

private theorem bv32_ofNat_toNat_id {n : Nat} (hlt : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

@[expose] public def EndBufInv (h : FullHdr) (arPre : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (hp bufPtr : BitVec 64)
    (first_red dst bufLen redWords : Nat) (R : Mem 64 → Prop) :
    (Nat × Nat × Nat) → Mem 64 → Prop
  | (r, mid, blen), m =>
    mid + blen = r ∧
    first_red ≤ mid ∧
    r ≤ dst ∧
    blen ≤ redWords ∧
    ∃ arCurr bufCurr rsnsCurr : List (BitVec 32),
      arCurr.length = dst ∧
      bufCurr.length = bufLen ∧
      rsnsCurr.length = rsns.length ∧
      (∀ i < first_red, arCurr[i]? = arPre[i]?) ∧
      (∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?) ∧
      MoveRangeChain arPre first_red r blen ∧
      MoveRangeChain arPre r dst (redWords - blen) ∧
      MoveRangeChain arCurr first_red mid 0 ∧
      MoveRangeChain bufCurr 0 blen blen ∧
      (∀ ir, RefInChain arCurr first_red mid ir →
        (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
        ∃ src, RefInChain arPre first_red r src ∧
          (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
          arCurr[ir + 1]? = arPre[src + 1]? ∧
          (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
          ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?) ∧
      (∀ rp, RefInChain bufCurr 0 blen rp →
        (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        ∃ src_c, RefInChain arPre first_red r src_c ∧
          (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
          (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
          (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
            bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
          ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
            (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
            rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
              BitVec.ofNat 32 src_c ∧
            MoveLiveRsn arPre vals rsns first_red dst
              (bufCurr[rp + 1]?.getD 0#32).toNat)) ∧
      (∀ v < h.cur_vars.toNat,
        let r0 := rsns[v]?.getD 0xFFFFFFFF#32
        if MoveLiveRsn arPre vals rsns first_red dst v ∧
            r0.toNat < r ∧
            (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
        then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
          first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧
          RefInChain arCurr first_red mid r' ∧
          (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
          ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
            arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
        else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0) ∧
      (∀ v < h.cur_vars.toNat,
        let r0 := rsns[v]?.getD 0xFFFFFFFF#32
        MoveLiveRsn arPre vals rsns first_red dst v →
        r0.toNat < r →
        (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
        ∃ rp, RefInChain bufCurr 0 blen rp ∧
          (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
          bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
          (∀ rp2, RefInChain bufCurr 0 blen rp2 →
            (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
            bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) m

public theorem end_buf_red_step_inv {h : FullHdr}
    {arPre arCurr bufCurr buf' rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r mid dst blen bufLen redWords rwRem : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hcv_bd : h.cur_vars.toNat < 2 * dimacsBound) (_hbuf_bd : bufLen < 2 * dimacsBound)
    (huniq : MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat first_red dst)
    (hdst_bd : dst < 2 * dimacsBound) (hmid_blen : mid + blen = r) (hfr_mid : first_red ≤ mid)
    (_hblen_le : blen ≤ redWords) (har_len : arCurr.length = dst)
    (_hbuf_len : bufCurr.length = bufLen) (hrsns_len : rsnsCurr.length = rsns.length)
    (hpre : ∀ i < first_red, arCurr[i]? = arPre[i]?)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hmv_irred : MoveRangeChain arCurr first_red mid 0)
    (hmv_buf : MoveRangeChain bufCurr 0 blen blen)
    (hirred_blk : ∀ ir, RefInChain arCurr first_red mid ir →
      (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain arPre first_red r src ∧
        (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
        arCurr[ir + 1]? = arPre[src + 1]? ∧
        (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?)
    (hbuf_blk : ∀ rp, RefInChain bufCurr 0 blen rp →
      (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
      ∃ src_c, RefInChain arPre first_red r src_c ∧
        (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
        (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
          bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
        ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
          rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src_c ∧
          MoveLiveRsn arPre vals rsns first_red dst
            (bufCurr[rp + 1]?.getD 0#32).toNat))
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hbuf_rsns : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      MoveLiveRsn arPre vals rsns first_red dst v → r0.toNat < r →
      (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
      ∃ rp, RefInChain bufCurr 0 blen rp ∧
        (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
        (∀ rp2, RefInChain bufCurr 0 blen rp2 →
          (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp))
    {hdr sz : BitVec 32} (hhdr : arPre[r]? = some hdr) (hsz : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hred : (hdr &&& 0x00400000#32) ≠ 0#32)
    (hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hmv_rem' : MoveRangeChain arPre (r + (3 + sz.toNat)) dst rwRem)
    (hrw_eq : blen + (3 + sz.toNat) + rwRem = redWords)
    (hbuf'_len : buf'.length = bufLen) (hbuf'_pre : ∀ k < blen, buf'[k]? = bufCurr[k]?)
    (hbuf'_tail : ∀ k, 2 ≤ k → k < 3 + sz.toNat → buf'[blen + k]? = arPre[r + k]?)
    (hbuf'_hdr_clean : (buf'[blen]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hbuf'_hdr_red : (buf'[blen]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32)
    (hbuf'_live : (buf'[blen]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
      ∃ v, v < h.cur_vars.toNat ∧ buf'[blen + 1]? = some (BitVec.ofNat 32 v) ∧
        rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
        MoveLiveRsn arPre vals rsns first_red dst v)
    (hbuf'_none : (buf'[blen]?.getD 0#32 &&& 0x00200000#32) = 0#32 →
      ∀ v < h.cur_vars.toNat, MoveLiveRsn arPre vals rsns first_red dst v →
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr buf' ⋆ R) m') :
    EndBufInv h arPre vals rsns hp bufPtr first_red dst bufLen redWords R
      (r + (3 + sz.toNat), mid, blen + (3 + sz.toNat)) m' := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hhdr_d : arPre[r]?.getD 0#32 = hdr := by rw [hhdr, Option.getD_some]
  have hsz_d : (arPre[r + 2]?.getD 0#32).toNat = sz.toNat := by rw [hsz, Option.getD_some]
  have hclean_r : (arPre[r]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by rw [hhdr_d]; exact hclean
  have hred_r : (arPre[r]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 := by rw [hhdr_d]; exact hred
  have hmv_pre' : MoveRangeChain arPre first_red (r + 3 + sz.toNat) (blen + 3 + sz.toNat) :=
    moveRangeChain_snoc_rw hmv_pre (by omega) hclean_r (by rw [hsz_d]; exact hsz3)
      (by rw [hsz_d]) (by rw [hhdr_d, hsz_d, ite_eq_left hred]; omega)
  have hbuf'_pre_m := moveRangeChain_congr hmv_buf (fun i _ hi => hbuf'_pre i hi)
  have hbuf'_2 : buf'[blen + 2]? = some sz := by rw [hbuf'_tail 2 (by omega) (by omega), hsz]
  have hbuf'_sz : (buf'[blen + 2]?.getD 0#32).toNat = sz.toNat := by
    rw [hbuf'_2, Option.getD_some]
  have hmv_buf' : MoveRangeChain buf' 0 (blen + 3 + sz.toNat) (blen + 3 + sz.toNat) :=
    moveRangeChain_snoc_rw hbuf'_pre_m (by omega) hbuf'_hdr_clean (by rw [hbuf'_sz]; exact hsz3)
      (by rw [hbuf'_sz]) (by rw [hbuf'_sz, ite_eq_left hbuf'_hdr_red]; omega)
  refine ⟨by omega, hfr_mid, by omega, by omega, arCurr, buf', rsnsCurr, har_len, hbuf'_len,
    hrsns_len, hpre, fun i hi1 hi2 => hsuf i (by omega) hi2,
    by simpa only [Nat.add_assoc] using hmv_pre', ?_, hmv_irred,
    by simpa only [Nat.add_assoc] using hmv_buf', fun ir hir => ?_, fun rp hrp => ?_,
    fun v hv => ?_, fun v hv hlive hr0_lt hr0_red => ?_, hm'⟩
  · have hrem_eq : redWords - (blen + (3 + sz.toNat)) = rwRem := by omega
    rw [hrem_eq]; exact hmv_rem'
  · obtain ⟨h0, src, hsrc, hni, h1, hsz_s, hcp_s⟩ := hirred_blk ir hir
    exact ⟨h0, src, refInChain_append_left (by omega) hsrc, hni, h1, hsz_s, hcp_s⟩
  · rw [show blen + (3 + sz.toNat) = blen + 3 + sz.toNat by omega] at hrp
    rcases refInChain_split hbuf'_pre_m hrp with hrp_pre | hrp_new
    · have hrp_b := refInChain_bounds hrp_pre
      have hrp_old := refInChain_congr hrp_pre (fun i _ hi => (hbuf'_pre i hi).symm)
      obtain ⟨hr1, src_c, hsrc, hsrc_red, hsrc_sz, hsrc_lits, hsrc_live⟩ := hbuf_blk rp hrp_old
      have hfit_rp := (refInChain_of_moveRangeChain hmv_buf hrp_old).2.2.2
      have heq_rp0 : buf'[rp]? = bufCurr[rp]? := hbuf'_pre rp (by omega)
      have heq_rp1 : buf'[rp + 1]? = bufCurr[rp + 1]? := hbuf'_pre (rp + 1) (by omega)
      have heq_rp2 : buf'[rp + 2]? = bufCurr[rp + 2]? := hbuf'_pre (rp + 2) (by omega)
      refine ⟨by rw [heq_rp0]; exact hr1, src_c, refInChain_append_left (by omega) hsrc, hsrc_red,
        by rw [heq_rp2]; exact hsrc_sz, fun j hj => ?_, fun hlive_rp => ?_⟩
      · rw [heq_rp2] at hj; rw [hbuf'_pre (rp + 3 + j) (by omega)]; exact hsrc_lits j hj
      · rw [heq_rp0] at hlive_rp; rw [heq_rp1]; exact hsrc_live hlive_rp
    · have hrp_eq : rp = blen := refInChain_single (by rw [hbuf'_sz]) hrp_new
      subst rp
      refine ⟨hbuf'_hdr_red, r, ?_, hred_r, by rw [hsz_d, hbuf'_sz],
        fun j hj => ?_, fun hlive_rp => ?_⟩
      · exact refInChain_append_right hmv_pre
          (RefInChain.head (by omega) hclean_r (by rw [hsz_d]; exact hsz3) (by rw [hsz_d]; omega))
      · rw [hbuf'_sz] at hj; simp only [Nat.add_assoc]
        exact hbuf'_tail (3 + j) (by omega) (by omega)
      · obtain ⟨v, hv, hv1, hrs, hml⟩ := hbuf'_live hlive_rp
        have hv1_d : buf'[blen + 1]?.getD 0#32 = BitVec.ofNat 32 v := by rw [hv1, Option.getD_some]
        rw [hv1_d, bv32_ofNat_toNat_id (by omega)]
        exact ⟨hv, hrs, hml⟩
  · dsimp only
    by_cases hcond : MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r + (3 + sz.toNat) ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
    · have hr0_lt_r : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r := by
        rcases refInChain_in_prefix_or_curr hmv_pre hclean_r (by rw [hsz_d]; exact hsz3)
          (by rw [hsz_d]; omega) hcond.1.2.2.1 (by rw [hsz_d]; omega) with h1 | h2
        · have := (refInChain_bounds h1).2; omega
        · exfalso; rw [h2] at hcond; exact hred_r hcond.2.2
      have h1 := hrsn_map v hv; dsimp only at h1
      rw [ite_eq_left ⟨hcond.1, hr0_lt_r, hcond.2.2⟩] at h1
      rw [ite_eq_left hcond]; exact h1
    · have hcond_old : ¬ (MoveLiveRsn arPre vals rsns first_red dst v ∧
          (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
          (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32) :=
        fun h => hcond ⟨h.1, by omega, h.2.2⟩
      have h1 := hrsn_map v hv; dsimp only at h1
      rw [ite_eq_right hcond_old] at h1; rw [ite_eq_right hcond]; exact h1
  · rcases refInChain_in_prefix_or_curr hmv_pre hclean_r (by rw [hsz_d]; exact hsz3)
        (by rw [hsz_d]; omega) hlive.2.2.1 (by rw [hsz_d]; omega) with h_in_pre | h_eq_r
    · have hr0_lt_r : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r := by
        have := (refInChain_bounds h_in_pre).2; omega
      obtain ⟨rp, hrp, hrp_fl, hrp_v, hrp_uniq⟩ := hbuf_rsns v hv hlive hr0_lt_r hr0_red
      have hrp_fit := (refInChain_of_moveRangeChain hmv_buf hrp).2.2.2
      have hrp_in : RefInChain buf' 0 blen rp :=
        refInChain_congr hrp (fun i _ hi => hbuf'_pre i hi)
      refine ⟨rp, refInChain_append_left (by omega) hrp_in,
        by rw [hbuf'_pre rp (by omega)]; exact hrp_fl,
        by rw [hbuf'_pre (rp + 1) (by omega)]; exact hrp_v, fun rp2 hrp2 hfl2 hv2 => ?_⟩
      rw [show blen + (3 + sz.toNat) = blen + 3 + sz.toNat by omega] at hrp2
      rcases refInChain_split hbuf'_pre_m hrp2 with hrp2_pre | hrp2_new
      · have hrp2_old := refInChain_congr hrp2_pre (fun i _ hi => (hbuf'_pre i hi).symm)
        have hrp2_b := refInChain_bounds hrp2_pre
        have hrp2_fit := (refInChain_of_moveRangeChain hmv_buf hrp2_old).2.2.2
        exact hrp_uniq rp2 hrp2_old (by rw [← hbuf'_pre rp2 (by omega)]; exact hfl2)
          (by rw [← hbuf'_pre (rp2 + 1) (by omega)]; exact hv2)
      · have hrp2_eq : rp2 = blen := refInChain_single (by rw [hbuf'_sz]) hrp2_new
        subst rp2; exfalso
        obtain ⟨_, hv2_lt, hv2_1, hrs_v2, _⟩ := hbuf'_live hfl2
        rw [hv2_1, Option.getD_some] at hv2
        have hv_eq := congrArg BitVec.toNat hv2
        rw [bv32_ofNat_toNat_id (by omega), bv32_ofNat_toNat_id (by omega)] at hv_eq
        subst hv_eq
        have hrs_nat := congrArg BitVec.toNat hrs_v2
        rw [bv32_ofNat_toNat_id (by omega)] at hrs_nat; omega
    · have hfl_blen : (buf'[blen]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := fun hzero =>
        hbuf'_none hzero v hv hlive h_eq_r
      obtain ⟨v1, hv1, hv1_1, hrs_v1, hml_v1⟩ := hbuf'_live hfl_blen
      have hv_eq : v1 = v := by
        rcases hml_v1.2.2.2.2 with ⟨j1, _, hlit1, hval1⟩
        rcases hlive.2.2.2.2 with ⟨j2, _, hlit2, hval2⟩
        have hrs1_n : (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r := by
          rw [hrs_v1, bv32_ofNat_toNat_id (by omega)]
        exact huniq r (by omega) (by omega) v1 v hv1 hv (val_pair_of_div2 hlit1 hval1)
          (val_pair_of_div2 hlit2 hval2) hrs1_n h_eq_r
      subst hv_eq
      refine ⟨blen, refInChain_append_right hbuf'_pre_m
          (RefInChain.head (by omega) hbuf'_hdr_clean (by rw [hbuf'_sz]; exact hsz3)
            (by rw [hbuf'_sz]; omega)),
        hfl_blen, by rw [hv1_1, Option.getD_some], fun rp2 hrp2 hfl2 hv2 => ?_⟩
      rw [show blen + (3 + sz.toNat) = blen + 3 + sz.toNat by omega] at hrp2
      rcases refInChain_split hbuf'_pre_m hrp2 with hrp2_pre | hrp2_new
      · exfalso
        have hrp2_b := refInChain_bounds hrp2_pre
        have hrp2_old := refInChain_congr hrp2_pre (fun i _ hi => (hbuf'_pre i hi).symm)
        obtain ⟨_, src2, hsrc2, _, _, _, hlive2⟩ := hbuf_blk rp2 hrp2_old
        have hsrc2_b := refInChain_bounds hsrc2
        have hrp2_fit := (refInChain_of_moveRangeChain hmv_buf hrp2_old).2.2.2
        obtain ⟨_, hrs2, _⟩ := hlive2 (by rw [← hbuf'_pre rp2 (by omega)]; exact hfl2)
        have hv2_eq : (bufCurr[rp2 + 1]?.getD 0#32).toNat = v1 := by
          rw [← hbuf'_pre (rp2 + 1) (by omega), hv2, bv32_ofNat_toNat_id (by omega)]
        rw [hv2_eq] at hrs2
        have hrs2_n := congrArg BitVec.toNat hrs2
        rw [bv32_ofNat_toNat_id (by omega)] at hrs2_n; omega
      · exact refInChain_single (by rw [hbuf'_sz]) hrp2_new

public theorem end_buf_irred_step_inv {h : FullHdr}
    {arPre arCurr ar' bufCurr rsns rsnsCurr rsns' : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r mid dst blen bufLen redWords rwRem : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length)
    (huniq : MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat first_red dst)
    (hdst_bd : dst < 2 * dimacsBound) (hmid_blen : mid + blen = r) (hfr_mid : first_red ≤ mid)
    (hblen_le : blen ≤ redWords) (har_len : arCurr.length = dst)
    (hbuf_len : bufCurr.length = bufLen) (hrsns_len : rsnsCurr.length = rsns.length)
    (hpre : ∀ i < first_red, arCurr[i]? = arPre[i]?)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hmv_irred : MoveRangeChain arCurr first_red mid 0)
    (hmv_buf : MoveRangeChain bufCurr 0 blen blen)
    (hirred_blk : ∀ ir, RefInChain arCurr first_red mid ir →
      (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain arPre first_red r src ∧
        (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
        arCurr[ir + 1]? = arPre[src + 1]? ∧
        (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?)
    (hbuf_blk : ∀ rp, RefInChain bufCurr 0 blen rp →
      (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
      ∃ src_c, RefInChain arPre first_red r src_c ∧
        (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
        (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
          bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
        ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
          rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src_c ∧
          MoveLiveRsn arPre vals rsns first_red dst
            (bufCurr[rp + 1]?.getD 0#32).toNat))
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hbuf_rsns : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      MoveLiveRsn arPre vals rsns first_red dst v → r0.toNat < r →
      (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
      ∃ rp, RefInChain bufCurr 0 blen rp ∧
        (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
        (∀ rp2, RefInChain bufCurr 0 blen rp2 →
          (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp))
    {hdr sz : BitVec 32} (hhdr : arPre[r]? = some hdr) (hsz : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hirred : (hdr &&& 0x00400000#32) = 0#32)
    (hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hmv_rem' : MoveRangeChain arPre (r + (3 + sz.toNat)) dst rwRem)
    (hrw_eq : blen + rwRem = redWords)
    (har'_len : ar'.length = dst)
    (har'_pre : ∀ i < mid, ar'[i]? = arCurr[i]?)
    (har'_suf : ∀ i, r + (3 + sz.toNat) ≤ i → i < dst → ar'[i]? = arCurr[i]?)
    (har'_0 : ar'[mid]? = some (hdr &&& ~~~0x00200000#32))
    (har'_tail : ∀ k, 1 ≤ k → k < 3 + sz.toNat → ar'[mid + k]? = arPre[r + k]?)
    (hrsns'_len : rsns'.length = rsns.length)
    (hrsns'_ok : (∃ v, v < h.cur_vars.toNat ∧
        rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
        MoveLiveRsn arPre vals rsns first_red dst v ∧
        rsns' = rsnsCurr.set v (BitVec.ofNat 32 mid)) ∨
      (rsns' = rsnsCurr ∧ ∀ v < h.cur_vars.toNat,
        MoveLiveRsn arPre vals rsns first_red dst v →
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat = r → mid = r))
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsns' ⋆ array (t := i32) bufPtr bufCurr ⋆ R) m') :
    EndBufInv h arPre vals rsns hp bufPtr first_red dst bufLen redWords R
      (r + (3 + sz.toNat), mid + (3 + sz.toNat), blen) m' := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hhdr_d : arPre[r]?.getD 0#32 = hdr := by rw [hhdr, Option.getD_some]
  have hsz_d : (arPre[r + 2]?.getD 0#32).toNat = sz.toNat := by rw [hsz, Option.getD_some]
  have hclean_r : (arPre[r]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by rw [hhdr_d]; exact hclean
  have hirred_r : (arPre[r]?.getD 0#32 &&& 0x00400000#32) = 0#32 := by rw [hhdr_d]; exact hirred
  have hmv_pre' : MoveRangeChain arPre first_red (r + 3 + sz.toNat) blen :=
    moveRangeChain_snoc_rw hmv_pre (by omega) hclean_r (by rw [hsz_d]; exact hsz3)
      (by rw [hsz_d]) (by rw [ite_eq_right (fun h => h hirred_r), Nat.add_zero])
  have hcl_mid := bv32_clear_0020_props hclean
  have har'_0_d : ar'[mid]?.getD 0#32 = hdr &&& ~~~0x00200000#32 := by
    rw [har'_0, Option.getD_some]
  have har'_2 : ar'[mid + 2]? = some sz := by rw [har'_tail 2 (by omega) (by omega), hsz]
  have har'_sz : (ar'[mid + 2]?.getD 0#32).toNat = sz.toNat := by
    rw [har'_2, Option.getD_some]
  have har'_pre_m := moveRangeChain_congr hmv_irred (fun i _ hi => har'_pre i hi)
  have hmid_clean : (ar'[mid]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
    rw [har'_0_d]; exact hcl_mid.1
  have hmid_irred : (ar'[mid]?.getD 0#32 &&& 0x00400000#32) = 0#32 := by
    rw [har'_0_d, hcl_mid.2.1]; exact hirred
  have hmv_irred' : MoveRangeChain ar' first_red (mid + 3 + sz.toNat) 0 :=
    moveRangeChain_snoc_rw har'_pre_m (by omega) hmid_clean (by rw [har'_sz]; exact hsz3)
      (by rw [har'_sz]) (by rw [ite_eq_right (fun h => h hmid_irred), Nat.add_zero])
  refine ⟨by omega, by omega, by omega, hblen_le, ar', bufCurr, rsns', har'_len, hbuf_len,
    hrsns'_len, fun i hi => by rw [har'_pre i (by omega)]; exact hpre i hi,
    fun i hi1 hi2 => by rw [har'_suf i hi1 hi2]; exact hsuf i (by omega) hi2,
    by simpa only [Nat.add_assoc] using hmv_pre',
    by rw [show redWords - blen = rwRem by omega]; exact hmv_rem',
    by simpa only [Nat.add_assoc] using hmv_irred', hmv_buf,
    fun ir hir => ?_, fun rp hrp => ?_, fun v hv => ?_, fun v hv hlive hr0_lt hr0_red => ?_, hm'⟩
  · rw [show mid + (3 + sz.toNat) = mid + 3 + sz.toNat by omega] at hir
    rcases refInChain_split har'_pre_m hir with hir_pre | hir_new
    · have hir_b := refInChain_bounds hir_pre
      have hir_old := refInChain_congr hir_pre (fun i _ hi => (har'_pre i hi).symm)
      have hir_fit := (refInChain_of_moveRangeChain hmv_irred hir_old).2.2.2
      obtain ⟨h0, src, hsrc, hni, h1, hsz_s, hcp_s⟩ := hirred_blk ir hir_old
      refine ⟨by rw [har'_pre ir (by omega)]; exact h0, src, refInChain_append_left (by omega) hsrc,
        hni, by rw [har'_pre (ir + 1) (by omega)]; exact h1, ?_, fun j hj => ?_⟩
      · rw [har'_pre (ir + 2) (by omega)]; exact hsz_s
      · rw [hsz_s] at hj; rw [har'_pre (ir + 3 + j) (by omega)]
        exact hcp_s j (by rw [hsz_s]; exact hj)
    · have hir_eq : ir = mid := refInChain_single (by rw [har'_sz]) hir_new
      subst hir_eq
      refine ⟨by rw [har'_0_d]; exact hcl_mid.2.2, r,
        refInChain_append_right hmv_pre
          (RefInChain.head (by omega) hclean_r (by rw [hsz_d]; exact hsz3) (by rw [hsz_d]; omega)),
        hirred_r, har'_tail 1 (by omega) (by omega), by rw [hsz_d, har'_sz], fun j hj => ?_⟩
      rw [hsz_d] at hj; simp only [Nat.add_assoc]; exact har'_tail (3 + j) (by omega) (by omega)
  · obtain ⟨h0, src_c, hsrc, hred_c, hsz_c, hcp_c, hlive_c⟩ := hbuf_blk rp hrp
    exact ⟨h0, src_c, refInChain_append_left (by omega) hsrc, hred_c, hsz_c, hcp_c, hlive_c⟩
  · dsimp only
    by_cases hcond : MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r + (3 + sz.toNat) ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
    · rw [ite_eq_left hcond]
      rcases refInChain_in_prefix_or_curr hmv_pre hclean_r (by rw [hsz_d]; exact hsz3)
          (by rw [hsz_d]; omega) hcond.1.2.2.1 (by rw [hsz_d]; omega) with h_in_pre | h_eq_r
      · have hr0_lt_r : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r := by
          have := (refInChain_bounds h_in_pre).2; omega
        have h1 := hrsn_map v hv; dsimp only at h1
        rw [ite_eq_left ⟨hcond.1, hr0_lt_r, hcond.2.2⟩] at h1
        have hrs_v_eq : rsns'[v]? = rsnsCurr[v]? := by
          rcases hrsns'_ok with ⟨v1, _, hrs1, _, rfl⟩ | ⟨rfl, _⟩
          · have hne : v1 ≠ v := fun hEq => by
              subst hEq; have hn := congrArg BitVec.toNat hrs1
              rw [bv32_ofNat_toNat_id (by omega)] at hn; omega
            exact List.getElem?_set_ne hne
          · rfl
        have h1' :
            (rsns'[v]?.getD 0xFFFFFFFF#32).toNat = (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat := by
          rw [hrs_v_eq]
        obtain ⟨ha, hb, hc, hd, he, hf⟩ := h1
        rw [← h1'] at ha hb hc hd he hf
        have hfit_r' := (refInChain_of_moveRangeChain hmv_irred hd).2.2.2
        have heq2 : ar'[(rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 2]? =
            arCurr[(rsns'[v]?.getD 0xFFFFFFFF#32).toNat + 2]? := har'_pre _ (by omega)
        refine ⟨ha, by omega, hc,
          refInChain_append_left (by omega) (refInChain_congr hd (fun i _ hi => har'_pre i hi)),
          by rw [heq2]; exact he, fun j hj => ?_⟩
        rw [har'_pre _ (by omega)]; exact hf j hj
      · have hrs_eq_mid : rsns'[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 mid := by
          rcases hrsns'_ok with ⟨v1, hv1, hrs1, hml1, rfl⟩ | ⟨rfl, hall⟩
          · have hv_eq : v1 = v := by
              rcases hml1.2.2.2.2 with ⟨j1, _, hlit1, hval1⟩
              rcases hcond.1.2.2.2.2 with ⟨j2, _, hlit2, hval2⟩
              have hrs1_n : (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r := by
                rw [hrs1, bv32_ofNat_toNat_id (by omega)]
              exact huniq r (by omega) (by omega) v1 v hv1 hv (val_pair_of_div2 hlit1 hval1)
                (val_pair_of_div2 hlit2 hval2) hrs1_n h_eq_r
            subst hv_eq
            rw [List.getElem?_set_self (by omega), Option.getD_some]
          · have hmr := hall v hv hcond.1 h_eq_r
            have h1 := hrsn_map v hv; dsimp only at h1
            have hne : ¬ (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r := by omega
            rw [ite_eq_right (fun h => hne h.2.1)] at h1
            rw [h1]; apply BitVec.eq_of_toNat_eq; rw [bv32_ofNat_toNat_id (by omega), h_eq_r, hmr]
        have hr'_nat : (rsns'[v]?.getD 0xFFFFFFFF#32).toNat = mid := by
          rw [hrs_eq_mid, bv32_ofNat_toNat_id (by omega)]
        rw [hr'_nat]
        refine ⟨hfr_mid, by omega, by omega,
          refInChain_append_right har'_pre_m
            (RefInChain.head (by omega) hmid_clean (by rw [har'_sz]; exact hsz3)
              (by rw [har'_sz]; omega)),
          by rw [har'_sz, h_eq_r, hsz_d], fun j hj => ?_⟩
        rw [h_eq_r, hsz_d] at hj; rw [h_eq_r]; simp only [Nat.add_assoc]
        exact har'_tail (3 + j) (by omega) (by omega)
    · rw [ite_eq_right hcond]
      have hcond_old : ¬ (MoveLiveRsn arPre vals rsns first_red dst v ∧
          (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
          (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32) :=
        fun h => hcond ⟨h.1, by omega, h.2.2⟩
      have h1 := hrsn_map v hv; dsimp only at h1; rw [ite_eq_right hcond_old] at h1
      have hrs_v_eq : rsns'[v]? = rsnsCurr[v]? := by
        rcases hrsns'_ok with ⟨v1, _, hrs1, hml1, rfl⟩ | ⟨rfl, _⟩
        · have hne : v1 ≠ v := fun hEq => by
            subst hEq
            have hn : (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r := by
              rw [hrs1, bv32_ofNat_toNat_id (by omega)]
            exact hcond ⟨hml1, by omega, by rw [hn]; exact hirred_r⟩
          exact List.getElem?_set_ne hne
        · rfl
      rw [hrs_v_eq]; exact h1
  · rcases refInChain_in_prefix_or_curr hmv_pre hclean_r (by rw [hsz_d]; exact hsz3)
        (by rw [hsz_d]; omega) hlive.2.2.1 (by rw [hsz_d]; omega) with h1 | h2
    · have hr0_lt_r := (refInChain_bounds h1).2
      exact hbuf_rsns v hv hlive (by omega) hr0_red
    · exfalso; rw [h2] at hr0_red; exact hr0_red hirred_r

public theorem end_buf_exit_to_pass2_pre {h : FullHdr}
    {arCurr bufCurr rsnsCurr : List (BitVec 32)}
    {dst mid blen : Nat}
    (hmid_blen : mid + blen = dst) (hdst_bd : dst < 2 * dimacsBound)
    (hbuf_bd : bufCurr.length < 2 * dimacsBound) (har_len : arCurr.length = dst)
    (hblen_le : blen ≤ bufCurr.length) (hcv_rsn : h.cur_vars.toNat ≤ rsnsCurr.length)
    (hrsn_bd : rsnsCurr.length < 2 * dimacsBound) (hmv_buf : MoveRangeChain bufCurr 0 blen blen) :
    MovePass2Pre h arCurr bufCurr rsnsCurr mid blen dst :=
  ⟨hmid_blen, hdst_bd, har_len, hblen_le, hbuf_bd, hcv_rsn, hrsn_bd, hmv_buf⟩

public theorem end_buf_refInChain_pass2_shift {bufCurr arOut : List (BitVec 32)}
    {mid lo hi rp rw : Nat}
    (hmv_ar : MoveRangeChain arOut (mid + lo) (mid + hi) rw)
    (hblk : ∀ r, RefInChain arOut (mid + lo) (mid + hi) r →
      ∃ rp', r = mid + rp' ∧
        (bufCurr[rp' + 2]?.getD 0#32).toNat = (arOut[r + 2]?.getD 0#32).toNat)
    (hrp : RefInChain bufCurr lo hi rp) :
    RefInChain arOut (mid + lo) (mid + hi) (mid + rp) := by
  induction hrp generalizing rw with
  | @head p hi h3 hfl hsz hfit =>
    exact moveRangeChain_head_of_lt hmv_ar (by omega)
  | @tail p hi q h3 hfl hsz hfit _ ih =>
    have hlt : mid + p < mid + hi := by omega
    obtain ⟨rw_tl, hca, hsza, hfita, _, hmv_tl⟩ := moveRangeChain_uncons hmv_ar hlt
    obtain ⟨rp', hr_eq, hsz_eq⟩ := hblk (mid + p) (RefInChain.head (by omega) hca hsza hfita)
    have hrp_eq : p = rp' := by omega
    subst rp'
    have hmv_tl' : MoveRangeChain arOut (mid + (p + 3 + (bufCurr[p + 2]?.getD 0#32).toNat))
        (mid + hi) rw_tl := by
      rw [hsz_eq, show mid + (p + 3 + (arOut[mid + p + 2]?.getD 0#32).toNat) =
        (mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat by omega]
      exact hmv_tl
    have hih := ih hmv_tl' fun r hr => by
      have hr' : RefInChain arOut ((mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat)
          (mid + hi) r := by
        rwa [hsz_eq, show mid + (p + 3 + (arOut[mid + p + 2]?.getD 0#32).toNat) =
          (mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat by omega] at hr
      exact hblk r (.tail (by omega) hca hsza hfita hr')
    refine .tail (by omega) hca hsza hfita ?_
    rwa [← hsz_eq, ← show mid + (p + 3 + (bufCurr[p + 2]?.getD 0#32).toNat) =
      (mid + p) + 3 + (bufCurr[p + 2]?.getD 0#32).toNat by omega]

public theorem end_buf_exit_to_pass2_post {h : FullHdr}
    {arPre arCurr bufCurr rsns rsnsCurr arOut rsnsOut : List (BitVec 32)} {vals : List (BitVec 8)}
    {first_red dst mid blen : Nat}
    (hcv_bd : h.cur_vars.toNat < 2 * dimacsBound)
    (hfr_mid : first_red ≤ mid) (hmid_blen : mid + blen = dst) (hdst_bd : dst < 2 * dimacsBound)
    (hrsns_len : rsnsCurr.length = rsns.length)
    (hpre_curr : ∀ i < first_red, arCurr[i]? = arPre[i]?)
    (hmv_irred : MoveRangeChain arCurr first_red mid 0)
    (hmv_buf : MoveRangeChain bufCurr 0 blen blen)
    (hirred_blk : ∀ ir, RefInChain arCurr first_red mid ir →
      (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain arPre first_red dst src ∧
        (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
        arCurr[ir + 1]? = arPre[src + 1]? ∧
        (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?)
    (hbuf_blk : ∀ rp, RefInChain bufCurr 0 blen rp →
      (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
      ∃ src_c, RefInChain arPre first_red dst src_c ∧
        (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
        (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
          bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
        ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
          rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src_c ∧
          MoveLiveRsn arPre vals rsns first_red dst
            (bufCurr[rp + 1]?.getD 0#32).toNat))
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < dst ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hbuf_rsns : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      MoveLiveRsn arPre vals rsns first_red dst v → r0.toNat < dst →
      (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
      ∃ rp, RefInChain bufCurr 0 blen rp ∧
        (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
        (∀ rp2, RefInChain bufCurr 0 blen rp2 →
          (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp))
    (hp2 : MovePass2Post h arCurr bufCurr rsnsCurr arOut rsnsOut mid blen dst) :
    MoveBufPost h arPre bufCurr rsns arOut bufCurr rsnsOut vals first_red mid dst := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  obtain ⟨harOut, hrsnsOut, hp2_pre, hp2_mv, hp2_blk, hp2_rsn⟩ := hp2
  have hmv_irred_out : MoveRangeChain arOut first_red mid 0 :=
    moveRangeChain_congr hmv_irred (fun i _ hi => hp2_pre i hi)
  have hmv_red_out : MoveRangeChain arOut mid dst (dst - mid) := by
    rwa [show blen = dst - mid by omega] at hp2_mv
  refine ⟨harOut, rfl, hrsnsOut.trans hrsns_len, hfr_mid, by omega,
    fun i hi => by rw [hp2_pre i (by omega)]; exact hpre_curr i hi,
    hmv_irred_out, hmv_red_out, fun r hr => ?_, fun v hv => ?_⟩
  · rcases hr with hr_irred | hr_red
    · have hr_b := refInChain_bounds hr_irred
      have hr_old := refInChain_congr hr_irred (fun i _ hi => (hp2_pre i hi).symm)
      have hr_fit := (refInChain_of_moveRangeChain hmv_irred hr_old).2.2.2
      obtain ⟨h0, src, hsrc, _, h1, hsz_s, hcp_s⟩ := hirred_blk r hr_old
      have heq2 : arOut[r + 2]? = arCurr[r + 2]? := hp2_pre (r + 2) (by omega)
      refine ⟨by rw [hp2_pre r (by omega)]; exact h0, src, hsrc, fun hle => by omega,
        fun _ => by rw [hp2_pre (r + 1) (by omega)]; exact h1,
        by rw [heq2, ← hsz_s], fun j hj => ?_⟩
      rw [heq2, ← hsz_s] at hj; rw [hp2_pre (r + 3 + j) (by omega)]; exact hcp_s j hj
    · obtain ⟨h0, h2, rp, hrp, rfl, _, hsz_rp, hcp_rp⟩ := hp2_blk r hr_red
      obtain ⟨_, src_c, hsrc_c, _, hsz_sc, hcp_sc, _⟩ := hbuf_blk rp hrp
      refine ⟨h0, src_c, hsrc_c, fun _ => h2, fun hlt => by have := (refInChain_bounds hr_red).1; omega,
        by rw [hsz_sc, hsz_rp], fun j hj => ?_⟩
      rw [hcp_rp j hj, hcp_sc j (by rw [hsz_rp]; exact hj)]
  · dsimp only
    by_cases hlive : MoveLiveRsn arPre vals rsns first_red dst v
    · rw [ite_eq_left hlive]
      have hr0_lt : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < dst := hlive.2.1
      by_cases hred :
          (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32
      · obtain ⟨rp, hrp, hrp_fl, hrp_v, hrp_uniq⟩ := hbuf_rsns v hv hlive hr0_lt hred
        have hr1 := (hp2_rsn v hv).2 rp hrp hrp_fl hrp_v (fun rp2 hrp2 => hrp_uniq rp2 hrp2)
        obtain ⟨_, src_c, hsrc_c, _, hsz_sc, hcp_sc, hlive_rp⟩ := hbuf_blk rp hrp
        have hrs_src : rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src_c := by
          have h1 := (hlive_rp hrp_fl).2.1
          have hv_eq : (bufCurr[rp + 1]?.getD 0#32).toNat = v := by
            rw [hrp_v, bv32_ofNat_toNat_id (by omega)]
          rwa [hv_eq] at h1
        have hsc_lt : src_c < dst := by have := (refInChain_bounds hsrc_c).2; omega
        have hr0_eq_src : (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src_c := by
          have := congrArg BitVec.toNat hrs_src
          rw [this]; exact bv32_ofNat_toNat_id (by omega)
        have hrp_b := refInChain_bounds hrp
        have hrp_fit := (refInChain_of_moveRangeChain hmv_buf hrp).2.2.2
        have hr'_nat : (rsnsOut[v]?.getD 0xFFFFFFFF#32).toNat = mid + rp := by
          rw [hr1, Option.getD_some, bv32_ofNat_toNat_id (by omega)]
        have hrc_out : RefInChain arOut mid dst (mid + rp) := by
          rw [← hmid_blen]
          refine end_buf_refInChain_pass2_shift (mid := mid) (lo := 0) (hi := blen) (rw := blen)
            ?_ ?_ hrp
          · simpa only [Nat.add_zero, hmid_blen] using hp2_mv
          · intro r hr
            obtain ⟨_, _, rp', hrp', hr_eq, _, hsz_eq, _⟩ := hp2_blk r
              (by simpa only [Nat.add_zero, hmid_blen] using hr)
            exact ⟨rp', hr_eq, hsz_eq⟩
        obtain ⟨_, _, rp', hrp', hr_eq', _, hsz_eq', hcp_eq'⟩ := hp2_blk (mid + rp) hrc_out
        have hrp_eq : rp = rp' := by omega
        subst rp'
        rw [hr'_nat]
        refine ⟨by omega, by omega, by omega, Or.inr hrc_out,
          by rw [← hsz_eq', ← hsz_sc, hr0_eq_src], fun j hj => ?_⟩
        rw [hr0_eq_src] at hj
        have hj_buf : j < (bufCurr[rp + 2]?.getD 0#32).toNat := by rw [← hsz_sc]; exact hj
        have hj_out : j < (arOut[mid + rp + 2]?.getD 0#32).toNat := by rw [← hsz_eq']; exact hj_buf
        rw [hcp_eq' j hj_out, hcp_sc j hj_buf, hr0_eq_src]
      · have hirred : (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) =
            0#32 := Classical.byContradiction fun hne => hred hne
        have hp2_no := (hp2_rsn v hv).1 fun rp hrp hfl hv_eq => by
          obtain ⟨_, src_c, hsrc_c, hsrc_red, _, _, hlive_rp⟩ := hbuf_blk rp hrp
          have h1 := (hlive_rp hfl).2.1
          have hv_b : (bufCurr[rp + 1]?.getD 0#32).toNat = v := by
            rw [hv_eq, bv32_ofNat_toNat_id (by omega)]
          rw [hv_b] at h1
          have hsrc_lt : src_c < dst := by have := (refInChain_bounds hsrc_c).2; omega
          have hrs_eq_src : (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src_c := by
            rw [h1, bv32_ofNat_toNat_id (by omega)]
          rw [hrs_eq_src] at hirred
          exact hsrc_red hirred
        have h1 := hrsn_map v hv; dsimp only at h1
        rw [ite_eq_left ⟨hlive, hr0_lt, hirred⟩] at h1
        obtain ⟨ha, hb, hc, hd, he, hf⟩ := h1
        have h1' : (rsnsOut[v]?.getD 0xFFFFFFFF#32).toNat =
            (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat := by
          rw [hp2_no]
        rw [← h1'] at ha hb hc hd he hf
        have hfit_r' := (refInChain_of_moveRangeChain hmv_irred hd).2.2.2
        refine ⟨ha, by omega, hc, Or.inl (refInChain_congr hd (fun i _ hi => hp2_pre i hi)),
          by rw [hp2_pre _ (by omega)]; exact he, fun j hj => ?_⟩
        rw [hp2_pre _ (by omega)]; exact hf j hj
    · rw [ite_eq_right hlive]
      have hp2_no := (hp2_rsn v hv).1 fun rp hrp hfl hv_eq => by
        obtain ⟨_, _, _, _, _, _, hlive_rp⟩ := hbuf_blk rp hrp
        have hml := (hlive_rp hfl).2.2
        have hv_b : (bufCurr[rp + 1]?.getD 0#32).toNat = v := by
          rw [hv_eq, bv32_ofNat_toNat_id (by omega)]
        rw [hv_b] at hml; exact hlive hml
      have h1 := hrsn_map v hv; dsimp only at h1
      rw [ite_eq_right (fun h => hlive h.1)] at h1
      rw [hp2_no, h1]

@[expose] public def RedCopyInv (h : FullHdr) (arPre arCurr bufCurr rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (r blen bufLen sz3 : Nat) (R : Mem 64 → Prop) : Nat → Mem 64 → Prop
  | j, mC => j ≤ sz3 ∧ ∃ bufC : List (BitVec 32), bufC.length = bufLen ∧
    (∀ k < blen, bufC[k]? = bufCurr[k]?) ∧
    (∀ k < j, bufC[blen + k]? = arPre[r + k]?) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufC ⋆ R) mC

@[expose] public def RedHdrPost (h : FullHdr)
    (arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r dst blen bufLen sz3 : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop := fun mNext =>
  ∃ buf' : List (BitVec 32), buf'.length = bufLen ∧
    (∀ k < blen, buf'[k]? = bufCurr[k]?) ∧
    (∀ k, 2 ≤ k → k < sz3 → buf'[blen + k]? = arPre[r + k]?) ∧
    (buf'[blen]?.getD 0#32 &&& 0x00880000#32) = 0#32 ∧
    (buf'[blen]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
    ((buf'[blen]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 → ∃ v, v < h.cur_vars.toNat ∧
      buf'[blen + 1]? = some (BitVec.ofNat 32 v) ∧
      rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
      MoveLiveRsn arPre vals rsns first_red dst v) ∧
    ((buf'[blen]?.getD 0#32 &&& 0x00200000#32) = 0#32 → ∀ v < h.cur_vars.toNat,
      MoveLiveRsn arPre vals rsns first_red dst v →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr buf' ⋆ R) mNext

@[expose] public def RedScanPost (h : FullHdr)
    (arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r dst blen bufLen sz3 : Nat) (hdr : BitVec 32) (R : Mem 64 → Prop) :
    Tup Val [i32, Ty.bool] → Mem 64 → Prop
  | (_, found, ()), mF => ∃ bufF : List (BitVec 32), bufF.length = bufLen ∧
    (∀ k < blen, bufF[k]? = bufCurr[k]?) ∧ bufF[blen]? = some hdr ∧
    (∀ k, 2 ≤ k → k < sz3 → bufF[blen + k]? = arPre[r + k]?) ∧
    (found = true → ∃ v, v < h.cur_vars.toNat ∧
      bufF[blen + 1]? = some (BitVec.ofNat 32 v) ∧
      rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
      MoveLiveRsn arPre vals rsns first_red dst v) ∧
    (found = false → (∀ k, 1 ≤ k → k < sz3 → bufF[blen + k]? = arPre[r + k]?) ∧
      ∀ v < h.cur_vars.toNat,
        MoveLiveRsn arPre vals rsns first_red dst v →
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufF ⋆ R) mF

@[expose] public def ScanLoopInv (h : FullHdr) (arPre rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (r sz : Nat) (mBase : Mem 64) : Nat → Mem 64 → Prop
  | j, mS => mS = mBase ∧ j ≤ sz ∧
    ∀ k < j, LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + k)

@[expose] public def IrredCopyInv (h : FullHdr) (arPre arCurr bufCurr rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (r mid dst sz3 : Nat) (R : Mem 64 → Prop) : Nat → Mem 64 → Prop
  | j, mC => j ≤ sz3 ∧ ∃ arC : List (BitVec 32), arC.length = dst ∧
    (∀ i < mid, arC[i]? = arCurr[i]?) ∧
    (∀ i, r + sz3 ≤ i → i < dst → arC[i]? = arCurr[i]?) ∧
    (∀ i, r + j ≤ i → i < r + sz3 → i < dst → arC[i]? = arPre[i]?) ∧
    (∀ k < j, arC[mid + k]? = arPre[r + k]?) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mC

@[expose] public def IrredRsnPost (h : FullHdr) (arPre arC bufCurr rsns rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r mid dst : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop := fun mNext =>
  ∃ rsns' : List (BitVec 32), rsns'.length = rsns.length ∧
    ((∃ v, v < h.cur_vars.toNat ∧ rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
        MoveLiveRsn arPre vals rsns first_red dst v ∧
        rsns' = rsnsCurr.set v (BitVec.ofNat 32 mid)) ∨
      (rsns' = rsnsCurr ∧ ∀ v < h.cur_vars.toNat,
        MoveLiveRsn arPre vals rsns first_red dst v →
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat = r → mid = r)) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsns' ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mNext

@[expose] public def IrredPost (h : FullHdr) (arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r mid dst sz3 : Nat) (hdr : BitVec 32) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mI => ∃ (ar' rsns' : List (BitVec 32)), ar'.length = dst ∧
    (∀ i < mid, ar'[i]? = arCurr[i]?) ∧
    (∀ i, r + sz3 ≤ i → i < dst → ar'[i]? = arCurr[i]?) ∧
    ar'[mid]? = some hdr ∧
    (∀ k, 1 ≤ k → k < sz3 → ar'[mid + k]? = arPre[r + k]?) ∧
    rsns'.length = rsns.length ∧
    ((∃ v, v < h.cur_vars.toNat ∧ rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
        MoveLiveRsn arPre vals rsns first_red dst v ∧
        rsns' = rsnsCurr.set v (BitVec.ofNat 32 mid)) ∨
      (rsns' = rsnsCurr ∧ ∀ v < h.cur_vars.toNat,
        MoveLiveRsn arPre vals rsns first_red dst v →
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat = r → mid = r)) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsns' ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mI

public theorem end_buf_red_clr_post {h : FullHdr}
    {arPre arCurr bufCurr bufIn rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r dst blen bufLen sz3 : Nat} {hdr : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbf_len : bufIn.length = bufLen) (hbf_lt : blen < bufIn.length)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hred : (hdr &&& 0x00400000#32) ≠ 0#32)
    (hbf_pre : ∀ k < blen, bufIn[k]? = bufCurr[k]?)
    (hbf_tail : ∀ k, 2 ≤ k → k < sz3 → bufIn[blen + k]? = arPre[r + k]?)
    (hnone : ∀ v < h.cur_vars.toNat, MoveLiveRsn arPre vals rsns first_red dst v →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r)
    (hmF' : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆
      array (t := i32) bufPtr (bufIn.set blen (hdr &&& ~~~0x00200000#32)) ⋆ R) m) :
    RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen sz3 R
      m := by
  have hcl := bv32_clear_0020_props hclean
  let buf' := bufIn.set blen (hdr &&& ~~~0x00200000#32)
  refine ⟨buf', by simp [buf', hbf_len],
    fun k hk => by dsimp [buf']; rw [List.getElem?_set_ne (by omega)]; exact hbf_pre k hk,
    fun k hk1 hk2 => by
      dsimp [buf']; rw [List.getElem?_set_ne (by omega)]; exact hbf_tail k hk1 hk2,
    by dsimp [buf']; rw [List.getElem?_set_self hbf_lt, Option.getD_some]; exact hcl.1,
    by dsimp [buf']; rw [List.getElem?_set_self hbf_lt, Option.getD_some]
       exact show (hdr &&& ~~~0x00200000#32 &&& 0x00400000#32) ≠ 0#32 by
         rw [hcl.2.1]; exact hred,
    fun hne => by
      dsimp [buf'] at hne; rw [List.getElem?_set_self hbf_lt, Option.getD_some] at hne
      exact absurd hcl.2.2 hne,
    fun _ => hnone, hmF'⟩

public theorem end_buf_red_hit_buf {h : FullHdr}
    {arPre arCurr bufCurr bufC rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r dst blen bufLen j : Nat} {hdr sz lit v32 r0 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hblen_le : blen + (3 + sz.toNat) ≤ bufLen) (hsz3 : 3 ≤ sz.toNat)
    (hfit : r + 3 + sz.toNat ≤ dst) (hfr_r : first_red ≤ r) (hr_lt : r < dst) (hr_32 : r < 2 ^ 32)
    (hhdr_ar : arPre[r]? = some hdr) (hsz_ar : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32)
    (hj_lt : j < sz.toNat) (hlit_ar : arPre[r + 3 + j]? = some lit)
    (hv_nat : v32.toNat = lit.toNat / 2) (hv_lt : v32.toNat < h.cur_vars.toNat)
    (hb_1 : vals[lit.toNat]? = some 1#8)
    (hr0_eq : rsns[v32.toNat]? = some r0) (hrs_r_n : r0.toNat = r)
    (hmv_pre : MoveRangeChain arPre first_red r blen) (hbufC_len : bufC.length = bufLen)
    (hbufC_pre : ∀ k < blen, bufC[k]? = bufCurr[k]?) (hbufC_hdr : bufC[blen]? = some hdr)
    (hbufC_cp : ∀ k < 3 + sz.toNat, bufC[blen + k]? = arPre[r + k]?)
    (hmF : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆
      array (t := i32) bufPtr (bufC.set (blen + 1) v32) ⋆ R) m) :
    RedScanPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen
      (3 + sz.toNat) hdr R ⟨BitVec.ofNat 32 j, true, ()⟩ m := by
  let bufF := bufC.set (blen + 1) v32
  have hml := litScan_hit_moveLiveRsn hmv_pre hhdr_ar hsz_ar hclean hfl_ne hsz3 hfit hfr_r
    hr_lt hj_lt hlit_ar hv_nat hb_1 (by rw [hr0_eq, Option.getD_some]; exact hrs_r_n)
  exact ⟨bufF, by simp [bufF, hbufC_len],
    fun k hk => by dsimp [bufF]; rw [List.getElem?_set_ne (by omega)]; exact hbufC_pre k hk,
    by dsimp [bufF]; rw [List.getElem?_set_ne (by omega)]; exact hbufC_hdr,
    fun k _ hk2 => by dsimp [bufF]; rw [List.getElem?_set_ne (by omega)]; exact hbufC_cp k hk2,
    fun _ => ⟨v32.toNat, hv_lt,
      by dsimp [bufF]; rw [List.getElem?_set_self (by rw [hbufC_len]; omega)]
         exact congrArg some (BitVec.eq_of_toNat_eq (bv32_ofNat_toNat_id v32.isLt)).symm,
      by rw [hr0_eq, Option.getD_some]; apply BitVec.eq_of_toNat_eq
         rw [hrs_r_n, bv32_ofNat_toNat_id hr_32], hml⟩,
    fun h01 => absurd h01 (by decide), hmF⟩

public theorem scanLoopInv_succ {h : FullHdr} {arPre rsns : List (BitVec 32)}
    {vals : List (BitVec 8)} {r sz j : Nat} {mJ : Mem 64}
    (hj_lt : j < sz)
    (hno_k : ∀ k < j, LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + k))
    (hmiss : LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + j)) :
    ScanLoopInv h arPre rsns vals r sz mJ (j + 1) mJ :=
  ⟨rfl, by omega, fun k hk => by
    by_cases hkj : k = j
    · subst hkj; exact hmiss
    · exact hno_k k (by omega)⟩

public theorem end_buf_irred_hit_rsn {h : FullHdr}
    {arPre arC bufCurr rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r mid dst rw j2 : Nat} {hdr sz lit v32 r0 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmv_pre : MoveRangeChain arPre first_red r rw) (hhdr_ar : arPre[r]? = some hdr)
    (hsz_ar : arPre[r + 2]? = some sz) (hclean : (hdr &&& 0x00880000#32) = 0#32)
    (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32) (hsz3 : 3 ≤ sz.toNat)
    (hfit : r + 3 + sz.toNat ≤ dst) (hfr_r : first_red ≤ r) (hr_lt : r < dst)
    (hr_32 : r < 2 ^ 32) (hj_lt2 : j2 < sz.toNat) (hlit_ar : arPre[r + 3 + j2]? = some lit)
    (hv_nat : v32.toNat = lit.toNat / 2) (hv_lt : v32.toNat < h.cur_vars.toNat)
    (hb_1 : vals[lit.toNat]? = some 1#8) (hr0_eq : rsns[v32.toNat]? = some r0)
    (hrs_r_n : r0.toNat = r) (hrsns_len : rsnsCurr.length = rsns.length)
    (hm_rsn : (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason (rsnsCurr.set v32.toNat (BitVec.ofNat 32 mid)) ⋆
      array (t := i32) bufPtr bufCurr ⋆ R) m) :
    IrredRsnPost h arPre arC bufCurr rsns rsnsCurr vals hp bufPtr first_red r mid dst R m := by
  let rsns' := rsnsCurr.set v32.toNat (BitVec.ofNat 32 mid)
  have hml := litScan_hit_moveLiveRsn hmv_pre hhdr_ar hsz_ar hclean hfl_ne hsz3 hfit hfr_r
    hr_lt hj_lt2 hlit_ar hv_nat hb_1 (by rw [hr0_eq, Option.getD_some]; exact hrs_r_n)
  exact ⟨rsns', by simp [rsns', hrsns_len], Or.inl ⟨v32.toNat, hv_lt,
    by rw [hr0_eq, Option.getD_some]; apply BitVec.eq_of_toNat_eq
       rw [hrs_r_n, bv32_ofNat_toNat_id hr_32], hml, rfl⟩, hm_rsn⟩

public theorem end_buf_rsn_hit_curr_hc {arPre arCurr rsns rsnsCurr : List (BitVec 32)}
    {vals : List (BitVec 8)} {first_red r mid dst cv : Nat} {lit : BitVec 32}
    (hv_lt : (lit >>> 1#32).toNat < cv) (hrs_len : cv ≤ rsns.length)
    (hrsns_len : rsnsCurr.length = rsns.length) (hmid_le : mid ≤ r)
    (hc : (rsnsCurr[lit.toNat / 2]'(by
      rw [hrsns_len, ← lit_ushiftRight_one lit]; omega)).setWidth 64 = BitVec.ofNat 64 r)
    (hr_bd : r < 2 ^ 64)
    (hrsn_map : ∀ v < cv,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0) :
    ∃ r0s, rsns[(lit >>> 1#32).toNat]? = some r0s ∧ r0s.toNat = r := by
  have hlt_c : lit.toNat / 2 < rsnsCurr.length := by
    rw [hrsns_len, ← lit_ushiftRight_one lit]; omega
  let r0c := rsnsCurr[lit.toNat / 2]'hlt_c
  have hr0c_eq : rsnsCurr[lit.toNat / 2]? = some r0c := List.getElem?_eq_getElem hlt_c
  have hrs_r_n : r0c.toNat = r := by
    have h1 := congrArg BitVec.toNat hc
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r0c.isLt (by decide)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_bd] at h1
    exact h1
  have hm_v := hrsn_map (lit >>> 1#32).toNat hv_lt
  rw [lit_ushiftRight_one] at hm_v; dsimp only at hm_v; split at hm_v
  · exact absurd (by rw [hr0c_eq, Option.getD_some, hrs_r_n] at hm_v; exact hm_v.2.1) (by omega)
  · have hrs_lt : lit.toNat / 2 < rsns.length := by rw [← lit_ushiftRight_one lit]; omega
    refine ⟨rsns[lit.toNat / 2]'hrs_lt, by
      rw [lit_ushiftRight_one]; exact List.getElem?_eq_getElem hrs_lt, ?_⟩
    have h1 : rsnsCurr[lit.toNat / 2]?.getD 0xFFFFFFFF#32 =
        rsns[lit.toNat / 2]?.getD 0xFFFFFFFF#32 := hm_v
    rw [hr0c_eq, List.getElem?_eq_getElem hrs_lt, Option.getD_some, Option.getD_some] at h1
    rw [← h1]; exact hrs_r_n

public theorem end_buf_rsn_miss_curr_hc {arPre arCurr rsns rsnsCurr : List (BitVec 32)}
    {vals : List (BitVec 8)} {first_red r mid dst cv j3 : Nat} {lit : BitVec 32}
    (hlit_ar : arPre[j3]? = some lit) (hv_lt : (lit >>> 1#32).toNat < cv)
    (hrs_len : cv ≤ rsns.length) (hrsns_len : rsnsCurr.length = rsns.length)
    (hc : (rsnsCurr[lit.toNat / 2]'(by
      rw [hrsns_len, ← lit_ushiftRight_one lit]; omega)).setWidth 64 ≠ BitVec.ofNat 64 r)
    (hr_bd : r < 2 ^ 64)
    (hrsn_map : ∀ v < cv,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0) :
    LitNotHitRsn arPre rsns vals cv r j3 := by
  have hlt_c : lit.toNat / 2 < rsnsCurr.length := by
    rw [hrsns_len, ← lit_ushiftRight_one lit]; omega
  let r0c := rsnsCurr[lit.toNat / 2]'hlt_c
  have hr0c_eq : rsnsCurr[lit.toNat / 2]? = some r0c := List.getElem?_eq_getElem hlt_c
  have hrs_lt : lit.toNat / 2 < rsns.length := by rw [← lit_ushiftRight_one lit]; omega
  let r0 := rsns[lit.toNat / 2]'hrs_lt
  have hr0_eq : rsns[(lit >>> 1#32).toNat]? = some r0 := by
    rw [lit_ushiftRight_one]; exact List.getElem?_eq_getElem hrs_lt
  have hr64 : r = (BitVec.ofNat 64 r).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_bd]
  rw [hr64]
  refine litNotHit_of_rsn_ne (r := BitVec.ofNat 64 r) hlit_ar (lit_ushiftRight_one lit) hr0_eq
    (fun heq => hc ?_)
  have hr0_r : r0.toNat = r := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r0.isLt (by decide)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_bd] at h1
    exact h1
  have hm_v := hrsn_map (lit >>> 1#32).toNat hv_lt
  rw [lit_ushiftRight_one] at hm_v; dsimp only at hm_v
  rw [ite_eq_right (fun h => by
    have h1 : (rsns[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat < r := h.2.1
    rw [List.getElem?_eq_getElem hrs_lt, Option.getD_some, hr0_r] at h1
    exact Nat.lt_irrefl _ h1)] at hm_v
  have hrc : r0c = r0 := by
    simpa only [hr0c_eq, List.getElem?_eq_getElem hrs_lt, Option.getD_some] using hm_v
  change r0c.setWidth 64 = BitVec.ofNat 64 r; rw [hrc]; exact heq

public theorem end_buf_val_eq_one {vals : List (BitVec 8)} {cv : Nat} {lit : BitVec 32}
    (hvals_len : 2 * cv ≤ vals.length) (hlt : lit.toNat < 2 * cv)
    (hvals_tri : ∀ i < 2 * cv, vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨
      vals[i]?.getD 0#8 = 255#8)
    (hsgt : BitVec.slt (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))
      (BitVec.signExtend 32 (vals[lit.toNat]'(by omega))) = true) :
    vals[lit.toNat]? = some 1#8 := by
  have hl : lit.toNat < vals.length := by omega
  have heq := List.getElem?_eq_getElem hl; have htri := hvals_tri lit.toNat hlt
  rw [heq, Option.getD_some] at htri; rw [heq, (bv8_sgt_zero_iff _ htri).mp hsgt]

public theorem end_buf_val_litNotHit {arPre rsns : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv r j3 : Nat} {lit : BitVec 32}
    (hlit_ar : arPre[j3]? = some lit) (hvals_len : 2 * cv ≤ vals.length) (hlt : lit.toNat < 2 * cv)
    (hvals_tri : ∀ i < 2 * cv, vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨
      vals[i]?.getD 0#8 = 255#8)
    (hsle : BitVec.slt (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))
      (BitVec.signExtend 32 (vals[lit.toNat]'(by omega))) = false) :
    LitNotHitRsn arPre rsns vals cv r j3 := by
  have hl : lit.toNat < vals.length := by omega
  have heq := List.getElem?_eq_getElem hl; have htri := hvals_tri lit.toNat hlt
  rw [heq, Option.getD_some] at htri
  exact litNotHit_of_val_ne hlit_ar heq htri (fun h1 => by
    change BitVec.slt _ _ = true at h1; rw [hsle] at h1; exact Bool.false_ne_true h1)

public theorem end_buf_red_found_true {h : FullHdr}
    {arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r dst blen bufLen sz3 : Nat} {hdr : BitVec 32}
    {R : Mem 64 → Prop} {mF : Mem 64}
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hred : (hdr &&& 0x00400000#32) ≠ 0#32)
    (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32) {bufF : List (BitVec 32)}
    (hbf_len : bufF.length = bufLen) (hbf_pre : ∀ k < blen, bufF[k]? = bufCurr[k]?)
    (hbf_hdr : bufF[blen]? = some hdr)
    (hbf_tail : ∀ k, 2 ≤ k → k < sz3 → bufF[blen + k]? = arPre[r + k]?)
    (hit : ∃ v, v < h.cur_vars.toNat ∧ bufF[blen + 1]? = some (BitVec.ofNat 32 v) ∧
      rsns[v]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 r ∧
      MoveLiveRsn arPre vals rsns first_red dst v)
    (hmF : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufF ⋆ R) mF) :
    RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen sz3 R
      mF :=
  let ⟨v, hv, hbv1, hrs_v, hml_v⟩ := hit
  ⟨bufF, hbf_len, hbf_pre, hbf_tail, by rwa [hbf_hdr, Option.getD_some],
    by rwa [hbf_hdr, Option.getD_some], fun _ => ⟨v, hv, hbv1, hrs_v, hml_v⟩,
    fun hz => absurd (by rwa [hbf_hdr, Option.getD_some] at hz) hfl_ne, hmF⟩

public theorem end_buf_red_none_scan {h : FullHdr}
    {arPre arCurr bufCurr bufC rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r dst blen bufLen j : Nat} {hdr sz : BitVec 32}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hj_eq : j = sz.toNat) (hsz_ar : arPre[r + 2]? = some sz)
    (hno_k : ∀ k < j, LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + k))
    (hbufC_len : bufC.length = bufLen) (hbufC_pre : ∀ k < blen, bufC[k]? = bufCurr[k]?)
    (hbufC_hdr : bufC[blen]? = some hdr)
    (hbufC_cp : ∀ k < 3 + sz.toNat, bufC[blen + k]? = arPre[r + k]?)
    (hmJ : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufC ⋆ R) mJ) :
    RedScanPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen
      (3 + sz.toNat) hdr R ⟨BitVec.ofNat 32 j, false, ()⟩ mJ := by
  rw [hj_eq] at hno_k
  exact ⟨bufC, hbufC_len, hbufC_pre, hbufC_hdr, fun k _ hk2 => hbufC_cp k hk2,
    fun h10 => absurd h10 (by decide), fun _ => ⟨fun k _ hk2 => hbufC_cp k hk2,
      noHitBefore_none_live (by rw [hsz_ar, Option.getD_some]) hno_k⟩, hmJ⟩

public theorem end_buf_irred_none_scan {h : FullHdr}
    {arPre arC bufCurr rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r mid dst j2 : Nat} {sz : BitVec 32}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hj_eq : j2 = sz.toNat) (hsz_ar : arPre[r + 2]? = some sz)
    (hno_k : ∀ k < j2, LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + k))
    (hrsns_len : rsnsCurr.length = rsns.length)
    (hmJ : (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mJ) :
    IrredRsnPost h arPre arC bufCurr rsns rsnsCurr vals hp bufPtr first_red r mid dst R mJ := by
  rw [hj_eq] at hno_k
  exact ⟨rsnsCurr, hrsns_len, Or.inr ⟨rfl, fun v hv hml hrs_n =>
    absurd hrs_n (noHitBefore_none_live (by rw [hsz_ar, Option.getD_some]) hno_k v hv hml)⟩, hmJ⟩

public theorem end_buf_red_clr_zero {h : FullHdr}
    {arPre arCurr bufCurr bufC rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r dst blen bufLen sz3 : Nat} {hdr : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hbufC_len : bufC.length = bufLen) (hbl_lt : blen < bufC.length)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hred : (hdr &&& 0x00400000#32) ≠ 0#32)
    (hfl_eq : (hdr &&& 0x00200000#32) = 0#32) (hhdr_ar : arPre[r]? = some hdr)
    (hbufC_hdr : bufC[blen]? = some hdr)
    (hbufC_pre : ∀ k < blen, bufC[k]? = bufCurr[k]?)
    (hbufC_tail : ∀ k, 2 ≤ k → k < sz3 → bufC[blen + k]? = arPre[r + k]?)
    (hmJ : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufC ⋆ R) m) :
    RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen sz3 R
      m := by
  have h1 : hdr = (hdr &&& 0x00200000#32) ||| (hdr &&& ~~~0x00200000#32) := by
    rw [← BitVec.and_or_distrib_left, show (0x00200000#32 ||| ~~~0x00200000#32) =
      BitVec.allOnes 32 from by decide, BitVec.and_allOnes]
  rw [hfl_eq, BitVec.zero_or] at h1
  have hset : bufC.set blen (hdr &&& ~~~0x00200000#32) = bufC := by
    apply List.ext_getElem?; intro i; by_cases hi : i = blen
    · subst hi; rw [List.getElem?_set_self hbl_lt, hbufC_hdr, ← h1]
    · rw [List.getElem?_set_ne (Ne.symm hi)]
  have hmF' : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆
      array (t := i32) bufPtr (bufC.set blen (hdr &&& ~~~0x00200000#32)) ⋆ R) m := by
    rwa [hset]
  exact end_buf_red_clr_post hbufC_len hbl_lt hclean hred hbufC_pre hbufC_tail
    (fun v _ hml hrs => by
      have h2 := hml.2.2.2.1; rw [hrs, hhdr_ar, Option.getD_some] at h2; exact h2 hfl_eq) hmF'

public theorem end_buf_irred_id_post {h : FullHdr}
    {arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32)} {vals : List (BitVec 8)}
    {hp bufPtr : BitVec 64} {first_red r mid dst : Nat} {hdr sz : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har_len : arCurr.length = dst) (hrsns_len : rsnsCurr.length = rsns.length)
    (hr_lt : r < dst) (_hfit : r + 3 + sz.toNat ≤ dst)
    (hmid_n : mid = r) (hhdr_ar : arPre[r]? = some hdr)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) m) :
    IrredPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r mid dst (3 + sz.toNat)
      hdr R m :=
  ⟨arCurr, rsnsCurr, har_len, fun _ _ => rfl, fun _ _ _ => rfl,
    by rw [hmid_n, hsuf r (Nat.le_refl _) hr_lt]; exact hhdr_ar,
    fun k _ hk2 => by rw [hmid_n]; exact hsuf (r + k) (by omega) (by omega),
    hrsns_len, Or.inr ⟨rfl, fun _ _ _ _ => hmid_n⟩, hm⟩

public theorem end_buf_irred_ar_set {arCurr arPre ar' : List (BitVec 32)}
    {mid r dst : Nat} {sz hdr : BitVec 32}
    (har'_len : ar'.length = dst) (hmid_lt : mid < ar'.length)
    (hmid_le : mid < r + (3 + sz.toNat))
    (har'_pre : ∀ i < mid, ar'[i]? = arCurr[i]?)
    (har'_suf : ∀ i, r + (3 + sz.toNat) ≤ i → i < dst → ar'[i]? = arCurr[i]?)
    (har'_tail : ∀ k, 1 ≤ k → k < 3 + sz.toNat → ar'[mid + k]? = arPre[r + k]?) :
    let ar'' := ar'.set mid (hdr &&& ~~~0x00200000#32)
    ar''.length = dst ∧ (∀ i < mid, ar''[i]? = arCurr[i]?) ∧
      (∀ i, r + (3 + sz.toNat) ≤ i → i < dst → ar''[i]? = arCurr[i]?) ∧
      ar''[mid]? = some (hdr &&& ~~~0x00200000#32) ∧
      (∀ k, 1 ≤ k → k < 3 + sz.toNat → ar''[mid + k]? = arPre[r + k]?) := by
  intro ar''
  refine ⟨by simp [ar'', har'_len],
    fun i hi => by dsimp [ar'']; rw [List.getElem?_set_ne (by omega)]; exact har'_pre i hi,
    fun i a b => by dsimp [ar'']; rw [List.getElem?_set_ne (by omega)]; exact har'_suf i a b,
    by dsimp [ar'']; rw [List.getElem?_set_self hmid_lt],
    fun k a b => by dsimp [ar'']; rw [List.getElem?_set_ne (by omega)]; exact har'_tail k a b⟩

public theorem end_buf_irred_copy_step_r {arC arCurr arPre : List (BitVec 32)}
    {mid r dst j sz3 : Nat} {val : BitVec 32}
    (harC_len : arC.length = dst) (hmj_lt : mid + j < arC.length) (hmid_lt : mid < r)
    (hj_lt : j < sz3) (harj_val : arPre[r + j]? = some val)
    (harC_pre : ∀ i < mid, arC[i]? = arCurr[i]?)
    (harC_suf : ∀ i, r + sz3 ≤ i → i < dst → arC[i]? = arCurr[i]?)
    (harC_rem : ∀ i, r + j ≤ i → i < r + sz3 → i < dst → arC[i]? = arPre[i]?)
    (harC_cp : ∀ k < j, arC[mid + k]? = arPre[r + k]?) :
    let arC' := arC.set (mid + j) val
    arC'.length = dst ∧ (∀ i < mid, arC'[i]? = arCurr[i]?) ∧
      (∀ i, r + sz3 ≤ i → i < dst → arC'[i]? = arCurr[i]?) ∧
      (∀ i, r + (j + 1) ≤ i → i < r + sz3 → i < dst → arC'[i]? = arPre[i]?) ∧
      (∀ k < j + 1, arC'[mid + k]? = arPre[r + k]?) := by
  intro arC'
  refine ⟨by simp [arC', harC_len],
    fun i hi => by dsimp [arC']; rw [List.getElem?_set_ne (by omega)]; exact harC_pre i hi,
    fun i a b => by dsimp [arC']; rw [List.getElem?_set_ne (by omega)]; exact harC_suf i a b,
    fun i a b hc => by
      dsimp [arC']; rw [List.getElem?_set_ne (by omega)]; exact harC_rem i (by omega) b hc,
    fun k hk => by
      dsimp [arC']; by_cases hkj : k = j
      · subst hkj; rw [List.getElem?_set_self hmj_lt, harj_val]
      · rw [List.getElem?_set_ne (by omega)]; exact harC_cp k (by omega)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
