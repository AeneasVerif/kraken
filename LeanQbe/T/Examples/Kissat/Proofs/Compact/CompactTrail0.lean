/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactWitness
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Post-Compaction Witness & Trail Guard Helpers for `kissat_compact`

Pure witness-preservation, arena reason-marking preservation, `PosLevelGuardOk`,
`compactTrailEnd_le_ncv`, `compactReasonPre_of_guard`, and `compactTrailWitness_of_ast0`
separated from `kissat_compact.lean` for clean file modularity.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure-Kernel `Nat`, `BitVec 32`, `CompactBijOk` & Arena Micro-Helpers -/

private theorem nat_add_succ_eq (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_assoc, Nat.add_comm b 1]

private theorem nat_lt_of_add3_le {a b : Nat} (h : a + 3 ≤ b) : a < b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h

private theorem nat_add2_lt_add3_add {r s : Nat} : r + 2 < r + 3 + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) (Nat.le_add_right _ s)

private theorem nat_lt_add3_add {r s : Nat} : r < r + 3 + s :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ s)

private theorem nat_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr (Nat.mul_comm 2 b ▸ h)

private theorem nat_two_mul_add_lt {v s n : Nat} (hv : v < n) (hs : s < 2) :
    2 * v + s < 2 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs (2 * v))
    (Nat.mul_succ 2 v ▸ Nat.mul_le_mul_left 2 hv)

private theorem nat_two_mul_lt {v n : Nat} (hv : v < n) : 2 * v < 2 * n :=
  Nat.mul_lt_mul_of_pos_left hv Nat.zero_lt_two

private theorem nat_two_mul_add_div2 {v s : Nat} (hs : s < 2) : (2 * v + s) / 2 = v := by
  rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hs, Nat.add_zero]

private theorem nat_two_mul_add_mod2 {v s : Nat} (hs : s < 2) : (2 * v + s) % 2 = s := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private theorem nat_two_mul_div2_of_mod0 {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by
  have h1 := Nat.div_add_mod n 2; rwa [h, Nat.add_zero] at h1

private theorem nat_two_mul_div2_add1_of_mod1 {n : Nat} (h : n % 2 = 1) : 2 * (n / 2) + 1 = n := by
  have h1 := Nat.div_add_mod n 2; rwa [h] at h1

private theorem two_mul_add_xor1_mod2 (a b : Nat) :
    2 * a + (b ^^^ 1) % 2 = (2 * a + b % 2) ^^^ 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with hm | hm
  · rw [hm, Nat.add_zero, Common.nat_two_mul_xor_one, ← nat_two_mul_div2_of_mod0 hm,
      Common.nat_two_mul_xor_one, nat_two_mul_add_mod2 (by decide : 1 < 2)]
  · rw [hm, Common.nat_two_mul_add_one_xor_one, ← nat_two_mul_div2_add1_of_mod1 hm,
      Common.nat_two_mul_add_one_xor_one, Nat.mul_mod_right, Nat.add_zero]

private theorem cv_lt_pow29 {cv mx : Nat} (hcv : cv ≤ mx) (hmx : mx < 2 * dimacsBound) :
    cv < 2 ^ 29 :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hcv hmx) (by decide)

private theorem lt_pow32_of_lt_hi {x : Nat} (h : x < 0x7FFFFFFF) : x < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem lit_lt_hi_of_div2 {q n : Nat} (hq : q / 2 < n) (hn : n < 2 ^ 29) :
    q < 0x7FFFFFFF := by
  have h1 : q < 2 * n := Nat.mul_comm n 2 ▸ (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mp hq
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 (Nat.le_of_lt hn))) (by decide)

private theorem two_mul_add_mod_lt_hi {m x : Nat} (hm : m < 2 ^ 29) :
    2 * m + x % 2 < 0x7FFFFFFF :=
  Nat.lt_trans (nat_two_mul_add_lt hm (Nat.mod_lt x Nat.zero_lt_two)) (by decide)

private theorem bv32_ne_zero_of_pos {x : BitVec 32} (h : 0 < x.toNat) : x ≠ 0#32 :=
  fun h0 => by rw [h0] at h; exact Nat.lt_irrefl 0 h

private theorem bv32_or_bit21_ne0 (w : BitVec 32) :
    ((w ||| 0x00200000#32) &&& 0x00200000#32) ≠ 0#32 := fun h0 => by
  have h := congrArg (·[21]) h0
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero,
    show (0x00200000#32 : BitVec 32)[21] = true from rfl, Bool.or_true, Bool.and_true] at h
  exact Bool.noConfusion h

private theorem bv32_or_msb_and_msb_ne0 (w : BitVec 32) :
    ((w ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := fun h0 => by
  have h := congrArg (·[31]) h0
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero,
    show (0x80000000#32 : BitVec 32)[31] = true from rfl, Bool.or_true, Bool.and_true] at h
  exact Bool.noConfusion h

private theorem bv32_packed_bin_props (ot : BitVec 32) {mv : Nat} (hmv : mv < 2 ^ 29) :
    let w :=
      (((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
    (w &&& 0x7FFFFFFF#32).toNat = 2 * mv + ot.toNat % 2 := by
  have hl_nat : ((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)).toNat =
      2 * mv + ot.toNat % 2 := bv32_lit_pack (Nat.lt_trans hmv (by decide)) ot
  have hl_lt : ((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)).toNat < 0x7FFFFFFF :=
    hl_nat ▸ two_mul_add_mod_lt_hi hmv
  have h1 := bv32_bin_word_props hl_lt
  exact ⟨h1.2.1, h1.1, h1.2.2.trans hl_nat⟩

private theorem bv32_promoted_bin_props {q n : Nat} (hq : q / 2 < n) (hn : n < 2 ^ 29) :
    let w := (BitVec.ofNat 32 q &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧ w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x7FFFFFFF#32).toNat = q := by
  have hlt := lit_lt_hi_of_div2 hq hn
  have h32 := lt_pow32_of_lt_hi hlt
  have hbv : (BitVec.ofNat 32 q).toNat < 0x7FFFFFFF := (bv32_ofNat_toNat h32).symm ▸ hlt
  have h1 := bv32_bin_word_props hbv
  exact ⟨h1.1, h1.2.1, h1.2.2.trans (bv32_ofNat_toNat h32)⟩

private theorem bij_ws1_ne_ff_of_lt {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    {ov : Nat} (hlt : (ws1[ov]?.getD 0xFFFFFFFF#32).toNat < ncv) :
    ws1[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun h0 =>
  Nat.not_lt.mpr (by decide : 0x7FFFFFFF ≤ (0xFFFFFFFF#32 : BitVec 32).toNat)
    (Nat.lt_trans (h0 ▸ hlt) (Nat.lt_of_le_of_lt hbij.ncv_le hbij.old_cv_lt))

private theorem bij_map_of_ne {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    {ov : Nat} (hov : ov < old_cv) (hne : ws1[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let nv := (ws1[ov]?.getD 0xFFFFFFFF#32).toNat
    nv < ncv ∧ ws1[ov]? = some (BitVec.ofNat 32 nv) ∧ ws2[nv]? = some (BitVec.ofNat 32 ov) := by
  rcases hbij.map_ok ov hov with hbad | ⟨nv, hp⟩
  · exact absurd (by rw [hbad]; rfl) hne
  · have hnv32 : nv < 2 ^ 32 := lt_pow32_of_lt_hi
      (Nat.lt_trans hp.1 (Nat.lt_of_le_of_lt hbij.ncv_le hbij.old_cv_lt))
    have heq : (ws1[ov]?.getD 0xFFFFFFFF#32).toNat = nv := by
      rw [hp.2.2.1, Option.getD_some, bv32_ofNat_toNat hnv32]
    exact ⟨heq ▸ hp.1, heq ▸ hp.2.2.1, heq ▸ hp.2.2.2⟩

private theorem bij_map_of_lt {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    {ov : Nat} (hov : ov < old_cv) (hlt : (ws1[ov]?.getD 0xFFFFFFFF#32).toNat < ncv) :
    let nv := (ws1[ov]?.getD 0xFFFFFFFF#32).toNat
    nv < ncv ∧ ws1[ov]? = some (BitVec.ofNat 32 nv) ∧ ws2[nv]? = some (BitVec.ofNat 32 ov) :=
  bij_map_of_ne hbij hov (bij_ws1_ne_ff_of_lt hbij hlt)

private theorem bij_inv_of_lt {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    {nv : Nat} (hnv : nv < ncv) :
    let ov := (ws2[nv]?.getD 0#32).toNat
    ov < old_cv ∧ ws2[nv]? = some (BitVec.ofNat 32 ov) ∧ ws1[ov]? = some (BitVec.ofNat 32 nv) := by
  rcases hbij.inv_ok nv hnv with ⟨ov, hp⟩
  have heq : (ws2[nv]?.getD 0#32).toNat = ov := by
    rw [hp.2.2.1, Option.getD_some,
      bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans hp.1 hbij.old_cv_lt))]
  exact ⟨heq ▸ hp.1, heq ▸ hp.2.2.1, heq ▸ hp.2.2.2⟩

private theorem bij_inv_inj {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    {nv ov1 ov2 : Nat} (h1 : ov1 < old_cv) (h2 : ov2 < old_cv)
    (hi1 : ws2[nv]? = some (BitVec.ofNat 32 ov1))
    (hi2 : ws2[nv]? = some (BitVec.ofNat 32 ov2)) : ov1 = ov2 := by
  have h := congrArg BitVec.toNat (Option.some.inj (hi1.symm.trans hi2))
  rwa [bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans h1 hbij.old_cv_lt)),
    bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans h2 hbij.old_cv_lt))] at h

private theorem compactUnmapLit_two_mul_add_mod {ws2 : List (BitVec 32)} {mv x : Nat}
    (hinv : ws2[mv]? = some (BitVec.ofNat 32 (x / 2))) (hx32 : x / 2 < 2 ^ 32) :
    compactUnmapLit ws2 (2 * mv + x % 2) = x := by
  unfold compactUnmapLit
  have hmod := Nat.mod_lt x Nat.zero_lt_two
  rw [nat_two_mul_add_div2 hmod, hinv, Option.getD_some, bv32_ofNat_toNat hx32,
    nat_two_mul_add_mod2 hmod, Nat.div_add_mod]

private theorem coreWitness_ar_reason_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar : List (BitVec 32)}
    (hw : CoreWitnessInv F0 F_cur h { vs with arena := ar })
    {idx : Nat} (hidx : idx < h.trail_end.toNat)
    (hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32) :
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let r := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    r.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
    arenaClauseGarb ar r.toNat = false ∧
    ∀ q ∈ arenaClauseLits ar r.toNat,
      q = p ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat := by
  have hri := hw.reason_inv idx hidx hne
  dsimp only at hri
  rwa [ite_eq_right (fun hc => hc hlg)] at hri

private theorem coreWitness_ar_reason_lit_mem {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar : List (BitVec 32)}
    (hw : CoreWitnessInv F0 F_cur h { vs with arena := ar })
    {idx : Nat} (hidx : idx < h.trail_end.toNat)
    (hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32) :
    (vs.trail[idx]?.getD 0#32).toNat ∈
      arenaClauseLits ar
        (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat :=
  hw.reason_lit_mem idx hidx hne hlg

private theorem coreWitness_arena_reason_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {idx : Nat} (hidx : idx < h.trail_end.toNat)
    (hne : vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) = 0#32) :
    let p := (vs.trail[idx]?.getD 0#32).toNat
    let r := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    r.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs.arena r.toNat = false ∧
    ∀ q ∈ arenaClauseLits vs.arena r.toNat,
      q = p ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ k < idx, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat := by
  have hri := hw.reason_inv idx hidx hne
  dsimp only at hri
  rwa [ite_eq_right (fun hc => hc hlg)] at hri

private theorem trail_pos_val_ne0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {i : Nat} (hi : i < h.trail_end.toNat) :
    vs.values[2 * ((vs.trail[i]?.getD 0#32).toNat / 2)]?.getD 0#8 ≠ 0#8 := by
  have htv := hw.trail_vals_true i hi
  have hlt := hw.trail_lits_lt i hi
  rcases Nat.mod_two_eq_zero_or_one (vs.trail[i]?.getD 0#32).toNat with hm | hm
  · rw [← nat_two_mul_div2_of_mod0 hm] at htv; rw [htv]; decide
  · have hneg := (hw.vals_neg_iff (2 * ((vs.trail[i]?.getD 0#32).toNat / 2))
        (nat_two_mul_lt (nat_div2_lt hlt))).mpr
      (by rw [Common.nat_two_mul_xor_one, nat_two_mul_div2_add1_of_mod1 hm]; exact htv)
    rw [hneg]; decide

private theorem arenaRef_inner_ne {alen cref r idx : Nat} {ar : List (BitVec 32)}
    (href : cref ∈ arenaClauseRefs ar alen) (hr : r ∈ arenaClauseRefs ar alen)
    (hlo : r < idx) (hhi : idx < arenaNextOff ar alen r) : cref ≠ idx := by
  rcases Nat.lt_trichotomy r cref with hlt | rfl | hgt
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hhi (Proofs.Dense.arenaScanRefs_disjoint hr href hlt))
  · exact Nat.ne_of_lt hlo
  · exact Nat.ne_of_lt (Nat.lt_trans hgt hlo)

/-! ## 2. Header, Witness & Binary-Watch Preservation Helpers -/

public theorem compactHdrBounds_set_oom {h : FullHdr} {oom : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_oom oom) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

public theorem compactHdrBounds_set_inconsistent {h : FullHdr} {inc : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_inconsistent inc) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

public theorem coreWitnessInv_of_work_ext {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {ws1 ws2 ext : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars := by rfl)
    (hal : h'.arena_len = h.arena_len := by rfl)
    (hwl : h'.wlen = h.wlen := by rfl)
    (hdm : h'.dense_mode = h.dense_mode := by rfl)
    (hcl : h'.cur_level = h.cur_level := by rfl)
    (hte : h'.trail_end = h.trail_end := by rfl)
    (hinc : h'.inconsistent = h.inconsistent := by rfl) :
    CoreWitnessInv F0 F_cur h' { vs with work_stk1 := ws1, work_stk2 := ws2, extend_stk := ext } :=
  ⟨hcv ▸ hw.ext_sound, fun hi => hw.inconsistent_sound (hinc ▸ hi),
   hcv ▸ hal ▸ hw.arena, hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches,
   hcl ▸ hte ▸ hw.cur_level_le, hte ▸ hcv ▸ hw.trail_lits_lt,
   hte ▸ hw.trail_vars_nodup, hcv ▸ hw.vals_domain,
   hcv ▸ hw.vals_neg_iff, hte ▸ hw.trail_vals_true,
   hcv ▸ hte ▸ hw.vals_pos_on_trail, hcv ▸ hcl ▸ hw.vals_lvl_le,
   hte ▸ hw.dec_earliest, hcl ▸ hte ▸ hw.levels_inhabited,
   hcv ▸ hw.vals_level0_sound, hte ▸ hw.trail_pos_inv,
   hcv ▸ hw.vals_level0_rsn_none,
   hcl ▸ hte ▸ hw.frame_trail_lt, hcl ▸ hw.frame_trail_mono,
   hcl ▸ hw.frame_trail_before_lt, hte ▸ hcv ▸ hal ▸ hw.reason_inv,
   hte ▸ hw.reason_lit_mem, hal ▸ hw.srch_ok⟩

public theorem compactUnmapBinSliceOk_no_large {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {nlit : Nat} :
    ∀ {p rem : Nat}, CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem →
      ∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
  intro p rem h
  induction h with
  | empty => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
  | @bin p rem w0 hp hmsb _ _ _ _ ih =>
    intro j hj
    cases j with
    | zero => rw [Nat.add_zero, hp, Option.getD_some]; exact hmsb
    | succ j => rw [nat_add_succ_eq]; exact ih j (Nat.lt_of_succ_lt_succ hj)

public theorem denseWatchLargeOk_of_unmapBins {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {old_cv : Nat} {h : FullHdr} {vs : ArrVals}
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcv : h.cur_vars.toNat = ncv) : DenseWatchLargeOk h vs :=
  Proofs.Dense.denseWatchLargeOk_of_no_large fun _ l hl =>
    Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
      (compactUnmapBinSliceOk_no_large (hbin.slices l (hcv ▸ hl)))

/-! ## 3. Arena Reason-Marking Preservation -/

private theorem arenaSetHdrBit21_preserves {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length) (ha : ArenaClausesInv F_cur cv alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00200000#32)
    ar'.length = ar.length ∧
    ArenaPermEq alen ar ar' ∧
    ArenaClausesInv F_cur cv alen ar' ∧
    (ArenaVarsNodup alen ar → ArenaVarsNodup alen ar') ∧
    (∀ ll, LastLearnedWf alen ar ll → LastLearnedWf alen ar' ll) ∧
    (Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar') ∧
    (arenaHdr ar' cref &&& 0x00200000#32) ≠ 0#32 ∧
    (∀ r ∈ arenaClauseRefs ar alen, r ≠ cref → arenaHdr ar' r = arenaHdr ar r) := by
  intro ar'
  have hcref_wf := ha.refs_wf cref href
  have har_len : cref < ar.length := Nat.lt_of_lt_of_le (nat_lt_of_add3_le hcref_wf.1) halen
  have ha_cref : ar'[cref]? = some (arenaHdr ar cref ||| 0x00200000#32) :=
    List.getElem?_set_self har_len
  have hbits := bv32_bit21_or_pres3 (arenaHdr ar cref)
  have h2eq_r : ∀ r ∈ arenaClauseRefs ar alen, ar'[r + 2]? = ar[r + 2]? := fun r hr =>
    List.getElem?_set_ne (arenaRef_inner_ne href hr
      (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      (Nat.lt_of_lt_of_le nat_add2_lt_add3_add (ha.refs_wf r hr).2.2.1))
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      have h1 : ¬ (cref + 3 > alen) := Nat.not_lt.mpr hcref_wf.1
      have h2 : ¬ (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen) :=
        Nat.not_lt.mpr (Nat.le_trans hcref_wf.2.2.1 hcref_wf.2.2.2.1)
      unfold arenaNextOff
      rw [ite_eq_right h1, ite_eq_right h1, h2eq_r cref hr, ite_eq_right h2, ite_eq_right h2,
        ha_cref, Option.getD_some, hbits.2.1]
      change (if (arenaHdr ar cref &&& 0x00800000#32) ≠ 0#32 then _ else _) =
        (if (arenaHdr ar cref &&& 0x00800000#32) ≠ 0#32 then _ else _)
      by_cases hsh : (arenaHdr ar cref &&& 0x00800000#32) ≠ 0#32
      · rw [ite_eq_left hsh, ite_eq_left hsh]
        exact Proofs.Dense.arenaSkipShrk_congr fun i hi _ =>
          List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le nat_lt_add3_add hi))
      · rw [ite_eq_right hsh, ite_eq_right hsh]
    · exact Proofs.Dense.arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc))
        (h2eq_r r hr) fun i hi1 hi2 =>
          List.getElem?_set_ne
            (arenaRef_inner_ne href hr (Nat.lt_of_lt_of_le nat_lt_add3_add hi1) hi2)
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
    Proofs.Dense.arenaClauseRefs_congr hnxt
  have hmeta : ∀ r ∈ arenaClauseRefs ar alen,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := ha.refs_wf r hr
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [h2eq_r r hr]
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length :=
      Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 halen)
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz, List.length_set]; exact hbd1
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      Proofs.Dense.arenaClauseLits_eq_of_hold hbd1 hbd2 hsz fun j hj =>
        List.getElem?_set_ne (arenaRef_inner_ne href hr nat_lt_add3_add
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r + 3)) hwf.2.2.1))
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr
      by_cases hrc : r = cref
      · subst r; rw [ha_cref, Option.getD_some, hbits.1]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hrc)]
    exact ⟨hsz, hgb, hlits⟩
  have hperm : ArenaPermEq alen ar ar' :=
    ⟨hrefs, fun r hr => ⟨(hmeta r hr).1, (hmeta r hr).2.1, (hmeta r hr).2.2 ▸ .refl _⟩⟩
  have ha' : ArenaClausesInv F_cur cv alen ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, (hmeta r hr).1]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh; rwa [ha_cref, Option.getD_some, hbits.2.1] at hsh
        · unfold arenaHdr at hsh ⊢; rwa [List.getElem?_set_ne (Ne.symm hrc)] at hsh
      have hwf := ha.refs_wf r hr
      rcases ha.shrk_term r hr hsh0 with ⟨t, ht⟩
      rcases Proofs.Dense.arenaNextOff_hits_sentinel hwf.1 hsh0 ht.1 ht.2.1 ht.2.2 with ⟨t0, ht0⟩
      have ht0_ne : cref ≠ t0 := arenaRef_inner_ne href hr
        (Nat.lt_of_lt_of_le nat_lt_add3_add ht0.1) (ht0.2.2.1.symm ▸ Nat.lt_succ_self t0)
      refine ⟨t0, (hmeta r hr).1.symm ▸ ht0.1,
        Nat.lt_of_lt_of_le (ht0.2.2.1.symm ▸ Nat.lt_succ_self t0) hwf.2.2.2.1, ?_⟩
      rw [List.getElem?_set_ne ht0_ne]; exact ht0.2.2.2
    · intro r hr hng l hl; rw [hrefs] at hr
      rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2]
      exact ha.entails r hr hng
  refine ⟨List.length_set .., hperm, ha', fun hnd r hr hng => ?_, fun ll hll i hi => ?_,
    fun hsrch => ?_, ?_, fun r _ hne => ?_⟩
  · rw [hrefs] at hr; rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2]
    exact hnd r hr hng
  · rw [hrefs]; exact hll i hi
  · exact Proofs.Dense.arenaLargeSrchOk_set_hdr_pres ha href hsrch hrefs
      (fun _ hne => List.getElem?_set_ne (Ne.symm hne))
      (by rw [ha_cref, Option.getD_some, hbits.1]; rfl)
  · unfold arenaHdr; rw [ha_cref, Option.getD_some]; exact bv32_or_bit21_ne0 _
  · unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hne)]

private def MarkReasonsInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (i0 hi : Nat) (arL : List (BitVec 32)) : Prop :=
  arL.length = vs.arena.length ∧
  ArenaPermEq h.arena_len.toNat vs.arena arL ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arL ∧
  ArenaVarsNodup h.arena_len.toNat arL ∧
  LastLearnedWf h.arena_len.toNat arL vs.last_learned ∧
  Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arL h.arena_len.toNat) arL ∧
  (∀ idx, i0 ≤ idx → idx < hi →
    let v := (vs.trail[idx]?.getD 0#32).toNat / 2
    0 < (vs.level[v]?.getD 0#32).toNat →
    let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
    r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
    (arenaHdr arL r0.toNat &&& 0x00200000#32) ≠ 0#32)

private theorem markReasonsLoop_preserves_compact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (halen : h.arena_len.toNat ≤ vs.arena.length) (i0 : Nat) :
    ∀ (n i : Nat) (arL : List (BitVec 32)),
      i + n ≤ h.trail_end.toNat →
      MarkReasonsInv F_cur h vs i0 i arL →
      MarkReasonsInv F_cur h vs i0 (i + n)
        (Spec.Collect.markReasonsLoop true h.cur_vars.toNat h.arena_len.toNat
          vs.trail vs.level vs.reason n i arL) := by
  intro n
  induction n with
  | zero => intro _ _ _ hinv; exact hinv
  | succ n ih =>
    intro i arL hle hinv
    dsimp only [Spec.Collect.markReasonsLoop, Spec.Collect.markReasonOne]
    have hi_lt : i < h.trail_end.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) hle
    have hle' : i + 1 + n ≤ h.trail_end.toNat := nat_add_succ_eq i n ▸ hle
    have hv_lt : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat :=
      nat_div2_lt (hw.trail_lits_lt i hi_lt)
    rw [Common.bv32_lshr1_toNat, decide_eq_true hv_lt, Bool.true_and]
    by_cases hlvl : 0 < (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    · rw [decide_eq_true hlvl, ite_eq_left rfl]
      let r32 := vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      by_cases hr_lt : r32.toNat < 0x80000000
      · have hr_ne : r32 ≠ 0xFFFFFFFF#32 := fun h0 =>
          Nat.not_lt.mpr (by decide : 0x80000000 ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) (h0 ▸ hr_lt)
        have hr_lg : (r32 &&& 0x80000000#32) = 0#32 := (Common.bv32_lt_highbit_iff r32).mp hr_lt
        have hr_in : r32.toNat ∈ arenaClauseRefs arL h.arena_len.toNat :=
          hinv.2.1.1 ▸ (coreWitness_arena_reason_inv hw hi_lt hr_ne hr_lg).1
        have hr_3 : r32.toNat + 3 ≤ h.arena_len.toNat := (hinv.2.2.1.refs_wf r32.toNat hr_in).1
        rw [decide_eq_true hr_lt, decide_eq_true hr_3, Bool.true_and, ite_eq_left rfl,
          ite_eq_left rfl]
        have hs := arenaSetHdrBit21_preserves (hinv.1 ▸ halen) hinv.2.2.1 hr_in
        have hstep : MarkReasonsInv F_cur h vs i0 (i + 1)
            (arL.set r32.toNat (arenaHdr arL r32.toNat ||| 0x00200000#32)) :=
          ⟨hs.1.trans hinv.1, Proofs.Dense.arenaPermEq_trans hinv.2.1 hs.2.1, hs.2.2.1,
           hs.2.2.2.1 hinv.2.2.2.1, hs.2.2.2.2.1 vs.last_learned hinv.2.2.2.2.1,
           hs.2.2.2.2.2.1 hinv.2.2.2.2.2.1, fun idx hi0 hidx hp hn hl => by
             by_cases hsame : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                 0xFFFFFFFF#32).toNat = r32.toNat
             · rw [hsame]; exact hs.2.2.2.2.2.2.1
             · have hidx_i : idx < i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx)
                 (fun h0 => hsame (h0 ▸ rfl))
               have hr_idx_in := hinv.2.1.1 ▸
                 (coreWitness_arena_reason_inv hw (Nat.lt_trans hidx_i hi_lt) hn hl).1
               rw [hs.2.2.2.2.2.2.2 _ hr_idx_in hsame]
               exact hinv.2.2.2.2.2.2 idx hi0 hidx_i hp hn hl⟩
        exact nat_add_succ_eq i n ▸ ih (i + 1) _ hle' hstep
      · rw [decide_eq_false hr_lt, Bool.false_and, ite_eq_right Bool.false_ne_true]
        have hstep : MarkReasonsInv F_cur h vs i0 (i + 1) arL :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
           fun idx hi0 hidx hp hn hl => hinv.2.2.2.2.2.2 idx hi0
             (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) fun h0 => by
               subst h0; exact hr_lt ((Common.bv32_lt_highbit_iff r32).mpr hl)) hp hn hl⟩
        exact nat_add_succ_eq i n ▸ ih (i + 1) arL hle' hstep
    · rw [decide_eq_false hlvl, ite_eq_right Bool.false_ne_true]
      have hstep : MarkReasonsInv F_cur h vs i0 (i + 1) arL :=
        ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
         fun idx hi0 hidx hp hn hl => hinv.2.2.2.2.2.2 idx hi0
           (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) fun h0 => by
             subst h0; exact hlvl hp) hp hn hl⟩
      exact nat_add_succ_eq i n ▸ ih (i + 1) arL hle' hstep

public theorem markReasonsEff_preserves_compact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (hdm : h.dense_mode = 0#64)
    (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) :
    let ar' := Spec.Collect.markReasonsEff true h vs.trail vs.level vs.reason vs.frame_trail
      vs.arena
    let vs' := { vs with arena := ar' }
    ar'.length = vs.arena.length ∧
    ArenaPermEq h.arena_len.toNat vs.arena ar' ∧
    CoreWitnessInv F0 F_cur h vs' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    LastLearnedWf h.arena_len.toNat ar' vs.last_learned ∧
    (∀ idx < h.trail_end.toNat,
      let v := (vs.trail[idx]?.getD 0#32).toNat / 2
      0 < (vs.level[v]?.getD 0#32).toNat →
      let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
      r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
      (arenaHdr ar' r0.toNat &&& 0x00200000#32) ≠ 0#32) := by
  have _ := hdm
  intro ar' vs'
  by_cases hcl0 : h.cur_level = 0#64
  · have har_eq : ar' = vs.arena := by
      dsimp only [ar']; unfold Spec.Collect.markReasonsEff; rw [beq_iff_eq.mpr hcl0]; rfl
    have hvs_eq : vs' = vs := by dsimp only [vs']; rw [har_eq]
    refine ⟨har_eq ▸ rfl, har_eq ▸ Proofs.Dense.arenaPermEq_refl _ _,
      hvs_eq ▸ hw, har_eq ▸ hnd, har_eq ▸ hll, fun idx hidx hp => ?_⟩
    have hle := hw.lvl_le idx hidx
    rw [hcl0] at hle
    exact absurd (Nat.lt_of_lt_of_le hp hle) (Nat.lt_irrefl 0)
  · have hcl_pos : 0 < h.cur_level.toNat :=
      Nat.zero_lt_of_ne_zero fun h0 => hcl0 (BitVec.eq_of_toNat_eq h0)
    have har_eq : ar' = Spec.Collect.markReasonsLoop true h.cur_vars.toNat h.arena_len.toNat
        vs.trail vs.level vs.reason (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
        (vs.frame_trail[1]?.getD 0#32).toNat vs.arena := by
      dsimp only [ar']; unfold Spec.Collect.markReasonsEff; rw [beq_false_of_ne hcl0]; rfl
    have hi0_le : (vs.frame_trail[1]?.getD 0#32).toNat ≤ h.trail_end.toNat :=
      hw.frame_trail_lt 1 hcl_pos
    have hinv' := markReasonsLoop_preserves_compact hw halen (vs.frame_trail[1]?.getD 0#32).toNat
      (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
      (vs.frame_trail[1]?.getD 0#32).toNat vs.arena
      (Nat.le_of_eq (Nat.add_sub_cancel' hi0_le))
      ⟨rfl, Proofs.Dense.arenaPermEq_refl _ _, hw.arena, hnd, hll, hw.srch_ok,
       fun _ hi0 hidx => absurd (Nat.lt_of_le_of_lt hi0 hidx) (Nat.lt_irrefl _)⟩
    rw [← har_eq, Nat.add_sub_cancel' hi0_le] at hinv'
    have hwat' := Proofs.Dense.modeWatchesInv_with_refs hw.watches (fun _ hr => hinv'.2.1.1 ▸ hr)
    have hw' : CoreWitnessInv F0 F_cur h vs' :=
      coreWitnessInv_rewatch_arena hw hinv'.2.2.1 hwat' hinv'.2.2.2.2.2.1 hinv'.2.1 rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨hinv'.1, hinv'.2.1, hw', hinv'.2.2.2.1, hinv'.2.2.2.2.1, fun idx hidx hp hn hl => ?_⟩
    by_cases hi0 : (vs.frame_trail[1]?.getD 0#32).toNat ≤ idx
    · exact hinv'.2.2.2.2.2.2 idx hi0 hidx hp hn hl
    · exact absurd
        (hw.frame_trail_before_lt 1 (Nat.le_refl 1) hcl_pos idx (Nat.lt_of_not_ge hi0))
        (Nat.not_lt.mpr hp)

/-! ## 4. Positive-Level Guard, Trail Bound & Reason Precondition -/

public structure PosLevelGuardOk (h : FullHdr) (ncv : BitVec 64) (vs : ArrVals) :
    Prop where
  fdec_ok : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
    dv < h.cur_vars.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat
  trail_ok : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    v < h.cur_vars.toNat ∧ 0 < (vs.level[v]?.getD 0#32).toNat ∧
    (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat ∧
    let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
    r0 = 0xFFFFFFFF#32 ∨
    ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
      let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
      ov2 < h.cur_vars.toNat ∧ 0 < (vs.level[ov2]?.getD 0#32).toNat ∧
      (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
    ((r0 &&& 0x80000000#32) = 0#32 ∧
      r0.toNat + 3 ≤ h.arena_len.toNat ∧
      let sz := (vs.arena[r0.toNat + 2]?.getD 0#32).toNat
      r0.toNat + 3 + sz ≤ h.arena_len.toNat ∧
      (∀ j < sz,
        let qv := (vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < h.cur_vars.toNat ∧
        (0 < (vs.level[qv]?.getD 0#32).toNat →
          (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      2 ≤ ((List.range sz).filter fun j =>
        0 < (vs.level[(vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length)

private theorem arenaClauseLits_eq_map_range {ar : List (BitVec 32)} {cref : Nat}
    (hle : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    arenaClauseLits ar cref =
      (List.range (arenaClauseSize ar cref)).map fun j => (ar[cref + 3 + j]?.getD 0#32).toNat := by
  unfold arenaClauseLits
  apply List.ext_getElem
  · rw [List.length_map, List.length_take, List.length_drop, List.length_map, List.length_range,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hle)]
  · intro i hi1 hi2
    have hi : i < arenaClauseSize ar cref := by
      rwa [List.length_map, List.length_range] at hi2
    have hlt : cref + 3 + i < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (cref + 3)) hle
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem nodup_subset_length_le :
    ∀ (L M : List Nat), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
  intro L
  induction L with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro M hnd hsub
    have ha_M : a ∈ M := hsub a List.mem_cons_self
    have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
    have h1 := ih (M.erase a) (List.nodup_cons.mp hnd).2 fun x hx =>
      (List.mem_erase_of_ne (fun h0 => by subst h0; exact hnot hx)).mpr (hsub x (.tail _ hx))
    exact Nat.le_trans (Nat.succ_le_succ (List.length_erase_of_mem ha_M ▸ h1))
      (Nat.le_of_eq (Nat.sub_add_cancel (List.length_pos_of_mem ha_M)))

private theorem nat_list_map_nodup {f : Nat → Nat} :
    ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, ∀ j ∈ L, f i = f j → i = j) → (L.map f).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; exact List.nodup_nil
  | cons a as ih =>
    intro hnd hinj
    have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih (List.nodup_cons.mp hnd).2 fun i hi j hj =>
      hinj i (.tail _ hi) j (.tail _ hj)⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact hnot (hinj x (.tail _ hx) a List.mem_cons_self hfx ▸ hx)

public theorem compactTrailEnd_le_ncv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {ncv : BitVec 64} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hbij : CompactBijOk h.cur_vars.toNat ncv.toNat vs.values vs.work_stk1 vs.work_stk2)
    (hg : PosLevelGuardOk h ncv vs) :
    h.trail_end.toNat ≤ ncv.toNat := by
  let f : Nat → Nat := fun i =>
    (vs.work_stk1[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  let L := (List.range h.trail_end.toNat).map f
  have hnd_L : L.Nodup := by
    refine nat_list_map_nodup (List.range h.trail_end.toNat) List.nodup_range
      fun i hi j hj heq => ?_
    have hi' : i < h.trail_end.toNat := List.mem_range.mp hi
    have hj' : j < h.trail_end.toNat := List.mem_range.mp hj
    have hti := hg.trail_ok i hi'
    have htj := hg.trail_ok j hj'
    have hivi := (bij_map_of_lt hbij hti.1 hti.2.2.1).2.2
    have hivj := (bij_map_of_lt hbij htj.1 htj.2.2.1).2.2
    dsimp only [f] at heq; rw [heq] at hivi
    exact hw.trail_vars_nodup i j hi' hj' (bij_inv_inj hbij hti.1 htj.1 hivi hivj)
  have hlen := nodup_subset_length_le L (List.range ncv.toNat) hnd_L fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact List.mem_range.mpr (hg.trail_ok i (List.mem_range.mp hi)).2.2.1
  rwa [List.length_map, List.length_range, List.length_range] at hlen

public theorem compactReasonPre_of_guard {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h3 : FullHdr} {ncv : BitVec 64} {vs3 : ArrVals} {ar3m : List (BitVec 32)}
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h3.cur_vars.toNat ncv.toNat vs3.values vs3.work_stk1 vs3.work_stk2)
    (hmx_lt : h3.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h3.cur_vars.toNat ≤ h3.max_vars.toNat)
    (halen : h3.arena_len.toNat ≤ vs3.arena.length)
    (hperm : ArenaPermEq h3.arena_len.toNat vs3.arena ar3m)
    (hmk : ∀ idx < h3.trail_end.toNat,
      let v := (vs3.trail[idx]?.getD 0#32).toNat / 2
      0 < (vs3.level[v]?.getD 0#32).toNat →
      let r0 := vs3.reason[v]?.getD 0xFFFFFFFF#32
      r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
      (arenaHdr ar3m r0.toNat &&& 0x00200000#32) ≠ 0#32)
    (hguard : 0 < h3.cur_level.toNat → PosLevelGuardOk h3 ncv vs3) :
    CompactReasonPre h3.cur_vars.toNat h3.arena_len.toNat ar3m
      vs3.values vs3.level vs3.reason vs3.work_stk1 := by
  have _ := hmx_lt; have _ := hcv_le
  intro v hv s hs p r0 hv1 hlvl hr0_ne hr0_lg
  have hp_lt : p < 2 * h3.cur_vars.toNat := nat_two_mul_add_lt hv hs
  have hp_div : p / 2 = v := nat_two_mul_add_div2 hs
  obtain ⟨idx, hidx, htrl⟩ := hw3.vals_pos_on_trail p hp_lt hv1 (hp_div.symm ▸ hlvl)
  have hcl_pos : 0 < h3.cur_level.toNat :=
    Nat.lt_of_lt_of_le (hp_div.symm ▸ hlvl) (hw3.vals_lvl_le p hp_lt hv1)
  have htok := (hguard hcl_pos).trail_ok idx hidx
  have hv_eq : (vs3.trail[idx]?.getD 0#32).toNat / 2 = v := htrl.symm ▸ hp_div
  have hneg1 : vs3.values[p ^^^ 1]?.getD 0#8 = 0xFF#8 :=
    (hw3.vals_neg_iff (p ^^^ 1) (Common.nat_xor1_lt hp_lt)).mpr
      (by rw [Common.nat_xor1_xor1]; exact hv1)
  have hws1_ne : vs3.work_stk1[v]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
    bij_ws1_ne_ff_of_lt hbij (hv_eq ▸ htok.2.2.1)
  have hri := coreWitness_ar_reason_inv hw3m hidx (hv_eq.symm ▸ hr0_ne) (hv_eq.symm ▸ hr0_lg)
  have hr0_in : r0.toNat ∈ arenaClauseRefs ar3m h3.arena_len.toNat := by
    have h1 := hri.1; rwa [hv_eq] at h1
  have hr0_ng : arenaClauseGarb ar3m r0.toNat = false := by
    have h1 := hri.2.1; rwa [hv_eq] at h1
  have hp_in : p ∈ arenaClauseLits ar3m r0.toNat := by
    have hmem := coreWitness_ar_reason_lit_mem hw3m hidx (hv_eq.symm ▸ hr0_ne) (hv_eq.symm ▸ hr0_lg)
    rwa [hv_eq, htrl] at hmem
  have hmk1 : (arenaHdr ar3m r0.toNat &&& 0x00200000#32) ≠ 0#32 := by
    have h0 := hmk idx hidx; dsimp only at h0; rw [hv_eq] at h0
    exact h0 hlvl hr0_ne hr0_lg
  rcases htok.2.2.2 with h0 | hbin | har_g
  · rw [hv_eq] at h0; exact absurd h0 hr0_ne
  · have hb := hbin.1; rw [hv_eq] at hb; exact absurd hr0_lg hb
  have hr0_end := har_g.2.2.1; have hj_ok := har_g.2.2.2.1; have hcnt := har_g.2.2.2.2
  rw [hv_eq] at hr0_end hj_ok hcnt
  have hr0_in3 : r0.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat := hperm.1 ▸ hr0_in
  have hperm_lits := (hperm.2 r0.toNat hr0_in3).2.2
  have hlits3 := arenaClauseLits_eq_map_range (Nat.le_trans hr0_end halen)
  have hq_inv : ∀ q ∈ arenaClauseLits ar3m r0.toNat, q ≠ p →
      vs3.values[q]?.getD 0#8 = 0xFF#8 ∧
      ((vs3.level[q / 2]?.getD 0#32).toNat = 0 ∨
        vs3.work_stk1[q / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ q / 2 < h3.cur_vars.toNat) := by
    intro q hq_mem hq_ne
    have hq_mem3 : q ∈ arenaClauseLits vs3.arena r0.toNat :=
      (List.Perm.mem_iff hperm_lits).mp hq_mem
    rw [hlits3] at hq_mem3
    rcases List.mem_map.mp hq_mem3 with ⟨j, hj, rfl⟩
    have hj_b := hj_ok j (List.mem_range.mp hj)
    have hq_neg :
        vs3.values[(vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
      have hmem' : (vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits ar3m
          (vs3.reason[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat := by
        rwa [hv_eq]
      rcases hri.2.2 _ hmem' with hqp | hlv0 | ⟨k, hk⟩
      · exact absurd (htrl ▸ hqp) hq_ne
      · exact hlv0.2
      · have htk1 := hw3.trail_vals_true k (Nat.lt_trans hk.1 hidx)
        rw [hk.2.1] at htk1
        have hq_lt2 : (vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat :=
          Nat.mul_comm _ 2 ▸ (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mp hj_b.1
        exact (hw3.vals_neg_iff _ hq_lt2).mpr htk1
    refine ⟨hq_neg, ?_⟩
    by_cases hql :
        (vs3.level[(vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
    · exact Or.inl hql
    · exact Or.inr ⟨bij_ws1_ne_ff_of_lt hbij (hj_b.2 (Nat.zero_lt_of_ne_zero hql)), hj_b.1⟩
  have hcnt' : 2 ≤ (arenaClauseLits ar3m r0.toNat).countP
      (fun q => decide (0 < (vs3.level[q / 2]?.getD 0#32).toNat)) := by
    have hcp := List.Perm.countP_eq
      (fun q => decide (0 < (vs3.level[q / 2]?.getD 0#32).toNat)) hperm_lits
    rw [hcp, hlits3, List.countP_map, List.countP_eq_length_filter]
    exact hcnt
  exact ⟨hneg1, hws1_ne, hr0_in, hr0_ng, hmk1, hp_in, hq_inv, hcnt'⟩

public theorem two_mul_xor1_c (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 :=
  Common.nat_two_mul_xor_one k

public theorem two_mul_add1_xor1_c (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k :=
  Common.nat_two_mul_add_one_xor_one k

/-! ## 5. Remapped Reason Word & Post-Compaction Trail Witness -/

private def remapRsnWord (old_cv : Nat) (ws1 : List (BitVec 32))
    (vp : BitVec 8) (lv rv : BitVec 32) : BitVec 32 :=
  if vp = 0#8 ∨ lv = 0#32 then 0xFFFFFFFF#32
  else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
    let ot := rv &&& 0x7FFFFFFF#32
    let ov2 := ot.toNat / 2
    if ov2 < old_cv ∧ (ws1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
      (((ws1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
        0x80000000#32
    else 0xFFFFFFFF#32
  else rv

private theorem remapRsnWord_active {old_cv : Nat} {ws1 : List (BitVec 32)}
    {vp : BitVec 8} {lv rv : BitVec 32} (hvp : vp ≠ 0#8) (hlv : 0 < lv.toNat) :
    remapRsnWord old_cv ws1 vp lv rv =
      if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
        let ot := rv &&& 0x7FFFFFFF#32
        let ov2 := ot.toNat / 2
        if ov2 < old_cv ∧ (ws1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
          (((ws1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
            0x80000000#32
        else 0xFFFFFFFF#32
      else rv := by
  unfold remapRsnWord
  exact ite_eq_right (fun h => h.elim hvp (bv32_ne_zero_of_pos hlv))

private theorem remapRsnWord_bin_ne_ff {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} {vp : BitVec 8} {lv rv : BitVec 32}
    (hbij : CompactBijOk old_cv ncv vals ws1 ws2) (hcv : old_cv < 2 ^ 29)
    (hvp : vp ≠ 0#8) (hlv : 0 < lv.toNat)
    (hr_ne : rv ≠ 0xFFFFFFFF#32) (hr_bin : (rv &&& 0x80000000#32) ≠ 0#32)
    (hov2 : (rv &&& 0x7FFFFFFF#32).toNat / 2 < old_cv)
    (hws2 : ws1[(rv &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    remapRsnWord old_cv ws1 vp lv rv ≠ 0xFFFFFFFF#32 := by
  rw [remapRsnWord_active hvp hlv, ite_eq_left ⟨hr_ne, hr_bin⟩, ite_eq_left ⟨hov2, hws2⟩]
  have hm := bij_map_of_ne hbij hov2 hws2
  rw [hm.2.1, Option.getD_some]
  exact (bv32_packed_bin_props _
    (Nat.lt_of_lt_of_le hm.1 (Nat.le_trans hbij.ncv_le (Nat.le_of_lt hcv)))).1

private theorem remapRsnWord_bin_unpack {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {ws1 ws2 : List (BitVec 32)} {vp : BitVec 8} {lv rv : BitVec 32}
    (hbij : CompactBijOk old_cv ncv vals ws1 ws2) (hcv : old_cv < 2 ^ 29)
    (hvp : vp ≠ 0#8) (hlv : 0 < lv.toNat)
    (hne : remapRsnWord old_cv ws1 vp lv rv ≠ 0xFFFFFFFF#32)
    (hbin : (remapRsnWord old_cv ws1 vp lv rv &&& 0x80000000#32) ≠ 0#32) :
    let ot := rv &&& 0x7FFFFFFF#32
    let ov2 := ot.toNat / 2
    let mv2 := (ws1[ov2]?.getD 0xFFFFFFFF#32).toNat
    rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 ∧
    ov2 < old_cv ∧ mv2 < ncv ∧
    ws1[ov2]? = some (BitVec.ofNat 32 mv2) ∧ ws2[mv2]? = some (BitVec.ofNat 32 ov2) ∧
    (remapRsnWord old_cv ws1 vp lv rv &&& 0x7FFFFFFF#32).toNat = 2 * mv2 + ot.toNat % 2 := by
  rw [remapRsnWord_active hvp hlv] at hne hbin ⊢
  by_cases h1 : rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left h1] at hne hbin ⊢
    by_cases h2 : (rv &&& 0x7FFFFFFF#32).toNat / 2 < old_cv ∧
        ws1[(rv &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
    · rw [ite_eq_left h2]
      have hm := bij_map_of_ne hbij h2.1 h2.2
      rw [hm.2.1, Option.getD_some]
      exact ⟨h1.1, h1.2, h2.1, hm.1, hm.2.1, hm.2.2,
        (bv32_packed_bin_props _
          (Nat.lt_of_lt_of_le hm.1 (Nat.le_trans hbij.ncv_le (Nat.le_of_lt hcv)))).2.2⟩
    · rw [ite_eq_right h2] at hne; exact absurd rfl hne
  · rw [ite_eq_right h1] at hne hbin
    exact absurd ⟨hne, hbin⟩ h1

private theorem remapRsnWord_lg_eq {old_cv : Nat} {ws1 : List (BitVec 32)}
    {vp : BitVec 8} {lv rv : BitVec 32} (hvp : vp ≠ 0#8) (hlv : 0 < lv.toNat)
    (hne : remapRsnWord old_cv ws1 vp lv rv ≠ 0xFFFFFFFF#32)
    (hlg : (remapRsnWord old_cv ws1 vp lv rv &&& 0x80000000#32) = 0#32) :
    remapRsnWord old_cv ws1 vp lv rv = rv ∧
    rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) = 0#32 := by
  rw [remapRsnWord_active hvp hlv] at hne hlg ⊢
  by_cases h1 : rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left h1] at hne hlg
    by_cases h2 : (rv &&& 0x7FFFFFFF#32).toNat / 2 < old_cv ∧
        ws1[(rv &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
    · rw [ite_eq_left h2] at hlg; exact absurd hlg (bv32_or_msb_and_msb_ne0 _)
    · rw [ite_eq_right h2] at hne; exact absurd rfl hne
  · rw [ite_eq_right h1] at hne hlg ⊢
    exact ⟨rfl, hne, hlg⟩

private theorem hrsn7_to_remap {old_cv nv ov : Nat} {vals6 vals1 : List (BitVec 8)}
    {ws1_6 ws1_2 ws2_6 ws2_2 lvl6 lvl1 rsn6 rsns6 rsn7 : List (BitVec 32)}
    (hws2 : ws2_6 = ws2_2) (hvals : vals6 = vals1) (hlvl : lvl6 = lvl1)
    (hrsn : rsn6 = rsns6) (hws1 : ws1_6 = ws1_2)
    (hov : (ws2_2[nv]?.getD 0#32).toNat = ov)
    (h : let ov' := (ws2_6[nv]?.getD 0#32).toNat
      let vp := vals6[2 * ov']?.getD 0#8
      let rv := rsn6[ov']?.getD 0xFFFFFFFF#32
      rsn7[nv]? = some
        (if vp = 0#8 ∨ lvl6[ov']?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < old_cv ∧ (ws1_6[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((ws1_6[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv)) :
    rsn7[nv]? = some (remapRsnWord old_cv ws1_2 (vals1[2 * ov]?.getD 0#8)
      (lvl1[ov]?.getD 0#32) (rsns6[ov]?.getD 0xFFFFFFFF#32)) := by
  subst hws2 hvals hlvl hrsn hws1 hov; exact h

private def TrailMapOk (old_cv ncv te : Nat) (trl1 lvl1 ws1 ws2 trl7 : List (BitVec 32)) : Prop :=
  ∀ i < te,
    let tl := (trl1[i]?.getD 0#32).toNat
    let v_old := tl / 2
    let mv := (ws1[v_old]?.getD 0xFFFFFFFF#32).toNat
    v_old < old_cv ∧ 0 < (lvl1[v_old]?.getD 0#32).toNat ∧
    mv < ncv ∧ ws2[mv]? = some (BitVec.ofNat 32 v_old) ∧
    (trl7[i]?.getD 0#32).toNat = 2 * mv + tl % 2 ∧
    (trl7[i]?.getD 0#32).toNat / 2 = mv ∧
    compactUnmapLit ws2 (trl7[i]?.getD 0#32).toNat = tl

private theorem trail_k_remap_xor1 {old_cv ncv te : Nat} {vals : List (BitVec 8)}
    {trl1 lvl1 ws1 ws2 trl7 : List (BitVec 32)}
    (hbij : CompactBijOk old_cv ncv vals ws1 ws2)
    (htrl : TrailMapOk old_cv ncv te trl1 lvl1 ws1 ws2 trl7)
    {k : Nat} (hk : k < te) {old_lit new_lit : Nat}
    (htk : (trl1[k]?.getD 0#32).toNat = old_lit ^^^ 1)
    (hmap : ws1[old_lit / 2]? = some (BitVec.ofNat 32 (new_lit / 2)))
    (hnl : new_lit / 2 < ncv) (hmod : old_lit % 2 = new_lit % 2) :
    (trl7[k]?.getD 0#32).toNat = new_lit ^^^ 1 := by
  have hdiv : (trl1[k]?.getD 0#32).toNat / 2 = old_lit / 2 := by
    rw [htk, Common.nat_xor1_div2]
  have h32 : new_lit / 2 < 2 ^ 32 := lt_pow32_of_lt_hi
    (Nat.lt_trans hnl (Nat.lt_of_le_of_lt hbij.ncv_le hbij.old_cv_lt))
  rw [(htrl k hk).2.2.2.2.1, hdiv, hmap, Option.getD_some, bv32_ofNat_toNat h32, htk,
    two_mul_add_xor1_mod2, hmod, Nat.div_add_mod]

private theorem compactTrailWitness_dec_earliest {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 : FullHdr} {ncv al6 : BitVec 64} {vs1 vs2 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hg : PosLevelGuardOk h1 ncv vs2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hcv29 : h1.cur_vars.toNat < 2 ^ 29)
    (h2_trl : vs2.trail = vs1.trail) (h2_rsn : vs2.reason = vs1.reason)
    (htrl_i : TrailMapOk h1.cur_vars.toNat ncv.toNat h1.trail_end.toNat
      vs1.trail vs1.level vs2.work_stk1 vs2.work_stk2 vs7.trail)
    (hlvl_trl : ∀ i < h1.trail_end.toNat,
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hrsn_trl : ∀ i < h1.trail_end.toNat,
      let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
      vs7.reason[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        remapRsnWord h1.cur_vars.toNat vs2.work_stk1 (vs1.values[2 * ov]?.getD 0#8)
          (vs1.level[ov]?.getD 0#32) (rsns6[ov]?.getD 0xFFFFFFFF#32)) :
    ∀ i j, i < h1.trail_end.toNat → j < h1.trail_end.toNat →
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (vs7.level[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
      (0 < (vs7.level[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
        vs7.reason[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32) →
      j ≤ i := by
  intro i j hi hj hlvleq hj_dec
  rw [hlvl_trl i hi, hlvl_trl j hj] at hlvleq
  have htj := htrl_i j hj
  have hj_rsn := hj_dec.2; rw [hrsn_trl j hj] at hj_rsn
  have hvp_ne := trail_pos_val_ne0 hw1 hj
  have hj_rsn_old :
      vs1.reason[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    let ov := (vs1.trail[j]?.getD 0#32).toNat / 2
    by_cases hr1 : vs1.reason[ov]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · exact hr1
    · by_cases hbin1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hrsn6_eq : rsns6[ov]? = vs1.reason[ov]? := hrp.1 ov htj.1 (Or.inr (Or.inl hbin1))
        rcases (hg.trail_ok j hj).2.2.2 with h0 | hbin_g | hlg_g
        · rw [h2_trl, h2_rsn] at h0; exact absurd h0 hr1
        · have hov2_lt := hbin_g.2.1; have hws_ov2 := hbin_g.2.2.2
          rw [h2_trl, h2_rsn] at hov2_lt hws_ov2
          rw [hrsn6_eq] at hj_rsn
          exact absurd hj_rsn (remapRsnWord_bin_ne_ff hbij hcv29 hvp_ne htj.2.1 hr1 hbin1
            hov2_lt (bij_ws1_ne_ff_of_lt hbij hws_ov2))
        · have hz := hlg_g.1; rw [h2_trl, h2_rsn] at hz; exact absurd hz hbin1
      · have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
          Classical.not_not.mp hbin1
        let p := (vs1.trail[j]?.getD 0#32).toNat
        have htv_s : vs1.values[2 * ov + p % 2]?.getD 0#8 = 1#8 :=
          (Nat.div_add_mod p 2).symm ▸ hw1.trail_vals_true j hj
        rcases hrp.2 ov htj.1 (p % 2) (Nat.mod_lt p Nat.zero_lt_two) htv_s htj.2.1 hr1 hlg1 with
          ⟨q, hq⟩ | hpost
        · rw [hq.2.2.2.2.2.1, Option.getD_some] at hj_rsn
          have hbp := bv32_promoted_bin_props hq.2.2.2.1 hcv29
          exact absurd hj_rsn (remapRsnWord_bin_ne_ff hbij hcv29 hvp_ne htj.2.1 hbp.2.1 hbp.1
            (hbp.2.2.symm ▸ hq.2.2.2.1) (hbp.2.2.symm ▸ hq.2.2.2.2.1))
        · rw [remapRsnWord_active hvp_ne htj.2.1, ite_eq_right (fun hc => hc.2 hpost.2.1)] at hj_rsn
          exact absurd hj_rsn hpost.1
  exact hw1.dec_earliest i j hi hj hlvleq ⟨htj.2.1, hj_rsn_old⟩

private theorem compactTrailWitness_bin_reason {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 : FullHdr} {ncv al6 : BitVec 64} {vs1 vs2 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hcv29 : h1.cur_vars.toNat < 2 ^ 29)
    (hvals_lit : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = vs1.values[compactUnmapLit vs2.work_stk2 l]?.getD 0#8)
    (htrl_i : TrailMapOk h1.cur_vars.toNat ncv.toNat h1.trail_end.toNat
      vs1.trail vs1.level vs2.work_stk1 vs2.work_stk2 vs7.trail)
    (hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hlvl_trl : ∀ i < h1.trail_end.toNat,
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hrsn_trl : ∀ i < h1.trail_end.toNat,
      let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
      vs7.reason[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        remapRsnWord h1.cur_vars.toNat vs2.work_stk1 (vs1.values[2 * ov]?.getD 0#8)
          (vs1.level[ov]?.getD 0#32) (rsns6[ov]?.getD 0xFFFFFFFF#32))
    (hw3m_ar : ∀ idx < h1.trail_end.toNat,
      let p := (vs1.trail[idx]?.getD 0#32).toNat
      let r := vs1.reason[p / 2]?.getD 0xFFFFFFFF#32
      r ≠ 0xFFFFFFFF#32 → (r &&& 0x80000000#32) = 0#32 →
      ∀ q ∈ arenaClauseLits ar3m r.toNat,
        q = p ∨ (vs1.level[q / 2]?.getD 0#32).toNat = 0 ∨
        ∃ k < idx, (vs1.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs1.level[q / 2]?.getD 0#32).toNat ≤ (vs1.level[p / 2]?.getD 0#32).toNat) :
    ∀ i < h1.trail_end.toNat,
      let p := (vs7.trail[i]?.getD 0#32).toNat
      let rsn := vs7.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) ≠ 0#32 →
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * ncv.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [compactUnmapLit vs2.work_stk2 p, compactUnmapLit vs2.work_stk2 ot]) ∧
        (((vs7.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs7.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < i, (vs7.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs7.level[ot / 2]?.getD 0#32).toNat ≤ (vs7.level[p / 2]?.getD 0#32).toNat) := by
  intro i hi
  have ht := htrl_i i hi
  dsimp only; intro hrs7_ne hrs7_b
  have hrs_eq := hrsn_trl i hi
  rw [hrs_eq] at hrs7_ne hrs7_b
  have hu := remapRsnWord_bin_unpack hbij hcv29 (trail_pos_val_ne0 hw1 hi) ht.2.1 hrs7_ne hrs7_b
  let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
  let ot6 := rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32
  let mv2 := (vs2.work_stk1[ot6.toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  have hot_eq' :
      (vs7.reason[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x7FFFFFFF#32).toNat =
      2 * mv2 + ot6.toNat % 2 :=
    (congrArg (fun w => (w &&& 0x7FFFFFFF#32).toNat) hrs_eq).trans hu.2.2.2.2.2.2
  rw [hot_eq']
  have hmod_ot := Nat.mod_lt ot6.toNat Nat.zero_lt_two
  have hlt_ot : 2 * mv2 + ot6.toNat % 2 < 2 * ncv.toNat := nat_two_mul_add_lt hu.2.2.2.1 hmod_ot
  have hdiv_ot : (2 * mv2 + ot6.toNat % 2) / 2 = mv2 := nat_two_mul_add_div2 hmod_ot
  have hcu_ot : compactUnmapLit vs2.work_stk2 (2 * mv2 + ot6.toNat % 2) = ot6.toNat :=
    compactUnmapLit_two_mul_add_mod hu.2.2.2.2.2.1
      (lt_pow32_of_lt_hi (Nat.lt_trans hu.2.2.1 hbij.old_cv_lt))
  have hlvl_mv2 :
      (vs7.level[(2 * mv2 + ot6.toNat % 2) / 2]?.getD 0#32).toNat =
      (vs1.level[ot6.toNat / 2]?.getD 0#32).toNat := by
    rw [hdiv_ot, hlvl_nv mv2 hu.2.2.2.1, hu.2.2.2.2.2.1, Option.getD_some,
      bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans hu.2.2.1 hbij.old_cv_lt))]
  have hr1_ne : vs1.reason[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun h0 => by
    have h6 := hu.1; rw [hrp.1 ov ht.1 (Or.inl h0), h0] at h6; exact h6 rfl
  have htrail_step : ∀ k < i, (vs1.trail[k]?.getD 0#32).toNat = ot6.toNat ^^^ 1 →
      (vs1.level[ot6.toNat / 2]?.getD 0#32).toNat ≤ (vs1.level[ov]?.getD 0#32).toNat →
      ∃ k < i, (vs7.trail[k]?.getD 0#32).toNat = (2 * mv2 + ot6.toNat % 2) ^^^ 1 ∧
        (vs7.level[(2 * mv2 + ot6.toNat % 2) / 2]?.getD 0#32).toNat ≤
        (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
    fun k hk htk hlv_k =>
      ⟨k, hk,
       trail_k_remap_xor1 hbij htrl_i (Nat.lt_trans hk hi) htk (hdiv_ot.symm ▸ hu.2.2.2.2.1)
         (hdiv_ot.symm ▸ hu.2.2.2.1) (nat_two_mul_add_mod2 hmod_ot).symm,
       by rw [hlvl_mv2, hlvl_trl i hi]; exact hlv_k⟩
  refine ⟨hlt_ot, ?_⟩
  by_cases hbin1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · have hot_old : ot6.toNat = (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat := by
      dsimp only [ot6]; rw [hrp.1 ov ht.1 (Or.inr (Or.inl hbin1))]
    have hri := hw1.reason_inv i hi hr1_ne; dsimp only at hri
    rw [ite_eq_left hbin1] at hri
    refine ⟨by rw [ht.2.2.2.2.2.2, hcu_ot, hot_old]; exact hri.2.1, ?_⟩
    rcases hri.2.2 with ⟨hl0, hvf⟩ | ⟨k, hk, htk, hlv_k⟩
    · exact Or.inl ⟨by rw [hlvl_mv2, hot_old]; exact hl0,
        by rw [hvals_lit _ hlt_ot, hcu_ot, hot_old]; exact hvf⟩
    · exact Or.inr (htrail_step k hk (hot_old.symm ▸ htk) (hot_old.symm ▸ hlv_k))
  · have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
      Classical.not_not.mp hbin1
    let p_old := (vs1.trail[i]?.getD 0#32).toNat
    have htv_s : vs1.values[2 * ov + p_old % 2]?.getD 0#8 = 1#8 :=
      (Nat.div_add_mod p_old 2).symm ▸ hw1.trail_vals_true i hi
    rcases hrp.2 ov ht.1 (p_old % 2) (Nat.mod_lt p_old Nat.zero_lt_two) htv_s ht.2.1 hr1_ne
        hlg1 with hprom | hlg_post
    · rcases hprom with ⟨q, hq_p⟩
      have hot_eq_q : ot6.toNat = q := by
        dsimp only [ot6]; rw [hq_p.2.2.2.2.2.1, Option.getD_some]
        exact (bv32_promoted_bin_props hq_p.2.2.2.1 hcv29).2.2
      refine ⟨by
        rw [ht.2.2.2.2.2.2, hcu_ot, hot_eq_q, ← Nat.div_add_mod (vs1.trail[i]?.getD 0#32).toNat 2]
        exact hq_p.2.2.2.2.2.2, ?_⟩
      rcases hw3m_ar i hi hr1_ne hlg1 q hq_p.1 with hqp | hl0 | ⟨k, hk, htk, hlv_k⟩
      · exact absurd (hqp.trans (Nat.div_add_mod p_old 2).symm) hq_p.2.1
      · have hqp := hq_p.2.2.1; rw [hl0] at hqp; exact absurd hqp (Nat.lt_irrefl 0)
      · exact Or.inr (htrail_step k hk (hot_eq_q.symm ▸ htk) (hot_eq_q.symm ▸ hlv_k))
    · exact absurd hlg_post.2.1 hu.2.1

private theorem compactTrailWitness_arena_reason {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 : FullHdr} {ncv al6 : BitVec 64} {vs1 vs2 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hcv29 : h1.cur_vars.toNat < 2 ^ 29)
    (htrl_i : TrailMapOk h1.cur_vars.toNat ncv.toNat h1.trail_end.toNat
      vs1.trail vs1.level vs2.work_stk1 vs2.work_stk2 vs7.trail)
    (hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hlvl_trl : ∀ i < h1.trail_end.toNat,
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hrsn_trl : ∀ i < h1.trail_end.toNat,
      let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
      vs7.reason[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        remapRsnWord h1.cur_vars.toNat vs2.work_stk1 (vs1.values[2 * ov]?.getD 0#8)
          (vs1.level[ov]?.getD 0#32) (rsns6[ov]?.getD 0xFFFFFFFF#32))
    (hw3m_ar : ∀ idx < h1.trail_end.toNat,
      let p := (vs1.trail[idx]?.getD 0#32).toNat
      let r := vs1.reason[p / 2]?.getD 0xFFFFFFFF#32
      r ≠ 0xFFFFFFFF#32 → (r &&& 0x80000000#32) = 0#32 →
      ∀ q ∈ arenaClauseLits ar3m r.toNat,
        q = p ∨ (vs1.level[q / 2]?.getD 0#32).toNat = 0 ∨
        ∃ k < idx, (vs1.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs1.level[q / 2]?.getD 0#32).toNat ≤ (vs1.level[p / 2]?.getD 0#32).toNat) :
    ∀ idx < h1.trail_end.toNat,
      let p := (vs7.trail[idx]?.getD 0#32).toNat
      let rsn := vs7.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
        rsn.toNat ∈ arenaClauseRefs ar6 al6.toNat ∧
        arenaClauseGarb ar6 rsn.toNat = false ∧
        p ∈ arenaClauseLits ar6 rsn.toNat ∧
        ∀ q ∈ arenaClauseLits ar6 rsn.toNat,
          q = p ∨
          ((vs7.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs7.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs7.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs7.level[q / 2]?.getD 0#32).toNat ≤ (vs7.level[p / 2]?.getD 0#32).toNat := by
  intro idx hidx
  have ht := htrl_i idx hidx
  dsimp only; intro hrs7_ne hrs7_lg
  have hrs_eq := hrsn_trl idx hidx
  rw [hrs_eq] at hrs7_ne hrs7_lg
  have hlg := remapRsnWord_lg_eq (trail_pos_val_ne0 hw1 hidx) ht.2.1 hrs7_ne hrs7_lg
  rw [hrs_eq.trans hlg.1]
  let p_old := (vs1.trail[idx]?.getD 0#32).toNat
  let ov := p_old / 2
  have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := by
    by_cases h1b : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
    · have h6 := hlg.2.2; rw [hrp.1 ov ht.1 (Or.inr (Or.inl h1b))] at h6; exact absurd h6 h1b
    · exact Classical.not_not.mp h1b
  have hr1_ne : vs1.reason[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun h0 => by
    have h6 := hlg.2.1; rw [hrp.1 ov ht.1 (Or.inl h0), h0] at h6; exact h6 rfl
  have htv_s : vs1.values[2 * ov + p_old % 2]?.getD 0#8 = 1#8 :=
    (Nat.div_add_mod p_old 2).symm ▸ hw1.trail_vals_true idx hidx
  rcases hrp.2 ov ht.1 (p_old % 2) (Nat.mod_lt p_old Nat.zero_lt_two) htv_s ht.2.1 hr1_ne
      hlg1 with hprom | hpost
  · rcases hprom with ⟨q, hq_p⟩
    have h6 := hlg.2.2; rw [hq_p.2.2.2.2.2.1, Option.getD_some] at h6
    exact absurd h6 (bv32_promoted_bin_props hq_p.2.2.2.1 hcv29).1
  · have hp7_lt : (vs7.trail[idx]?.getD 0#32).toNat < 2 * ncv.toNat :=
      ht.2.2.2.2.1.symm ▸ nat_two_mul_add_lt ht.2.2.1 (Nat.mod_lt p_old Nat.zero_lt_two)
    rcases hpost.2.2.2.2.2.1 with ⟨np, hnp_in, hnp_eq⟩
    have hnp_eq_p7 : np = (vs7.trail[idx]?.getD 0#32).toNat :=
      compactUnmapLit_inj hbij (hpost.2.2.2.2.1 np hnp_in) hp7_lt
        (hnp_eq.trans ((Nat.div_add_mod p_old 2).trans ht.2.2.2.2.2.2.symm))
    refine ⟨hpost.2.2.1, hpost.2.2.2.1, hnp_eq_p7 ▸ hnp_in, fun q7 hq7_mem => ?_⟩
    have hq7_lt : q7 < 2 * ncv.toNat := hpost.2.2.2.2.1 q7 hq7_mem
    have hqs := hpost.2.2.2.2.2.2 q7 hq7_mem
    rcases hqs.2 with hq_eq_p | ⟨hq_pos, hq_ne_p⟩
    · exact Or.inl (compactUnmapLit_inj hbij hq7_lt hp7_lt
        (hq_eq_p.trans ((Nat.div_add_mod p_old 2).trans ht.2.2.2.2.2.2.symm)))
    · rcases hw3m_ar idx hidx hr1_ne hlg1 (compactUnmapLit vs2.work_stk2 q7) hqs.1 with
        hqp | hl0 | ⟨k, hk, htk, hlv_k⟩
      · exact absurd (hqp.trans (Nat.div_add_mod p_old 2).symm) hq_ne_p
      · rw [hl0] at hq_pos; exact absurd hq_pos (Nat.lt_irrefl 0)
      · have hq7_div : q7 / 2 < ncv.toNat := nat_div2_lt hq7_lt
        have hinv_q7 := bij_inv_of_lt hbij hq7_div
        refine Or.inr (Or.inr ⟨k, hk,
          trail_k_remap_xor1 hbij htrl_i (Nat.lt_trans hk hidx) htk
            (by rw [compactUnmapLit_div2]; exact hinv_q7.2.2) hq7_div (compactUnmapLit_mod2 q7),
          ?_⟩)
        rw [hlvl_nv (q7 / 2) hq7_div, hlvl_trl idx hidx, ← compactUnmapLit_div2 q7]
        exact hlv_k

public theorem compactTrailWitness_of_ast0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h3 h7 : FullHdr} {ncv al6 : BitVec 64}
    {vs1 vs2 vs3 vs6 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hg : PosLevelGuardOk h1 ncv vs2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hmx_lt : h1.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (h3_te : h3.trail_end = h1.trail_end)
    (h2_trl : vs2.trail = vs1.trail) (h2_lvl : vs2.level = vs1.level)
    (h2_rsn : vs2.reason = vs1.reason)
    (htrl3 : vs3.trail = vs1.trail) (hlvl3 : vs3.level = vs1.level)
    (hrsn3 : vs3.reason = vs1.reason)
    (h7_te : h7.trail_end = h1.trail_end)
    (h7_cl : h7.cur_level = h1.cur_level) (h7_al : h7.arena_len = al6)
    (h6_lvl : vs6.level = vs1.level) (h6_vals : vs6.values = vs1.values)
    (h6_rsn : vs6.reason = rsns6) (h6_trl : vs6.trail = vs1.trail)
    (h6_ws1 : vs6.work_stk1 = vs2.work_stk1) (h6_ws2 : vs6.work_stk2 = vs2.work_stk2)
    (h6_ftrl : vs6.frame_trail = vs1.frame_trail)
    (h7_ar : vs7.arena = ar6)
    (h7_ftrl : vs7.frame_trail = vs6.frame_trail.set 0 0#32)
    (hlvl7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      vs7.level[nv]? = vs6.level[ov]? ∧
      vs7.values[2 * nv]? = vs6.values[2 * ov]? ∧
      (vs7.values[2 * nv + 1]? = vs6.values[2 * ov + 1]? ∨
        (vs6.level[ov]? = some 0#32 ∧ vs6.values[2 * ov]?.getD 0#8 ≠ 0#8 ∧
          vs7.values[2 * nv + 1]? = some (-vs6.values[2 * ov]?.getD 0#8))))
    (hrsn7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      let vp := vs6.values[2 * ov]?.getD 0#8
      let rv := vs6.reason[ov]?.getD 0xFFFFFFFF#32
      vs7.reason[nv]? = some
        (if vp = 0#8 ∨ vs6.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < h1.cur_vars.toNat ∧
               (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv))
    (htrl7 : ∀ i < h1.trail_end.toNat,
      let tl := (vs6.trail[i]?.getD 0#32).toNat
      let mv := (vs6.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      vs7.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
      ((∀ j, i < j → j < h1.trail_end.toNat →
        (vs6.work_stk1[(vs6.trail[j]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat ≠ mv) →
        (vs7.trail_pos[mv]?.getD 0#32).toNat = i))
    (hlvl_le7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat ≤ h1.cur_level.toNat)
    (hrsn0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      vs7.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7 := by
  have hcv29 : h1.cur_vars.toNat < 2 ^ 29 := cv_lt_pow29 hcv_le hmx_lt
  have hvals_lit : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 =
        vs1.values[compactUnmapLit vs2.work_stk2 l]?.getD 0#8 := by
    intro l hl
    have hnv : l / 2 < ncv.toNat := nat_div2_lt hl
    have hov_lt := (bij_inv_of_lt hbij hnv).1
    let ov := (vs2.work_stk2[l / 2]?.getD 0#32).toNat
    have hl7 := hlvl7 (l / 2) hnv
    rw [h6_ws2, h6_lvl, h6_vals] at hl7
    change vs7.values[l]?.getD 0#8 = vs1.values[2 * ov + l % 2]?.getD 0#8
    rcases Nat.mod_two_eq_zero_or_one l with hm | hm
    · rw [hm, Nat.add_zero, ← nat_two_mul_div2_of_mod0 hm]
      exact congrArg (·.getD 0#8) hl7.2.1
    · rw [hm, ← nat_two_mul_div2_add1_of_mod1 hm]
      rcases hl7.2.2 with hsame | ⟨_, hne0, hnegv⟩
      · exact congrArg (·.getD 0#8) hsame
      · rw [hnegv, Option.getD_some]
        rcases hw1.vals_domain (2 * ov) (nat_two_mul_lt hov_lt) with hz | h1v | hff
        · exact absurd hz hne0
        · have hneg1 := (hw1.vals_neg_iff (2 * ov + 1)
              (nat_two_mul_add_lt hov_lt (by decide : 1 < 2))).mpr
            (by rw [Common.nat_two_mul_add_one_xor_one]; exact h1v)
          rw [h1v, hneg1]; decide
        · have hpos1 := (hw1.vals_neg_iff (2 * ov) (nat_two_mul_lt hov_lt)).mp hff
          rw [Common.nat_two_mul_xor_one] at hpos1
          rw [hff, hpos1]; decide
  have htrl_i : TrailMapOk h1.cur_vars.toNat ncv.toNat h1.trail_end.toNat
      vs1.trail vs1.level vs2.work_stk1 vs2.work_stk2 vs7.trail := by
    intro i hi
    have htok := hg.trail_ok i hi
    have hv1 : (vs1.trail[i]?.getD 0#32).toNat / 2 < h1.cur_vars.toNat := h2_trl ▸ htok.1
    have hlv1 : 0 < (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
      h2_trl ▸ h2_lvl ▸ htok.2.1
    have hws1 : (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
        ncv.toNat := h2_trl ▸ htok.2.2.1
    let tl := (vs1.trail[i]?.getD 0#32).toNat
    let mv := (vs2.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
    have hmap := bij_map_of_lt hbij hv1 hws1
    have ht7 := (htrl7 i hi).1; rw [h6_trl, h6_ws1] at ht7
    have hmv29 : mv < 2 ^ 29 :=
      Nat.lt_of_lt_of_le hmap.1 (Nat.le_trans hbij.ncv_le (Nat.le_of_lt hcv29))
    have ht7_nat : (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 := by
      rw [ht7, Option.getD_some,
        bv32_ofNat_toNat (lt_pow32_of_lt_hi (two_mul_add_mod_lt_hi hmv29))]
    have ht7_div : (vs7.trail[i]?.getD 0#32).toNat / 2 = mv := by
      rw [ht7_nat, nat_two_mul_add_div2 (Nat.mod_lt tl Nat.zero_lt_two)]
    have hcu : compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl := by
      rw [ht7_nat]
      exact compactUnmapLit_two_mul_add_mod hmap.2.2
        (lt_pow32_of_lt_hi (Nat.lt_trans hv1 hbij.old_cv_lt))
    exact ⟨hv1, hlv1, hmap.1, hmap.2.2, ht7_nat, ht7_div, hcu⟩
  have htr_inj : ∀ i j, i < h1.trail_end.toNat → j < h1.trail_end.toNat →
      (vs7.trail[i]?.getD 0#32).toNat / 2 = (vs7.trail[j]?.getD 0#32).toNat / 2 → i = j := by
    intro i j hi hj heq
    have hti := htrl_i i hi; have htj := htrl_i j hj
    rw [hti.2.2.2.2.2.1, htj.2.2.2.2.2.1] at heq
    exact hw1.trail_vars_nodup i j hi hj
      (bij_inv_inj hbij hti.1 htj.1 (heq ▸ hti.2.2.2.1) htj.2.2.2.1)
  have hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat := by
    intro nv hnv
    have h := (hlvl7 nv hnv).1; rw [h6_ws2, h6_lvl] at h
    exact congrArg (fun o => (o.getD 0#32).toNat) h
  have hlvl_trl : ∀ i < h1.trail_end.toNat,
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    intro i hi
    have ht := htrl_i i hi
    rw [ht.2.2.2.2.2.1, hlvl_nv _ ht.2.2.1, ht.2.2.2.1, Option.getD_some,
      bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans ht.1 hbij.old_cv_lt))]
  have hrsn_trl : ∀ i < h1.trail_end.toNat,
      let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
      vs7.reason[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        remapRsnWord h1.cur_vars.toNat vs2.work_stk1 (vs1.values[2 * ov]?.getD 0#8)
          (vs1.level[ov]?.getD 0#32) (rsns6[ov]?.getD 0xFFFFFFFF#32) := by
    intro i hi
    have ht := htrl_i i hi
    have hinv_nat :
        (vs2.work_stk2[(vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat]?.getD 0#32).toNat = (vs1.trail[i]?.getD 0#32).toNat / 2 := by
      rw [ht.2.2.2.1, Option.getD_some,
        bv32_ofNat_toNat (lt_pow32_of_lt_hi (Nat.lt_trans ht.1 hbij.old_cv_lt))]
    have h := hrsn7_to_remap h6_ws2 h6_vals h6_lvl h6_rsn h6_ws1 hinv_nat (hrsn7 _ ht.2.2.1)
    rw [ht.2.2.2.2.2.1, h, Option.getD_some]
  have hw3m_ar : ∀ idx < h1.trail_end.toNat,
      let p := (vs1.trail[idx]?.getD 0#32).toNat
      let r := vs1.reason[p / 2]?.getD 0xFFFFFFFF#32
      r ≠ 0xFFFFFFFF#32 → (r &&& 0x80000000#32) = 0#32 →
      ∀ q ∈ arenaClauseLits ar3m r.toNat,
        q = p ∨ (vs1.level[q / 2]?.getD 0#32).toNat = 0 ∨
        ∃ k < idx, (vs1.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs1.level[q / 2]?.getD 0#32).toNat ≤ (vs1.level[p / 2]?.getD 0#32).toNat := by
    intro idx hidx; dsimp only; intro hr_ne hr_lg q hq
    have hri := (coreWitness_ar_reason_inv hw3m (h3_te ▸ hidx)
      (by rw [htrl3, hrsn3]; exact hr_ne)
      (by rw [htrl3, hrsn3]; exact hr_lg)).2.2 q
      (by rw [htrl3, hrsn3]; exact hq)
    rcases hri with hqp | ⟨hl0, _⟩ | ⟨k, hk, htk, hlv⟩
    · exact Or.inl (htrl3 ▸ hqp)
    · exact Or.inr (Or.inl (hlvl3 ▸ hl0))
    · exact Or.inr (Or.inr ⟨k, hk, htrl3 ▸ htk, htrl3 ▸ hlvl3 ▸ hlv⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h7_cl, h7_te]; exact hw1.cur_level_le
  · intro i hi; rw [h7_te] at hi
    have ht := htrl_i i hi
    exact ht.2.2.2.2.1.symm ▸ nat_two_mul_add_lt ht.2.2.1 (Nat.mod_lt _ Nat.zero_lt_two)
  · intro i j hi hj heq; rw [h7_te] at hi hj; exact htr_inj i j hi hj heq
  · intro i hi; rw [h7_te] at hi
    have ht := htrl_i i hi
    have hlt7 : (vs7.trail[i]?.getD 0#32).toNat < 2 * ncv.toNat :=
      ht.2.2.2.2.1.symm ▸ nat_two_mul_add_lt ht.2.2.1 (Nat.mod_lt _ Nat.zero_lt_two)
    rw [hvals_lit _ hlt7, ht.2.2.2.2.2.2]; exact hw1.trail_vals_true i hi
  · intro l hl hv1 hlvl_pos
    rw [hvals_lit l hl] at hv1
    have hnv : l / 2 < ncv.toNat := nat_div2_lt hl
    have hinv := bij_inv_of_lt hbij hnv
    rw [hlvl_nv (l / 2) hnv] at hlvl_pos
    have hcu_div := compactUnmapLit_div2 (inv := vs2.work_stk2) l
    obtain ⟨i, hi, htrl_eq⟩ := hw1.vals_pos_on_trail (compactUnmapLit vs2.work_stk2 l)
      (nat_two_mul_add_lt hinv.1 (Nat.mod_lt l Nat.zero_lt_two)) hv1 (hcu_div.symm ▸ hlvl_pos)
    refine ⟨i, h7_te ▸ hi, ?_⟩
    have htl_div :
        (vs1.trail[i]?.getD 0#32).toNat / 2 = (vs2.work_stk2[l / 2]?.getD 0#32).toNat := by
      rw [htrl_eq, hcu_div]
    have hnv32 : l / 2 < 2 ^ 32 := lt_pow32_of_lt_hi
      (Nat.lt_trans hnv (Nat.lt_of_le_of_lt hbij.ncv_le hbij.old_cv_lt))
    rw [(htrl_i i hi).2.2.2.2.1, htl_div, hinv.2.2, Option.getD_some, bv32_ofNat_toNat hnv32,
      htrl_eq, compactUnmapLit_mod2 l, Nat.div_add_mod]
  · intro l hl hv1; rw [h7_cl]; exact hlvl_le7 l hl hv1
  · rw [h7_te]
    exact compactTrailWitness_dec_earliest hw1 hbij hg hrp hcv29 h2_trl h2_rsn
      htrl_i hlvl_trl hrsn_trl
  · intro L h1L hL; rw [h7_cl] at hL
    obtain ⟨i, hi, hli⟩ := hw1.levels_inhabited L h1L hL
    exact ⟨i, h7_te ▸ hi, (hlvl_trl i hi).trans hli⟩
  · intro i hi; rw [h7_te] at hi
    have hdi := (htrl_i i hi).2.2.2.2.2.1
    rw [hdi, ← h6_trl, ← h6_ws1]
    refine (htrl7 i hi).2 fun j hj_gt hj_lt hne => ?_
    rw [h6_trl, h6_ws1] at hne
    have hcontra : (vs7.trail[j]?.getD 0#32).toNat / 2 = (vs7.trail[i]?.getD 0#32).toNat / 2 := by
      rw [hdi, (htrl_i j hj_lt).2.2.2.2.2.1]; exact hne
    exact Nat.ne_of_gt hj_gt (htr_inj j i hj_lt hi hcontra)
  · exact hrsn0_7
  · intro L hL; rw [h7_cl] at hL; rw [h7_te, h7_ftrl]
    have hlt1 := hw1.frame_trail_lt L hL
    by_cases hL0 : L = 0
    · rw [ite_eq_left hL0]; exact Nat.zero_le _
    · rw [ite_eq_right hL0] at hlt1 ⊢
      rw [h6_ftrl, List.getElem?_set_ne (Ne.symm hL0)]; exact hlt1
  · intro L1 L2 h12 h2; rw [h7_cl] at h2; rw [h7_ftrl]
    have hm1 := hw1.frame_trail_mono L1 L2 h12 h2
    by_cases hL1 : L1 = 0
    · rw [ite_eq_left hL1]; exact Nat.zero_le _
    · have hL2 : L2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_ne_zero hL1) h12)
      rw [ite_eq_right hL1, ite_eq_right hL2] at hm1 ⊢
      rw [h6_ftrl, List.getElem?_set_ne (Ne.symm hL1), List.getElem?_set_ne (Ne.symm hL2)]
      exact hm1
  · intro L h1L hL i hi; rw [h7_cl] at hL
    have hL0 : L ≠ 0 := Nat.ne_of_gt h1L
    rw [h7_ftrl, h6_ftrl, List.getElem?_set_ne (Ne.symm hL0)] at hi
    have hft_le := hw1.frame_trail_lt L hL; rw [ite_eq_right hL0] at hft_le
    rw [hlvl_trl i (Nat.lt_of_lt_of_le hi hft_le)]
    exact hw1.frame_trail_before_lt L h1L hL i hi
  · rw [h7_te]
    exact compactTrailWitness_bin_reason hw1 hbij hrp hcv29 hvals_lit
      htrl_i hlvl_nv hlvl_trl hrsn_trl hw3m_ar
  · rw [h7_te, h7_al, h7_ar]
    exact compactTrailWitness_arena_reason hw1 hbij hrp hcv29
      htrl_i hlvl_nv hlvl_trl hrsn_trl hw3m_ar

end LeanQbe.T.Examples.Kissat.Proofs.Compact
