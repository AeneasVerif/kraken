/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

/-!
# Helpers for `kissat_large_on_the_fly_strengthen` (`Proofs.Deduce.OtfsLargeCore`)

Pure BitVec, header/footprint framing, active-literal count, swap, in-place shrink, watch-slice,
and postcondition lemmas over `OtfsLargeOk`, `DeduceCutCoreInvW`, and `ArrSet otfsLargeArrs`
for `Proofs.Deduce.kissat_large_on_the_fly_strengthen`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat` & `BitVec` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem add_lt_of_add_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem add_ne_add_of_ne {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun he => h (Nat.add_left_cancel he)
private theorem sub_lt_of_succ_le_sub {t p f : Nat} (hpt : p < t) (hfl : t - p < f + 1) :
    t - (p + 1) < f := by
  have h1 : t - (p + 1) + 1 = t - p := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hpt)]
  exact Nat.lt_of_succ_lt_succ (by change t - (p + 1) + 1 < f + 1; rwa [h1])
private theorem bv32_ne_sent_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 32 - 1) : x ≠ 0xFFFFFFFF#32 :=
  fun he => Nat.ne_of_lt h (congrArg BitVec.toNat he : x.toNat = 2 ^ 32 - 1)
private theorem cref_lt_hi31 {alen cap r : Nat}
    (hr3 : r + 3 ≤ alen) (hal : alen ≤ cap) (hcap : cap < 2 * dimacsBound) : r < 2 ^ 31 - 1 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (le_of_add_le hr3) hal) hcap) (d_true rfl)
private theorem lit_ne_sent_of_lt {cv mv : Nat} {w : BitVec 32}
    (hlt : w.toNat < 2 * cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) : w ≠ 0xFFFFFFFF#32 :=
  bv32_ne_sent_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmv (d_true rfl)) (d_true rfl)))
private theorem wf_r_lt_r3 {r : Nat} : r < r + 3 := Nat.lt_add_of_pos_right (d_true rfl)
private theorem wf_r1_lt_r3 {r : Nat} : r + 1 < r + 3 := Nat.add_lt_add_left (d_true rfl) r
private theorem wf_r2_lt_r3 {r : Nat} : r + 2 < r + 3 := Nat.add_lt_add_left (d_true rfl) r

/-! ## 1. BitVec, Header & `OtfsLargeOk` Frame Helpers -/

public theorem otfs_bv32_ofNat_add1 (n : Nat) : BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod])
public theorem otfs_bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := bv32_lshr1_toNat x

public theorem otfs_bv32_lshr31_nat_cases (w : BitVec 32) :
    ((w &&& 0x80000000#32) = 0#32 → (w >>> (31 : BitVec 32)).toNat = 0) ∧
    ((w &&& 0x80000000#32) ≠ 0#32 → (w >>> (31 : BitVec 32)).toNat = 1) := by
  have hsh : (w >>> (31 : BitVec 32)).toNat = w.toNat / 2 ^ 31 := by
    rw [show w >>> (31 : BitVec 32) = w >>> (31 : Nat) from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hiff := bv32_lt_highbit_iff w
  refine ⟨fun h => hsh ▸ Nat.div_eq_of_lt (hiff.mpr h), fun h => hsh ▸ Nat.div_eq_of_lt_le
    (Nat.one_mul (2 ^ 31) ▸ Nat.le_of_not_lt fun hlt => h (hiff.mp hlt)) w.isLt⟩

public theorem otfs_bv64_sub1_toNat {p : BitVec 64} (hp : 1 ≤ p.toNat) :
    (p - (1 : BitVec 64)).toNat = p.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1 : BitVec 64).toNat ≤ p.toNat from hp))
public theorem otfs_bv64_sub2_toNat {p : BitVec 64} (hp : 2 ≤ p.toNat) :
    (p - (2 : BitVec 64)).toNat = p.toNat - 2 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (2 : BitVec 64).toNat ≤ p.toNat from hp))
public theorem otfs_bv64_zext_shl1 {l : BitVec 32} (hl : 2 * l.toNat < 2 ^ 64) :
    (l.setWidth 64 <<< (1 : BitVec 64)).toNat = 2 * l.toNat := by
  rw [show l.setWidth 64 <<< (1 : BitVec 64) = l.setWidth 64 <<< (1 : Nat) from rfl,
    BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt hl]
public theorem otfs_bv64_zext_shl1_add1 {l : BitVec 32} (hl : 2 * l.toNat + 1 < 2 ^ 64) :
    (l.setWidth 64 <<< (1 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * l.toNat + 1 := by
  rw [BitVec.toNat_add, otfs_bv64_zext_shl1 (Nat.lt_trans (Nat.lt_succ_self _) hl),
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hl]
public theorem otfs_bv_idx3_64 (cref : BitVec 32) (k : Nat) (hbd : cref.toNat + 3 + k < 2 ^ 64)
    (hk : k < 2 ^ 32) : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 k).setWidth 64).toNat =
    cref.toNat + 3 + k := by
  rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
    bv32_ofNat_toNat hk, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ k) hbd), Nat.mod_eq_of_lt hbd]

public theorem otfs_glue_tighten_bits (hdr0 : BitVec 32) (nsz : Nat) (h3 : 3 ≤ nsz)
    (hle : nsz ≤ (hdr0 &&& phGlueMask).toNat) :
    let g := (hdr0 &&& ~~~phGlueMask) ||| (BitVec.ofNat 32 nsz - 1#32)
    (g &&& phGarb) = (hdr0 &&& phGarb) ∧ (g &&& phShrk) = (hdr0 &&& phShrk) := by
  have hnsz19 := Nat.lt_of_le_of_lt hle (bv32_and_glue19_lt hdr0)
  have h1 : 1 ≤ nsz := Nat.le_trans (d_true rfl) h3
  have hn := bv32_ofNat_toNat (n := nsz) (Nat.lt_trans hnsz19 (d_true rfl))
  refine bv32_setGlue_bits hdr0 (BitVec.ofNat 32 nsz - 1#32) ?_
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hn.symm ▸ h1)), hn,
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.lt_trans (Nat.sub_lt h1 (d_true rfl)) hnsz19

public theorem otfsLargeHdrPres_refl (h : FullHdr) : OtfsLargeHdrPres h h :=
  ⟨⟨DeduceHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
public theorem otfsLargeHdrPres_trans {h1 h2 h3 : FullHdr}
    (h12 : OtfsLargeHdrPres h1 h2) (h23 : OtfsLargeHdrPres h2 h3) : OtfsLargeHdrPres h1 h3 :=
  ⟨⟨h12.toDeduceHdrFrame.trans h23.toDeduceHdrFrame, h23.tmp_cnt.trans h12.tmp_cnt,
    h23.tmp_len.trans h12.tmp_len, h23.min_clr_len.trans h12.min_clr_len,
    h23.ant_sz.trans h12.ant_sz, h23.res_sz.trans h12.res_sz⟩,
   h23.num_irred.trans h12.num_irred, h23.num_redundant.trans h12.num_redundant,
   h23.num_binary.trans h12.num_binary,
   h23.arena_garbage.trans h12.arena_garbage, h23.confl_ref.trans h12.confl_ref,
   h23.confl_type.trans h12.confl_type, h23.confl_lit0.trans h12.confl_lit0,
   h23.confl_lit1.trans h12.confl_lit1⟩

public theorem otfsLargeHdr_set_oom (h : FullHdr) (x : BitVec 64) :
    OtfsLargeHdrPres h (h.set_oom x) := by
  cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
public theorem otfsLargeHdr_set_wlen_wusable (h : FullHdr) (wl wu : BitVec 64) :
    OtfsLargeHdrPres h ((h.set_wlen wl).set_wusable wu) := by
  cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
public theorem otfsLargeHdr_set_wusable (h : FullHdr) (wu : BitVec 64) :
    OtfsLargeHdrPres h (h.set_wusable wu) := by
  cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
public theorem otfsLargeHdr_set_otfs_cnt (h : FullHdr) (x : BitVec 64) :
    OtfsLargeHdrPres h (h.set_otfs_cnt x) := by
  cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem otfs_hmv {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars p.cfg
public theorem otfs_hac {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.arena_cap = h.arena_cap :=
  congrArg FullHdrCfg.arena_cap p.cfg
public theorem otfs_hwc {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.wcap = h.wcap :=
  congrArg FullHdrCfg.wcap p.cfg
public theorem otfs_har {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.arena = h.arena :=
  congrArg FullHdrCfg.arena p.cfg
public theorem otfs_hlv {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.level = h.level :=
  congrArg FullHdrCfg.level p.cfg
public theorem otfs_hcv {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.cur_vars = h.cur_vars :=
  congrArg DeduceStaticHdr.cur_vars p.static
public theorem otfs_hal {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.arena_len = h.arena_len :=
  congrArg DeduceStaticHdr.arena_len p.static
public theorem otfs_hte {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.trail_end = h.trail_end :=
  congrArg DeduceStaticHdr.trail_end p.static
public theorem otfs_hcl {h h' : FullHdr} (p : OtfsLargeHdrPres h h') : h'.cur_level = h.cur_level :=
  congrArg DeduceStaticHdr.cur_level p.static

public theorem otfsLargeOk_with {h h' : FullHdr} {vs vs' : ArrVals}
    (hok : OtfsLargeOk h vs) (hpr : OtfsLargeHdrPres h h') (hwl : h'.wlen.toNat ≤ h'.wcap.toNat)
    (har : vs'.arena.length = h'.arena_cap.toNat) (hlv : vs'.level.length = h'.max_vars.toNat)
    (hfl : vs'.flags.length = h'.max_vars.toNat)
    (hwv : vs'.watch_vec.length = 4 * h'.max_vars.toNat)
    (hws : vs'.watch_stk.length = h'.wcap.toNat) (hwso : vs'.wsort.length = 2 * h'.max_vars.toNat)
    (hgu : vs'.glue_used.length = 64 := by exact hok.glue_used_len) :
    OtfsLargeOk h' vs' :=
  have hmv := otfs_hmv hpr; have hac := otfs_hac hpr; have hwc := otfs_hwc hpr
  have hcv := otfs_hcv hpr; have hal := otfs_hal hpr; have hte := otfs_hte hpr
  { max_vars_lt := hmv ▸ hok.max_vars_lt, arena_cap_lt := hac ▸ hok.arena_cap_lt
    cur_vars_le := hcv.symm ▸ hmv.symm ▸ hok.cur_vars_le
    arena_len_le := hal.symm ▸ hac.symm ▸ hok.arena_len_le
    trail_end_le := hte.symm ▸ hcv.symm ▸ hok.trail_end_le
    arena_len_arr := har, wcap_lt := hwc ▸ hok.wcap_lt, wlen_le := hwl, level_len := hlv
    watch_vec_len := hwv, watch_stk_len := hws, wsort_len := hwso, flags_len := hfl,
    glue_used_len := hgu }

/-! ## 2. `DeduceCutCoreInvW` Frame, Early-Return & OOM Helpers -/

public theorem otfs_reason_upd {F_cur : List (List Nat)} {h h' : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} (hcv : h'.cur_vars = h.cur_vars)
    (hrefs : arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena) (idx : Nat)
    (hcl : let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ∈ arenaClauseRefs h vs.arena →
      arenaClauseGarb vs.arena rsn.toNat = false → arenaClauseGarb ar' rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar' rsn.toNat, q ∈ arenaClauseLits vs.arena rsn.toNat)
    (hr : let p := (vs.trail[idx]?.getD 0#32).toNat
      let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → if (rsn &&& pwBinFlag) ≠ 0#32 then let ot := (rsn &&& pwLitMask).toNat
        ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        ((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8 ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
      else rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat, q = p ∨
          (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
          ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat) :
    let p := (vs.trail[idx]?.getD 0#32).toNat; let rsn := vs.reason[p / 2]?.getD 0xFFFFFFFF#32
    rsn ≠ 0xFFFFFFFF#32 → if (rsn &&& pwBinFlag) ≠ 0#32 then let ot := (rsn &&& pwLitMask).toNat
      ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
      ((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat)
    else rsn.toNat ∈ arenaClauseRefs h' ar' ∧ arenaClauseGarb ar' rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits ar' rsn.toNat, q = p ∨
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[p / 2]?.getD 0#32).toNat := by
  dsimp only; intro hne; have hr' := hr hne; dsimp only at hr' ⊢
  by_cases h1 :
      (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32
  · rw [ite_eq_left h1] at hr' ⊢; rw [hcv]; exact hr'
  · rw [ite_eq_right h1] at hr' ⊢
    obtain ⟨hm, hgb, hqs⟩ := hr'
    obtain ⟨hgb', hsub⟩ := hcl hne (Classical.not_not.mp h1) hm hgb
    exact ⟨hrefs ▸ hm, hgb', fun q hq => hqs q (hsub q hq)⟩

public theorem deduceCutCoreInvW_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hdm : h'.dense_mode = h.dense_mode) (hinc : h'.inconsistent = h.inconsistent)
    {wv ws wso : List (BitVec 32)} (hmw : SparseWatchesInv F_cur h' vs.arena wv ws) :
    DeduceCutCoreInvW F0 F_cur cut h'
      { vs with watch_vec := wv, watch_stk := ws, wsort := wso } := by
  have har_refs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  have har_inv : ArenaClausesInv F_cur h' vs.arena :=
    { len_ok := hal ▸ hw.arena.len_ok
      refs_wf := fun r hr => hal ▸ hw.arena.refs_wf r (har_refs ▸ hr)
      shrk_term := fun r hr hsh => hal ▸ hw.arena.shrk_term r (har_refs ▸ hr) hsh
      lits_lt := fun r hr hng => hcv ▸ hw.arena.lits_lt r (har_refs ▸ hr) hng
      entails := fun r hr hng => hw.arena.entails r (har_refs ▸ hr) hng }
  have hru := fun idx => otfs_reason_upd (F_cur := F_cur) (h := h) (h' := h') (vs := vs)
    (ar' := vs.arena) hcv har_refs idx fun _ _ _ hgb => ⟨hgb, fun _ hq => hq⟩
  exact {
      ext_sound := hcv ▸ hw.ext_sound, dense_zero := hdm ▸ hw.dense_zero
      inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
      arena := har_inv, arena_nodup := fun r hr => hw.arena_nodup r (har_refs ▸ hr), watches := hmw
      cur_level_le := hcl ▸ hte ▸ hw.cur_level_le, cut_le := hte ▸ hw.cut_le
      trail_lits_lt := fun i hi => hcv ▸ hw.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
      vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hw.vals_neg_iff l (hcv ▸ hl)
      trail_vals_true := fun i hi => hw.trail_vals_true i (hte ▸ hi)
      vals_pos_on_trail := fun l hl hpos hpl => hte ▸ hw.vals_pos_on_trail l (hcv ▸ hl) hpos hpl
      vals_lvl_le := fun l hl hv => hcl ▸ hw.vals_lvl_le l (hcv ▸ hl) hv
      dec_earliest := fun i j hi hj => hw.dec_earliest i j (hte ▸ hi) (hte ▸ hj)
      levels_inhabited := fun L h1 hle => hte ▸ hw.levels_inhabited L h1 (hcl ▸ hle)
      vals_level0_sound := fun l hl h0 hl0 => hw.vals_level0_sound l (hcv ▸ hl) h0 hl0
      trail_pos_inv := fun i hi => hw.trail_pos_inv i (hte ▸ hi)
      vals_level0_rsn_none := fun l hl h0 hl0 => hw.vals_level0_rsn_none l (hcv ▸ hl) h0 hl0
      frame_trail_lt := fun L hL => hte ▸ hw.frame_trail_lt L (hcl ▸ hL)
      frame_trail_mono := fun L1 L2 h12 hL2 => hw.frame_trail_mono L1 L2 h12 (hcl ▸ hL2)
      frame_trail_before_lt := fun L h1 hL => hw.frame_trail_before_lt L h1 (hcl ▸ hL)
      reason_inv_below := fun idx hi hlt => hru idx (hw.reason_inv_below idx (hte ▸ hi) (hcl ▸ hlt))
      reason_lit_mem_below := fun idx hi hlt => hw.reason_lit_mem_below idx (hte ▸ hi) (hcl ▸ hlt)
      reason_inv_cut := fun idx hi => hru idx (hw.reason_inv_cut idx hi)
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem otfs_cutCore_watches {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} {wv' ws' wso' : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hpr : OtfsLargeHdrPres h h')
    (hmw : SparseWatchesInv F_cur h' vs.arena wv' ws') : DeduceCutCoreInvW F0 F_cur cut h'
      { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } :=
  let hs := hpr.static; deduceCutCoreInvW_with_watches hw (congrArg DeduceStaticHdr.cur_vars hs)
    (congrArg DeduceStaticHdr.arena_len hs) (congrArg DeduceStaticHdr.trail_end hs)
    (congrArg DeduceStaticHdr.cur_level hs) (congrArg DeduceStaticHdr.dense_mode hs)
    (congrArg DeduceStaticHdr.inconsistent hs) (wso := wso') hmw

public theorem deduceCutCoreInvW_with_flags {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (fl' : List (BitVec 32)) : DeduceCutCoreInvW F0 F_cur cut h { vs with flags := fl' } :=
  ⟨{ hw.toDeduceOtfsCoreInvW with
      arena := { hw.arena with len_ok := hw.arena.len_ok }, watches := hw.watches },
    hw.cut_le, hw.reason_inv_cut, hw.reason_lit_mem_cut⟩

public abbrev OtfsPostH (F0 : CNF Nat) (F_cur : List (List Nat)) (idx_u : Nat) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (cref : BitVec 32) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (fl' ar' wv' ws' wso' : List (BitVec 32)) (m' : Mem 64), let vs' :=
      { vs with flags := fl', arena := ar', watch_vec := wv', watch_stk := ws', wsort := wso' }
    OtfsLargeHdrPres h h' → OtfsLargeOk h' vs' → DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
    (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
    arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena →
    (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r) →
    (ok = true → cref.toNat ∈ arenaClauseRefs h' ar' ∧ arenaClauseGarb ar' cref.toNat = false ∧
      ∀ l ∈ arenaClauseLits ar' cref.toNat, vs'.values[l]?.getD 0#8 = 0xFF#8 ∧
        ((vs'.level[l / 2]?.getD 0#32).toNat = h'.cur_level.toNat →
          ∃ m < idx_u, (vs'.trail[m]?.getD 0#32).toNat = l ^^^ 1)) →
    (Eq (h'.At hp) ⋆ ArrSet h' otfsLargeArrs vs' ⋆ R) m' → Q (ok, ()) m'

public theorem otfs_ret_false_id {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {cref : BitVec 32}
    {Q : Post [.bool]} {m : Mem 64} (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu : idx_u < cut)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m)
    (hPost : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) : Q (false, ()) m :=
  hPost false h vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort m (otfsLargeHdrPres_refl h) hok
    (deduceCutCoreInvW_shrink_cut hw (Nat.le_of_lt hiu)) id rfl (fun _ _ _ => rfl) (by cases ·) hm

public theorem otfs_oom_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {cref : BitVec 32}
    {wv1 ws1 wso1 : List (BitVec 32)} {Q : Post [.bool]} {m : Mem 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu : idx_u < cut)
    (hpr1 : OtfsLargeHdrPres h h1) (hwl1 : h1.wlen.toNat ≤ h1.wcap.toNat)
    (hwv1 : wv1.length = 4 * h.max_vars.toNat) (hws1 : ws1.length = h.wcap.toNat)
    (hwso1 : wso1.length = 2 * h.max_vars.toNat) (hmw1 : SparseWatchesInv F_cur h1 vs.arena wv1 ws1)
    (hlp1 : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 h1 { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })
    (hm : (Eq ((h1.set_oom 1#64).At hp) ⋆ ArrSet (h1.set_oom 1#64) otfsLargeArrs
      { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 } ⋆ R) m)
    (hPost : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) : Q (false, ()) m := by
  let h' := h1.set_oom 1#64; have hpr := otfsLargeHdrPres_trans hpr1 (otfsLargeHdr_set_oom h1 1#64)
  have hmv := otfs_hmv hpr; have hwc := otfs_hwc hpr; have hac := otfs_hac hpr
  have hcv := otfs_hcv hpr; have hal := otfs_hal hpr
  have hwc1 := otfs_hwc hpr1; have hcv1 := otfs_hcv hpr1; have hal1 := otfs_hal hpr1
  have h1_eqs : h'.wlen = h1.wlen ∧ h'.oom = 1#64 ∧ h'.cur_vars = h1.cur_vars ∧
      h'.arena_len = h1.arena_len ∧ h'.dense_mode = h1.dense_mode := by
    cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmw' : SparseWatchesInv F_cur h' vs.arena wv1 ws1 := {
      bounds := fun l hl => h1_eqs.1 ▸ hmw1.bounds l (hcv1 ▸ hcv ▸ hl)
      pos_off := fun l hl => hmw1.pos_off l (hcv1 ▸ hcv ▸ hl)
      disjoint := fun l1 l2 a1 a2 => hmw1.disjoint l1 l2 (hcv1 ▸ hcv ▸ a1) (hcv1 ▸ hcv ▸ a2)
      no_sentinel := fun l hl => hmw1.no_sentinel l (hcv1 ▸ hcv ▸ hl)
      slices := fun l hl => sparseWatchSliceOk_mono (by rw [hcv, ← hcv1]; exact Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal, ← hal1])
        (fun _ _ _ => rfl) (hmw1.slices l (hcv1 ▸ hcv ▸ hl))
      srch_ok := by unfold arenaClauseRefs; rw [hal, ← hal1]; exact hmw1.srch_ok
      large_pairs_ok := fun l hl => let hp0 := hmw1.large_pairs_ok l (hcv1 ▸ hcv ▸ hl)
        ⟨hp0.1, fun pr hmem => ⟨by rw [hcv, ← hcv1]; exact (hp0.2 pr hmem).1,
          by unfold arenaClauseRefs; rw [hal, ← hal1]; exact (hp0.2 pr hmem).2.1,
          fun ho => absurd (h1_eqs.2.1 ▸ ho) (d_true rfl)⟩⟩ }
  exact hPost false h' vs.flags vs.arena wv1 ws1 wso1 m hpr
    (otfsLargeOk_with hok hpr (h1_eqs.1 ▸ hwc ▸ hwc1 ▸ hwl1) (hac ▸ hok.arena_len_arr)
      (hmv ▸ hok.level_len) (hmv ▸ hok.flags_len) (hmv ▸ hwv1) (hwc ▸ hws1) (hmv ▸ hwso1))
    (deduceCutCoreInvW_shrink_cut (otfs_cutCore_watches hw hpr hmw') (Nat.le_of_lt hiu))
    (fun hlp => SparseWatchLargePairs0.congr h1_eqs.2.2.1 h1_eqs.2.2.2.1 h1_eqs.2.2.2.2
      rfl rfl rfl (hlp1 hlp))
    (by unfold arenaClauseRefs; rw [hal]) (fun _ _ _ => rfl) (fun h => by cases h) hm

public theorem otfs_lits_all_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32} (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (href : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false) :
    let old_sz := arenaClauseSize vs.arena cref.toNat
    cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat ∧ ∀ j < old_sz,
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vs.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
  have hwf := hw.arena.refs_wf cref.toNat href
  have hbd_cap := Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hok.arena_len_le)
  have hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    hok.arena_len_arr.symm ▸ hbd_cap
  refine ⟨hbd_cap, fun j hj => ?_⟩
  have hlt := hw.arena.lits_lt cref.toNat href hng _ (arenaClauseLits_getElem hbd hj ▸
    List.getElem_mem (by rw [arenaClauseLits_length hbd]; exact hj))
  rw [List.getElem?_eq_getElem (add_lt_of_add_le hj hbd), Option.getD_some]
  exact ⟨hlt, lit_ne_sent_of_lt hlt hok.cur_vars_le hok.max_vars_lt⟩

/-! ## 3. Active-Literal Count, Swap & In-Place Shrink Helpers -/

public def otfsActCnt (lvl arena : List (BitVec 32)) (cref j : Nat) : Nat :=
  ((List.range j).drop 2).countP fun q =>
    decide (0 < (lvl[(arena[cref + 3 + q]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
public theorem otfsActCnt_le (lvl arena : List (BitVec 32)) (cref j : Nat) :
    otfsActCnt lvl arena cref j ≤ j - 2 :=
  Nat.le_trans List.countP_le_length
    (by rw [List.length_drop, List.length_range]; exact Nat.le_refl _)
public theorem otfsActCnt_succ {lvl arena : List (BitVec 32)} {cref j : Nat} (hj : 2 ≤ j) :
    otfsActCnt lvl arena cref (j + 1) = otfsActCnt lvl arena cref j +
      if 0 < (lvl[(arena[cref + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat then 1 else 0 := by
  unfold otfsActCnt
  rw [List.range_succ, List.drop_append_of_le_length (List.length_range.symm ▸ hj),
    List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
  simp only [decide_eq_true_eq]
public theorem otfsActCnt_mono {lvl arena : List (BitVec 32)} {cref : Nat} :
    ∀ {i j : Nat}, 2 ≤ i → i ≤ j → otfsActCnt lvl arena cref i ≤ otfsActCnt lvl arena cref j := by
  intro i j hi hij; induction hij with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
      rw [otfsActCnt_succ (Nat.le_trans hi hm)]; exact Nat.le_trans ih (Nat.le_add_right _ _)
public theorem otfsActCnt_two (lvl arena : List (BitVec 32)) (cref : Nat) :
    otfsActCnt lvl arena cref 2 = 0 := by
  unfold otfsActCnt
  rw [List.drop_eq_nil_of_le (List.length_range.symm ▸ Nat.le_refl 2), List.countP_nil]

private theorem otfs_cref_reason_cut {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {h : FullHdr} {vs : ArrVals} {cref uip : BitVec 32} (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu_cut : idx_u < cut)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena) :
    cref ≠ 0xFFFFFFFF#32 ∧
    ∀ q ∈ arenaClauseLits vs.arena cref.toNat, q = uip.toNat ∨
      (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
      ∃ m < idx_u, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs.level[uip.toNat / 2]?.getD 0#32).toNat := by
  have hcr_bd :=
    cref_lt_hi31 (hw.arena.refs_wf cref.toNat hcref).1 hok.arena_len_le hok.arena_cap_lt
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := bv32_ne_sent_of_lt (Nat.lt_trans hcr_bd (d_true rfl))
  have hcr_nb : ¬ ((cref &&& pwBinFlag) ≠ 0#32) :=
    Classical.not_not.mpr ((bv32_lt_highbit_iff cref).mp (Nat.lt_trans hcr_bd (d_true rfl)))
  have hrs := hw.reason_inv_cut idx_u hiu_cut; dsimp only at hrs; rw [ht_u, hr_u] at hrs
  have hrs' := hrs hcr_ne; rw [ite_eq_right hcr_nb] at hrs'; exact ⟨hcr_ne, hrs'.2.2⟩

public theorem otfs_nonactive_on_trail {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {h : FullHdr} {vs : ArrVals} {cref uip : BitVec 32} (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu_cut : idx_u < cut)
    (hiu_te : idx_u < h.trail_end.toNat) (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena) : ∀ idx < h.trail_end.toNat, (idx < idx_u ∨
        (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat) →
      let v := (vs.trail[idx]?.getD 0#32).toNat / 2; let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref.toNat := by
  have hcr := (otfs_cref_reason_cut hok hw hiu_cut ht_u hr_u hcref).2
  intro idx hi hcond v rsn hne hlg heq
  have hp_mem : (vs.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
    hcond.elim (fun hlt_u => hw.reason_lit_mem_cut idx (Nat.lt_trans hlt_u hiu_cut) hne hlg)
      (fun hlt_lvl => hw.reason_lit_mem_below idx hi hlt_lvl hne hlg)
  rw [heq] at hp_mem; rcases hcr _ hp_mem with hpu | ⟨_, hff⟩ | ⟨m, hm, hmeq, _⟩
  · have hne_u : idx ≠ idx_u := hcond.elim Nat.ne_of_lt fun hlt_lvl h0 => by
      subst h0; rw [ht_u] at hlt_lvl; exact Nat.ne_of_lt hlt_lvl hlev_u
    exact hne_u (hw.trail_vars_nodup idx idx_u hi hiu_te (by rw [ht_u, hpu]))
  · rw [hw.trail_vals_true idx hi] at hff; cases hff
  · have hidx_m := hw.trail_vars_nodup idx m hi (Nat.lt_trans hm hiu_te)
      (by rw [hmeq, nat_xor1_div2]); subst hidx_m
    have htb := congrArg (fun n => n.testBit 0) hmeq
    rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl] at htb
    cases hb : (vs.trail[idx]?.getD 0#32).toNat.testBit 0 <;> simp [hb] at htb

public theorem arenaScanRefs_mem_ge_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel x, x ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) → pos ≤ x := by
  intro pos fuel; induction fuel generalizing pos with
  | zero => intro _ hx _; exact False.elim (List.not_mem_nil hx)
  | succ f ih =>
      intro x hx hstep; unfold arenaScanRefs at hx; by_cases hpos : pos + 3 ≤ alen
      · rw [ite_eq_left hpos, List.mem_cons] at hx; rcases hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (le_of_add_le (hstep pos (by
              unfold arenaScanRefs; rw [ite_eq_left hpos]; exact List.mem_cons_self)))
            (ih _ x hx fun q hq => hstep q (by
              unfold arenaScanRefs; rw [ite_eq_left hpos]; exact List.mem_cons_of_mem _ hq))
      · rw [ite_eq_right hpos] at hx; exact False.elim (List.not_mem_nil hx)

public theorem arenaScanRefs_disjoint_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel r1 r2, r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) → r1 ≠ r2 →
      (r1 < r2 ∧ arenaNextOff ar alen r1 ≤ r2) ∨ (r2 < r1 ∧ arenaNextOff ar alen r2 ≤ r1) := by
  intro pos fuel; induction fuel generalizing pos with
  | zero => intro _ _ hr1 _ _ _; exact False.elim (List.not_mem_nil hr1)
  | succ f ih =>
      intro r1 r2 hr1 hr2 hstep hne; unfold arenaScanRefs at hr1 hr2; by_cases hpos : pos + 3 ≤ alen
      · have hp_step := hstep pos
          (by unfold arenaScanRefs; rw [ite_eq_left hpos]; exact List.mem_cons_self)
        have hsub : ∀ q ∈ arenaScanRefs ar alen (arenaNextOff ar alen pos) f,
            q + 3 ≤ arenaNextOff ar alen q := fun q hq => hstep q
          (by unfold arenaScanRefs; rw [ite_eq_left hpos]; exact List.mem_cons_of_mem _ hq)
        rw [ite_eq_left hpos, List.mem_cons] at hr1 hr2
        rcases hr1 with rfl | hr1 <;> rcases hr2 with rfl | hr2
        · exact absurd rfl hne
        · have h2 := arenaScanRefs_mem_ge_otfs _ f r2 hr2 hsub
          exact Or.inl ⟨Nat.lt_of_lt_of_le wf_r_lt_r3 (Nat.le_trans hp_step h2), h2⟩
        · have h1 := arenaScanRefs_mem_ge_otfs _ f r1 hr1 hsub
          exact Or.inr ⟨Nat.lt_of_lt_of_le wf_r_lt_r3 (Nat.le_trans hp_step h1), h1⟩
        · exact ih _ r1 r2 hr1 hr2 hsub hne
      · rw [ite_eq_right hpos] at hr1; exact False.elim (List.not_mem_nil hr1)

public theorem arenaSkipShrk_hits_sentinel_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p < fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧
        ar[t0]? = some 0xFFFFFFFF#32 := by
  intro p fuel; induction fuel generalizing p with
  | zero => intro _ _ _ _ hfl; exact False.elim (Nat.not_lt_zero _ hfl)
  | succ f ih =>
      intro t hpt ht hsent hfl; unfold arenaSkipShrk; rw [ite_eq_left (Nat.lt_of_le_of_lt hpt ht)]
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne]
        have hlt : p < t := Nat.lt_of_le_of_ne hpt fun h => by
          subst h; rw [hsent, Option.getD_some] at hne; exact hne rfl
        obtain ⟨t0, h1, h2, h3, h4⟩ := ih hlt ht hsent (sub_lt_of_succ_le_sub hlt hfl)
        exact ⟨t0, Nat.le_trans (Nat.le_succ p) h1, h2, h3, h4⟩
      · rw [ite_eq_right hne]; refine ⟨p, Nat.le_refl _, hpt, rfl, ?_⟩
        cases hget : ar[p]? with
        | none =>
            rw [List.getElem?_eq_none (Nat.le_trans (List.getElem?_eq_none_iff.mp hget) hpt)]
              at hsent; cases hsent
        | some v => rw [hget, Option.getD_some] at hne; rw [Classical.not_not.mp hne]

public theorem arenaNextOff_hits_sentinel_otfs {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (_hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧ arenaNextOff ar alen r = t0 + 1 ∧
      ar[t0]? = some 0xFFFFFFFF#32 := by
  unfold arenaNextOff; rw [ite_eq_right (Nat.not_lt_of_ge hr3)]; dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans ht1 (Nat.le_of_lt ht2))), ite_eq_left _hshrk]
  exact arenaSkipShrk_hits_sentinel_otfs ht1 ht2 hsent (Nat.sub_lt_sub_right ht1 ht2)

public theorem arenaSkipShrk_congr_range {ar ar' : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, (∀ q, p ≤ q → q < p + fuel → ar'[q]? = ar[q]?) →
      arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel := by
  intro p fuel; induction fuel generalizing p with
  | zero => intro _; rfl
  | succ f ih =>
      intro h; unfold arenaSkipShrk; by_cases hplt : p < alen
      · rw [ite_eq_left hplt, ite_eq_left hplt,
          h p (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos f))]
        by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
        · rw [ite_eq_left hne, ite_eq_left hne]
          exact ih fun q h1 h2 =>
            h q (Nat.le_trans (Nat.le_succ p) h1) (Nat.add_right_comm p 1 f ▸ h2)
        · rw [ite_eq_right hne, ite_eq_right hne]
      · rw [ite_eq_right hplt, ite_eq_right hplt]

public theorem arenaSkipShrk_congr_upto {ar ar' : List (BitVec 32)} {alen t0 : Nat}
    (hsent : ar[t0]? = some 0xFFFFFFFF#32) : ∀ {p fuel : Nat}, p ≤ t0 → p + fuel = alen →
    t0 < alen → (∀ q, p ≤ q → q ≤ t0 → ar'[q]? = ar[q]?) →
    arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel := by
  intro p fuel; induction fuel generalizing p with
  | zero => intro hp hfl ht _; exact False.elim (Nat.not_lt_of_ge (hfl ▸ hp) ht)
  | succ f ih =>
      intro hp hfl ht h; unfold arenaSkipShrk; have hplt := Nat.lt_of_le_of_lt hp ht
      rw [ite_eq_left hplt, ite_eq_left hplt, h p (Nat.le_refl _) hp]
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne, ite_eq_left hne]
        have hlt := Nat.lt_of_le_of_ne hp fun hpt => by
          subst hpt; rw [hsent, Option.getD_some] at hne; exact hne rfl
        exact ih hlt (Nat.add_right_comm p 1 f ▸ hfl) ht
          fun q h1 => h q (Nat.le_trans (Nat.le_succ p) h1)
      · rw [ite_eq_right hne, ite_eq_right hne]

public theorem otfs_cutCore_arena_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {cut cut' : Nat}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcut : cut' ≤ cut) (hrefs : arenaClauseRefs h ar' = arenaClauseRefs h vs.arena)
    (har_inv : ArenaClausesInv F_cur h ar') (har_nd : ArenaVarsNodup h ar')
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs h ar') ar')
    (hpair' : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs h ar') ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hgb_rsn : ∀ idx < h.trail_end.toNat,
      (idx < cut' ∨ (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena → arenaClauseGarb vs.arena rsn.toNat = false →
      arenaClauseGarb ar' rsn.toNat = false ∧
      ∀ q, q ∈ arenaClauseLits ar' rsn.toNat ↔ q ∈ arenaClauseLits vs.arena rsn.toNat) :
    DeduceCutCoreInvW F0 F_cur cut' h { vs with arena := ar' } := by
  have hwat' : SparseWatchesInv F_cur h ar' vs.watch_vec vs.watch_stk :=
    { hw.watches with
      slices := fun l hl => sparseWatchSliceOk_mono (Nat.le_refl _) (fun r hr => hrefs ▸ hr)
        (fun _ _ _ => rfl) (hw.watches.slices l hl)
      srch_ok := hsrch', large_pairs_ok := hpair' }
  have hru := fun idx hi hc => otfs_reason_upd (F_cur := F_cur) (h := h) (h' := h)
    (vs := vs) (ar' := ar') rfl hrefs idx fun hne hbin hm hgb =>
    let hg := hgb_rsn idx hi hc hne hbin hm hgb; ⟨hg.1, fun q hq => (hg.2 q).mp hq⟩
  refine ⟨{ hw.toDeduceOtfsCoreInvW with
      arena := har_inv, arena_nodup := har_nd, watches := hwat'
      reason_inv_below := fun idx hi hlt => hru idx hi (Or.inr hlt) (hw.reason_inv_below idx hi hlt)
      reason_lit_mem_below := fun idx hi hlt hne hlg => by
        have hr := hw.reason_inv_below idx hi hlt hne; dsimp only at hr
        rw [ite_eq_right (Classical.not_not.mpr hlg)] at hr
        rw [(hgb_rsn idx hi (Or.inr hlt) hne hlg hr.1 hr.2.1).2 _]
        exact hw.reason_lit_mem_below idx hi hlt hne hlg },
    Nat.le_trans hcut hw.cut_le, fun idx hi => hru idx
      (Nat.lt_of_lt_of_le hi (Nat.le_trans hcut hw.cut_le)) (Or.inl hi)
      (hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hi hcut)), fun idx hi hne hlg => by
      have hr := hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hi hcut) hne; dsimp only at hr
      rw [ite_eq_right (Classical.not_not.mpr hlg)] at hr
      rw [(hgb_rsn idx (Nat.lt_of_lt_of_le hi (Nat.le_trans hcut hw.cut_le)) (Or.inl hi)
        hne hlg hr.1 hr.2.1).2 _]
      exact hw.reason_lit_mem_cut idx (Nat.lt_of_lt_of_le hi hcut) hne hlg⟩

public theorem list_swap_perm {α : Type _} [DecidableEq α] {L0 : List α} {i j : Nat}
    {w1 w2 : α} (hi : i < L0.length) (hj : j < L0.length) (hgi : L0[i]? = some w1)
    (hgj : L0[j]? = some w2) : ((L0.set i w2).set j w1).Perm L0 :=
  Lib.SortKit.list_swap_perm_of_getElem? hi hj hgi hgj

private theorem otfs_arena_upd_other_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut cut' : Nat} {h : FullHdr} {vs : ArrVals} {cref : Nat} {ar' : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hoom : h.oom ≠ 0#64) (hcut : cut' ≤ cut)
    (hal_arr : h.arena_len.toNat ≤ vs.arena.length) (hlen' : ar'.length = vs.arena.length)
    (href : cref ∈ arenaClauseRefs h vs.arena)
    (hout_r : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref → ∀ q, r ≤ q →
      q < arenaNextOff vs.arena h.arena_len.toNat r → ar'[q]? = vs.arena[q]?)
    (hnext_c :
      arenaNextOff ar' h.arena_len.toNat cref = arenaNextOff vs.arena h.arena_len.toNat cref)
    (hwf_c : cref + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar' cref ∧
      cref + 3 + arenaClauseSize ar' cref ≤ arenaNextOff ar' h.arena_len.toNat cref ∧
      arenaNextOff ar' h.arena_len.toNat cref ≤ h.arena_len.toNat ∧
      (arenaNextOff ar' h.arena_len.toNat cref = h.arena_len.toNat ∨
        arenaNextOff ar' h.arena_len.toNat cref + 3 ≤ h.arena_len.toNat))
    (hshrk_c : (arenaHdr ar' cref &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, cref + 3 + arenaClauseSize ar' cref ≤ t ∧ t < h.arena_len.toNat ∧
        ar'[t]? = some 0xFFFFFFFF#32)
    (hlits_c : arenaClauseGarb ar' cref = false →
      ∀ l ∈ arenaClauseLits ar' cref, l < 2 * h.cur_vars.toNat)
    (hent_c : arenaClauseGarb ar' cref = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar' cref)))
    (hnd_c : arenaClauseGarb ar' cref = false → ((arenaClauseLits ar' cref).map (· / 2)).Nodup)
    (hsrch_c : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (ar'[cref + 1]?.getD 0#32).toNat ∧
        (ar'[cref + 1]?.getD 0#32).toNat < arenaClauseSize ar' cref)
    (hrsn_c : ∀ idx < h.trail_end.toNat,
      (idx < cut' ∨ (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat = cref →
      arenaClauseGarb vs.arena cref = false →
      arenaClauseGarb ar' cref = false ∧
      ∀ q, q ∈ arenaClauseLits ar' cref ↔ q ∈ arenaClauseLits vs.arena cref) :
    DeduceCutCoreInvW F0 F_cur cut' h { vs with arena := ar' } ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
  have _ := href
  have hnext : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr; by_cases hrc : r = cref; · exact hrc ▸ hnext_c
    · have hr3 := le_of_add_le (hw.arena.refs_wf r hr).2.2.1
      exact arenaNextOff_congr_block
        (hout_r r hr hrc r (Nat.le_refl _) (Nat.lt_of_lt_of_le wf_r_lt_r3 hr3))
        (hout_r r hr hrc (r + 2) (Nat.le_add_right r 2) (Nat.lt_of_lt_of_le wf_r2_lt_r3 hr3))
        fun k hk1 hk2 => hout_r r hr hrc k
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ _)) hk1) hk2
  have hrefs_eq : arenaClauseRefs h ar' = arenaClauseRefs h vs.arena :=
    arenaScanRefs_congr 0 h.arena_len.toNat hnext
  have hother : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr hne => by
    have hwf_r := hw.arena.refs_wf r hr
    have hr_len := Nat.le_trans (Nat.le_trans hwf_r.2.2.1 hwf_r.2.2.2.1) hal_arr
    have ho : ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs.arena r → ar'[q]? = vs.arena[q]? :=
      fun q h1 h2 => hout_r r hr hne q h1 (Nat.lt_of_lt_of_le h2 hwf_r.2.2.1)
    have hsz : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize
      rw [ho (r + 2) (Nat.le_add_right r 2) (Nat.lt_of_lt_of_le wf_r2_lt_r3 (Nat.le_add_right _ _))]
    exact ⟨hsz, by
      unfold arenaClauseGarb arenaHdr
      rw [ho r (Nat.le_refl _) (Nat.lt_of_lt_of_le wf_r_lt_r3 (Nat.le_add_right _ _))],
      arenaClauseLits_congr hsz hr_len (hlen'.symm ▸ hr_len) fun k hk =>
        ho (r + 3 + k) (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ k))
          (Nat.add_lt_add_left hk (r + 3))⟩
  have har_inv : ArenaClausesInv F_cur h ar' := {
      len_ok := hw.arena.len_ok
      refs_wf := fun r hr => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref; · exact hrc ▸ hwf_c
        · rw [hnext r hr, (hother r hr hrc).1]; exact hw.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref; · exact hrc ▸ hshrk_c (hrc ▸ hsh)
        · have ho := hother r hr hrc; have hwf_r := hw.arena.refs_wf r hr
          have hr3 := le_of_add_le hwf_r.2.2.1
          have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
            unfold arenaHdr at hsh ⊢
            rwa [hout_r r hr hrc r (Nat.le_refl _) (Nat.lt_of_lt_of_le wf_r_lt_r3 hr3)] at hsh
          obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh0
          obtain ⟨t0, ht0_1, ht0_2, ht0_n, ht0_s⟩ :=
            arenaNextOff_hits_sentinel_otfs hwf_r.1 hsh0 ht1 ht2 hts
          exact ⟨t0, ho.1 ▸ ht0_1, Nat.lt_of_le_of_lt ht0_2 ht2,
            hout_r r hr hrc t0 (Nat.le_trans (Nat.le_trans (Nat.le_add_right r 3)
              (Nat.le_add_right _ _)) ht0_1) (ht0_n.symm ▸ Nat.lt_succ_self t0) ▸ ht0_s⟩
      lits_lt := fun r hr hng l hl => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref; · subst hrc; exact hlits_c hng l hl
        · have ho := hother r hr hrc; exact hw.arena.lits_lt r hr (ho.2.1 ▸ hng) l (ho.2.2 ▸ hl)
      entails := fun r hr hng => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref; · subst hrc; exact hent_c hng
        · have ho := hother r hr hrc; rw [ho.2.1] at hng; exact ho.2.2 ▸ hw.arena.entails r hr hng }
  have har_nd : ArenaVarsNodup h ar' := fun r hr hng => by
    rw [hrefs_eq] at hr; by_cases hrc : r = cref; · subst hrc; exact hnd_c hng
    · have ho := hother r hr hrc; rw [ho.2.1] at hng; rw [ho.2.2]; exact hw.arena_nodup r hr hng
  have hsrch_upd : arenaLargeSrchOk (arenaClauseRefs h ar') ar' := fun r hr hng => by
    rw [hrefs_eq] at hr; by_cases hrc : r = cref; · subst hrc; exact hsrch_c hng
    · have hr3 := le_of_add_le (hw.arena.refs_wf r hr).2.2.1
      have h0 := hout_r r hr hrc r (Nat.le_refl _) (Nat.lt_of_lt_of_le wf_r_lt_r3 hr3)
      have h1 := hout_r r hr hrc (r + 1) (Nat.le_add_right r 1) (Nat.lt_of_lt_of_le wf_r1_lt_r3 hr3)
      have h2 := hout_r r hr hrc (r + 2) (Nat.le_add_right r 2) (Nat.lt_of_lt_of_le wf_r2_lt_r3 hr3)
      have hs0 := hw.watches.srch_ok r hr (h0 ▸ hng); rwa [h1, h2]
  refine ⟨otfs_cutCore_arena_upd hw hcut hrefs_eq har_inv har_nd hsrch_upd
    (fun l hl => let hp := hw.watches.large_pairs_ok l hl
      ⟨hp.1, fun pr hm => ⟨(hp.2 pr hm).1, hrefs_eq ▸ (hp.2 pr hm).2.1, fun ho => absurd ho hoom⟩⟩)
    fun idx hi hcond hne hlg hm hgb => ?_, hrefs_eq, hother⟩
  by_cases hrc : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = cref
  · exact hrc.symm ▸ hrsn_c idx hi hcond hne hlg hrc (hrc ▸ hgb)
  · have ho := hother _ hm hrc; exact ⟨ho.2.1.trans hgb, fun q => ho.2.2 ▸ Iff.rfl⟩

public theorem otfs_swapCl_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h : FullHdr} {vs : ArrVals} {cref i j : Nat}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hoom : h.oom ≠ 0#64)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (href : cref ∈ arenaClauseRefs h vs.arena) (hi : i < arenaClauseSize vs.arena cref)
    (hj : j < arenaClauseSize vs.arena cref) :
    let w1 := vs.arena[cref + 3 + i]?.getD 0#32; let w2 := vs.arena[cref + 3 + j]?.getD 0#32
    let ar' := (vs.arena.set (cref + 3 + i) w2).set (cref + 3 + j) w1
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h vs' ∧ arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    arenaClauseSize ar' cref = arenaClauseSize vs.arena cref ∧
    arenaClauseGarb ar' cref = arenaClauseGarb vs.arena cref ∧
    (arenaClauseLits ar' cref).Perm (arenaClauseLits vs.arena cref) ∧
    ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
  intro w1 w2 ar' vs'; have hwf := hw.arena.refs_wf cref href
  have hcb_len := Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal
  have hpi := add_lt_of_add_le hi hcb_len; have hpj := add_lt_of_add_le hj hcb_len
  have hpi_n := add_lt_of_add_le hi hwf.2.2.1; have hpj_n := add_lt_of_add_le hj hwf.2.2.1
  have har_len' : ar'.length = vs.arena.length := List.length_set.trans List.length_set
  have houtside : ∀ p, (p ≠ cref + 3 + i ∧ p ≠ cref + 3 + j) → ar'[p]? = vs.arena[p]? :=
    fun p hp => by
      dsimp only [ar']
      rw [List.getElem?_set_ne (Ne.symm hp.2), List.getElem?_set_ne (Ne.symm hp.1)]
  have hne_lt3 : ∀ {p}, p < cref + 3 → p ≠ cref + 3 + i ∧ p ≠ cref + 3 + j := fun hp =>
    ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ i)),
     Nat.ne_of_lt (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ j))⟩
  have hne_ge_sz : ∀ {p}, cref + 3 + arenaClauseSize vs.arena cref ≤ p →
      p ≠ cref + 3 + i ∧ p ≠ cref + 3 + j := fun hp =>
    ⟨Nat.ne_of_gt (add_lt_of_add_le hi hp), Nat.ne_of_gt (add_lt_of_add_le hj hp)⟩
  have hout_r : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref → ∀ q, r ≤ q →
      q < arenaNextOff vs.arena h.arena_len.toNat r → ar'[q]? = vs.arena[q]? :=
    fun r hr hne q hq1 hq2 => houtside q <| by
      rcases arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat r cref hr href
        (fun q hq => le_of_add_le (hw.arena.refs_wf q hq).2.2.1) hne with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hq_c := Nat.lt_of_lt_of_le hq2 h2
        exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le hq_c (Nat.le_trans (Nat.le_add_right cref 3)
            (Nat.le_add_right _ i))), Nat.ne_of_lt (Nat.lt_of_lt_of_le hq_c
            (Nat.le_trans (Nat.le_add_right cref 3) (Nat.le_add_right _ j)))⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpi_n h2) hq1),
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpj_n h2) hq1)⟩
  have hnext_c := arenaNextOff_congr_block (ar1 := vs.arena) (ar2 := ar')
    (alen := h.arena_len.toNat) (houtside _ (hne_lt3 wf_r_lt_r3))
    (houtside _ (hne_lt3 wf_r2_lt_r3)) fun k hk1 _ => houtside _ (hne_ge_sz hk1)
  have hsz_c : arenaClauseSize ar' cref = arenaClauseSize vs.arena cref := by
    unfold arenaClauseSize; rw [houtside _ (hne_lt3 wf_r2_lt_r3)]
  have hgb_c : arenaClauseGarb ar' cref = arenaClauseGarb vs.arena cref := by
    unfold arenaClauseGarb arenaHdr; rw [houtside _ (hne_lt3 wf_r_lt_r3)]
  have hperm_c : (arenaClauseLits ar' cref).Perm (arenaClauseLits vs.arena cref) := by
    let s0 := (vs.arena.drop (cref + 3)).take (arenaClauseSize vs.arena cref)
    let s1 := (ar'.drop (cref + 3)).take (arenaClauseSize ar' cref)
    have hlen0 : s0.length = arenaClauseSize vs.arena cref := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hcb_len)]
    have hlen1 : s1.length = arenaClauseSize vs.arena cref := by
      rw [List.length_take, List.length_drop, hsz_c, har_len',
        Nat.min_eq_left (Nat.le_sub_of_add_le' hcb_len)]
    have hs1_eq : s1 = (s0.set i w2).set j w1 := by
      refine List.ext_getElem (by rw [hlen1, List.length_set, List.length_set, hlen0])
        fun k hk1 hk2 => ?_
      have hks : k < arenaClauseSize vs.arena cref := hlen1 ▸ hk1
      have hkp := add_lt_of_add_le hks hcb_len
      have hkp' : cref + 3 + k < ar'.length := har_len'.symm ▸ hkp
      rw [show s1[k]'hk1 = ar'[cref + 3 + k]'hkp' by
        simp only [s1, List.getElem_take, List.getElem_drop]]
      by_cases hkj : k = j
      · subst hkj
        have hl : ar'[cref + 3 + k]'hkp' = w1 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hkp']; dsimp only [ar']
          rw [List.getElem?_set_self (List.length_set.symm ▸ hkp)])
        exact hl.trans (Option.some.inj (by rw [← List.getElem?_eq_getElem hk2,
          List.getElem?_set_self (List.length_set.symm ▸ hlen0.symm ▸ hks)])).symm
      · by_cases hki : k = i
        · subst hki
          have hl : ar'[cref + 3 + k]'hkp' = w2 := Option.some.inj (by
            rw [← List.getElem?_eq_getElem hkp']; dsimp only [ar']
            rw [List.getElem?_set_ne (add_ne_add_of_ne (Ne.symm hkj)), List.getElem?_set_self hpi])
          exact hl.trans (Option.some.inj (by rw [← List.getElem?_eq_getElem hk2,
            List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_self (hlen0.symm ▸ hks)])).symm
        · have hl : ar'[cref + 3 + k]'hkp' = vs.arena[cref + 3 + k]'hkp := Option.some.inj (by
            rw [← List.getElem?_eq_getElem hkp', ← List.getElem?_eq_getElem hkp]
            exact houtside _ ⟨add_ne_add_of_ne hki, add_ne_add_of_ne hkj⟩)
          rw [hl, List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
          simp only [s0, List.getElem_take, List.getElem_drop]
    have hps := list_swap_perm (w1 := w1) (w2 := w2) (hlen0.symm ▸ hi) (hlen0.symm ▸ hj)
      (by simp only [s0, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop, w1,
        List.getElem?_eq_getElem hpi, Option.getD_some])
      (by simp only [s0, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop, w2,
        List.getElem?_eq_getElem hpj, Option.getD_some])
    rw [← hs1_eq] at hps; exact hps.map BitVec.toNat
  have hmem := fun l => hperm_c.mem_iff (a := l)
  obtain ⟨hw', hrefs', hother⟩ := otfs_arena_upd_other_core hw hoom (Nat.le_refl _) hal har_len'
    href hout_r hnext_c (by rw [hnext_c, hsz_c]; exact hwf)
    (fun hsh => by
      have hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢; rwa [houtside cref (hne_lt3 wf_r_lt_r3)] at hsh
      obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term cref href hsh0
      obtain ⟨t0, ht0_1, ht0_2, _, ht0_s⟩ := arenaNextOff_hits_sentinel_otfs hwf.1 hsh0 ht1 ht2 hts
      exact ⟨t0, hsz_c.symm ▸ ht0_1, Nat.lt_of_le_of_lt ht0_2 ht2,
        by rw [houtside t0 (hne_ge_sz ht0_1)]; exact ht0_s⟩)
    (fun hng l hl => hw.arena.lits_lt cref href (hgb_c ▸ hng) l ((hmem l).mp hl))
    (fun hng => entails_of_mem_or_false (hw.arena.entails cref href (hgb_c ▸ hng))
      fun l hl => Or.inl ((hmem l).mpr hl))
    (fun hng => (hperm_c.map (· / 2)).nodup_iff.mpr (hw.arena_nodup cref href (hgb_c ▸ hng)))
    (fun hng => by
      have hs0 := hw.watches.srch_ok cref href (houtside _ (hne_lt3 wf_r_lt_r3) ▸ hng)
      rwa [houtside _ (hne_lt3 wf_r1_lt_r3), hsz_c])
    (fun _ _ _ _ _ _ hgb => ⟨hgb_c.trans hgb, hmem⟩)
  exact ⟨hw', hrefs', hsz_c, hgb_c, hperm_c, hother⟩

public theorem otfs_large_swap01 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hoom : h.oom ≠ 0#64)
    {cref l0 uip : BitVec 32} (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)) :
    let ar1 := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
    let vs1 := { vs with arena := ar1 }
    DeduceCutCoreInvW F0 F_cur cut h vs1 ∧ OtfsLargeOk h vs1 ∧
    arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena ∧
    arenaClauseSize ar1 cref.toNat = arenaClauseSize vs.arena cref.toNat ∧
    arenaClauseGarb ar1 cref.toNat = false ∧
    (∀ q, 2 ≤ q → ar1[cref.toNat + 3 + q]? = vs.arena[cref.toNat + 3 + q]?) ∧
    ar1[cref.toNat + 3]? = some l0 ∧ ar1[cref.toNat + 4]? = some uip := by
  intro ar1 vs1; have hwf := hw.arena.refs_wf cref.toNat hcref
  have har_len := hok.arena_len_arr; have hal := hok.arena_len_le
  have hbd := Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 (har_len.symm ▸ hal))
  have h0_lt : 0 < arenaClauseSize vs.arena cref.toNat := Nat.lt_of_lt_of_le (d_true rfl) hwf.2.1
  have h1_lt : 1 < arenaClauseSize vs.arena cref.toNat := Nat.lt_of_lt_of_le (d_true rfl) hwf.2.1
  have h3 : cref.toNat + 3 < vs.arena.length := add_lt_of_add_le (a := cref.toNat + 3) h0_lt hbd
  have h4 : cref.toNat + 4 < vs.arena.length := add_lt_of_add_le (a := cref.toNat + 3) h1_lt hbd
  rcases hs01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ha1 : ar1 = vs.arena := by
      dsimp only [ar1]; rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4,
        Option.getD_some, Option.getD_some, List.set_getElem_self, List.set_getElem_self]
    have hv1 : vs1 = vs := by dsimp only [vs1]; rw [ha1]
    exact ⟨hv1 ▸ hw, hv1 ▸ hok, ha1 ▸ rfl, ha1 ▸ rfl, ha1 ▸ hng, fun _ _ => ha1 ▸ rfl,
      by rw [ha1, List.getElem?_eq_getElem h3, Option.getD_some],
      by rw [ha1, List.getElem?_eq_getElem h4, Option.getD_some]⟩
  · obtain ⟨hw1, hrefs1, hsz1, hng1, _, _⟩ :=
      otfs_swapCl_preserves_cutCore hw hoom (har_len ▸ hal) hcref (i := 0) (j := 1) h0_lt h1_lt
    refine ⟨hw1, otfsLargeOk_with hok (otfsLargeHdrPres_refl h) hok.wlen_le
        (by rw [List.length_set, List.length_set, har_len]) hok.level_len hok.flags_len
        hok.watch_vec_len hok.watch_stk_len hok.wsort_len,
      hrefs1, hsz1, hng1.trans hng, fun q hq => by
        dsimp only [ar1]
        have hq4 : cref.toNat + 4 ≠ cref.toNat + 3 + q := Nat.ne_of_lt
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (d_true (p := 1 < 2) rfl) hq) (cref.toNat + 3))
        rw [List.getElem?_set_ne hq4, List.getElem?_set_ne (Nat.ne_of_lt
          (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (d_true rfl) hq)))],
      by dsimp only [ar1]
         rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem?_set_self h3],
      by dsimp only [ar1]; rw [List.getElem?_set_self (List.length_set.symm ▸ h4)]⟩

public theorem otfs_cut_swap1 {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hoom : h.oom ≠ 0#64)
    {cref : BitVec 32} {bp : Nat} (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hbp_gt : 1 < bp) (hbp_lt : bp < arenaClauseSize vs.arena cref.toNat) :
    let l1 := vs.arena[cref.toNat + 4]?.getD 0#32
    let lbp := vs.arena[cref.toNat + 3 + bp]?.getD 0#32
    let ar' := (vs.arena.set (cref.toNat + 4) lbp).set (cref.toNat + 3 + bp) l1
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut h vs' ∧ OtfsLargeOk h vs' ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    arenaClauseSize ar' cref.toNat = arenaClauseSize vs.arena cref.toNat ∧
    arenaClauseGarb ar' cref.toNat = false ∧
    (arenaClauseLits ar' cref.toNat).Perm (arenaClauseLits vs.arena cref.toNat) ∧
    ar'[cref.toNat + 4]? = some lbp := by
  intro l1 lbp ar' vs'; have hwf := hw.arena.refs_wf cref.toNat hcref
  have har_len := hok.arena_len_arr; have hal := hok.arena_len_le
  have h1_lt : 1 < arenaClauseSize vs.arena cref.toNat := Nat.lt_of_lt_of_le (d_true rfl) hwf.2.1
  have h4 : cref.toNat + 4 < vs.arena.length := add_lt_of_add_le (a := cref.toNat + 3) h1_lt
    (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 (har_len.symm ▸ hal)))
  obtain ⟨hw', hrefs', hsz', hng', hperm', _⟩ :=
    otfs_swapCl_preserves_cutCore hw hoom (har_len ▸ hal) hcref (i := 1) (j := bp) h1_lt hbp_lt
  exact ⟨hw', otfsLargeOk_with hok (otfsLargeHdrPres_refl h) hok.wlen_le
      (by rw [List.length_set, List.length_set, har_len]) hok.level_len hok.flags_len
      hok.watch_vec_len hok.watch_stk_len hok.wsort_len,
    hrefs', hsz', hng'.trans hng, hperm', by
      dsimp only [ar']
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hbp_gt (cref.toNat + 3))),
        List.getElem?_set_self h4]⟩

public theorem otfs_inPlaceShrink_preserves_cutCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut cut' : Nat} {h : FullHdr} {vs : ArrVals} {cref nsz : Nat} {ar' : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hoom : h.oom ≠ 0#64) (hok : OtfsLargeOk h vs)
    (hcut : cut' ≤ cut) (href : cref ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref = false) (h3 : 3 ≤ nsz)
    (hlt : nsz < arenaClauseSize vs.arena cref) (hlen' : ar'.length = vs.arena.length)
    (hhdr' : ar'[cref]? = some (if (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 then
        arenaHdr vs.arena cref ||| 0x00800000#32 else arenaHdr vs.arena cref))
    (hsrch_c : ar'[cref + 1]? = some 2#32)
    (hsz' : ar'[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad_ne : ∀ j, nsz ≤ j → j < arenaClauseSize vs.arena cref - 1 →
      ar'[cref + 3 + j]? = vs.arena[cref + 3 + j]?)
    (hlast_sent : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 →
      ar'[cref + 3 + arenaClauseSize vs.arena cref - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : (arenaHdr vs.arena cref &&& 0x00800000#32) ≠ 0#32 →
      ar'[cref + 3 + arenaClauseSize vs.arena cref - 1]? =
        vs.arena[cref + 3 + arenaClauseSize vs.arena cref - 1]?)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs.arena cref ≤ i → ar'[i]? = vs.arena[i]?)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar' cref, l < 2 * h.cur_vars.toNat)
    (hnodup : ((arenaClauseLits ar' cref).map (· / 2)).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar' cref)))
    (hunused : ∀ idx < h.trail_end.toNat, let v := (vs.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
      (idx < cut' ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref) :
    let vs' := { vs with arena := ar' }
    DeduceCutCoreInvW F0 F_cur cut' h vs' ∧ arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    arenaClauseSize ar' cref = nsz ∧ arenaClauseGarb ar' cref = false ∧
    ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
  have hwf := hw.arena.refs_wf cref href
  have hal_arr : h.arena_len.toNat ≤ vs.arena.length := hok.arena_len_arr ▸ hok.arena_len_le
  have hcb_al := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; have hcb_len := Nat.le_trans hcb_al hal_arr
  have hsz_pos : 1 ≤ arenaClauseSize vs.arena cref := Nat.le_trans (d_true rfl) hwf.2.1
  have hsz_c : arenaClauseSize ar' cref = nsz := by
    unfold arenaClauseSize
    rw [hsz', Option.getD_some,
      bv32_ofNat_toNat (Nat.lt_trans hlt (vs.arena[cref + 2]?.getD 0#32).isLt)]
  have hhdr_c : arenaHdr ar' cref = if (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 then
      arenaHdr vs.arena cref ||| 0x00800000#32 else arenaHdr vs.arena cref := by
    conv => lhs; unfold arenaHdr; rw [hhdr', Option.getD_some]
  have hsh_c : (arenaHdr ar' cref &&& 0x00800000#32) ≠ 0#32 := by
    rw [hhdr_c]; by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32
    · rw [ite_eq_left hsh0]; exact (bv32_or_shrk_bits _).2
    · rw [ite_eq_right hsh0]; exact hsh0
  have hgb_c : arenaClauseGarb ar' cref = false := by
    unfold arenaClauseGarb; rw [hhdr_c]
    by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32
    · rw [ite_eq_left hsh0]; have h1 := (bv32_or_shrk_bits (arenaHdr vs.arena cref)).1
      change (arenaHdr vs.arena cref ||| phShrk) &&& phGarb = _ at h1
      change ((arenaHdr vs.arena cref ||| phShrk) &&& phGarb != 0#32) = false; rw [h1]; exact hng
    · rw [ite_eq_right hsh0]; exact hng
  have hout_r : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref → ∀ q, r ≤ q →
      q < arenaNextOff vs.arena h.arena_len.toNat r → ar'[q]? = vs.arena[q]? :=
    fun r hr hne q hq1 hq2 =>
      (arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat r cref hr href
        (fun x hx => le_of_add_le (hw.arena.refs_wf x hx).2.2.1) hne).elim
        (fun hd => hout q (Or.inl (Nat.lt_of_lt_of_le hq2 hd.2)))
        (fun hd => hout q (Or.inr (Nat.le_trans hwf.2.2.1 (Nat.le_trans hd.2 hq1))))
  have hsz_end_pos : 1 ≤ cref + 3 + arenaClauseSize vs.arena cref :=
    Nat.le_trans hsz_pos (Nat.le_add_left _ _)
  have hsub_add := Nat.sub_add_cancel hsz_end_pos
  have hsub_eq := (Nat.add_sub_assoc hsz_pos (cref + 3)).symm
  have hnext_c : arenaNextOff ar' h.arena_len.toNat cref =
      arenaNextOff vs.arena h.arena_len.toNat cref := by
    have hskip : ∀ p fuel, cref + 3 + nsz ≤ p → p ≤ cref + 3 + arenaClauseSize vs.arena cref - 1 →
        (∀ j, nsz ≤ j → j < arenaClauseSize vs.arena cref - 1 → p ≤ cref + 3 + j →
          ar'[cref + 3 + j]? = vs.arena[cref + 3 + j]?) →
        fuel = h.arena_len.toNat - p → arenaSkipShrk ar' h.arena_len.toNat p fuel =
        if (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 then
          cref + 3 + arenaClauseSize vs.arena cref
        else arenaSkipShrk vs.arena h.arena_len.toNat (cref + 3 + arenaClauseSize vs.arena cref)
            (h.arena_len.toNat - (cref + 3 + arenaClauseSize vs.arena cref)) := by
      intro p fuel; induction fuel generalizing p with
      | zero => intro _ hp2 _ hfl; exact False.elim (Nat.ne_of_gt (Nat.sub_pos_of_lt
          (Nat.lt_of_le_of_lt hp2 (Nat.lt_of_lt_of_le
            (Nat.sub_lt hsz_end_pos (d_true rfl)) hcb_al))) hfl.symm)
      | succ f ih =>
          intro hp1 hp2 hpad hfl
          have hp_lt_end := Nat.lt_of_le_of_lt hp2 (Nat.sub_lt hsz_end_pos (d_true rfl))
          have hp_lt_al := Nat.lt_of_lt_of_le hp_lt_end hcb_al
          have ho_lt := Nat.lt_of_lt_of_le hp_lt_al hal_arr
          have hr3_le_p := Nat.le_trans (Nat.le_add_right _ nsz) hp1
          have hsub_lt := Nat.sub_lt_left_of_lt_add hr3_le_p hp_lt_end
          have hadd_p := Nat.add_sub_of_le hr3_le_p
          have hf_step : f = h.arena_len.toNat - (p + 1) := (Nat.add_right_cancel (by
            rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hp_lt_al), hfl])).symm
          conv => lhs; unfold arenaSkipShrk
          rw [ite_eq_left hp_lt_al]
          have hsent_n : vs.arena[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            have hlt_l := hw.arena.lits_lt cref href hng _ (arenaClauseLits_getElem hcb_len
              hsub_lt ▸ List.getElem_mem (by rw [arenaClauseLits_length hcb_len]; exact hsub_lt))
            rw [show vs.arena[cref + 3 + (p - (cref + 3))]'(add_lt_of_add_le hsub_lt hcb_len) =
              vs.arena[p]'ho_lt by congr 1] at hlt_l
            rw [List.getElem?_eq_getElem ho_lt, Option.getD_some]
            exact lit_ne_sent_of_lt hlt_l hok.cur_vars_le hok.max_vars_lt
          by_cases hpend : p < cref + 3 + arenaClauseSize vs.arena cref - 1
          · have har_eq : ar'[p]? = vs.arena[p]? := hadd_p ▸ hpad (p - (cref + 3))
              (Nat.le_sub_of_add_le' hp1)
              (Nat.sub_lt_left_of_lt_add hr3_le_p (hsub_eq.symm ▸ hpend))
              (hadd_p.symm ▸ Nat.le_refl p)
            rw [har_eq, ite_eq_left hsent_n]
            exact ih (p + 1) (Nat.le_trans hp1 (Nat.le_succ p)) hpend
              (fun j hj1 hj2 hle => hpad j hj1 hj2 (Nat.le_trans (Nat.le_succ p) hle)) hf_step
          · have hpend_eq := Nat.le_antisymm hp2 (Nat.le_of_not_lt hpend)
            by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32
            · rw [hpend_eq, hlast_sent hsh0, Option.getD_some,
                ite_eq_right (fun h => h rfl), ite_eq_left hsh0, hsub_add]
            · rw [hpend_eq, hlast_keep hsh0, ite_eq_left (hpend_eq ▸ hsent_n), ite_eq_right hsh0,
                hf_step, hpend_eq, hsub_add]
              exact arenaSkipShrk_congr_range fun q hq _ => hout q (Or.inr hq)
    have hskip_res := hskip (cref + 3 + nsz) (h.arena_len.toNat - (cref + 3 + nsz)) (Nat.le_refl _)
      (hsub_eq ▸ Nat.add_le_add_left (Nat.le_sub_one_of_lt hlt) (cref + 3))
      (fun j hj1 hj2 _ => hpad_ne j hj1 hj2) rfl
    have hn1 := Nat.not_lt_of_ge hwf.1
    have hn2 := Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt) _) hcb_al)
    have hn2' : ¬ (cref + 3 + (vs.arena[cref + 2]?.getD 0#32).toNat > h.arena_len.toNat) :=
      Nat.not_lt_of_ge hcb_al
    have hsh_c' : (ar'[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh_c
    conv =>
      lhs; unfold arenaNextOff; rw [ite_eq_right hn1]; dsimp only
      rw [show (ar'[cref + 2]?.getD 0#32).toNat = nsz from hsz_c, ite_eq_right hn2,
        ite_eq_left hsh_c', hskip_res]
    conv => rhs; unfold arenaNextOff; rw [ite_eq_right hn1]; dsimp only; rw [ite_eq_right hn2']
    by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32
    · rw [ite_eq_left hsh0,
        ite_eq_right (show ¬ ((vs.arena[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32) from (· hsh0))]
      rfl
    · rw [ite_eq_right hsh0,
        ite_eq_left (show (vs.arena[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 from hsh0)]; rfl
  obtain ⟨hw', hrefs', hother⟩ := otfs_arena_upd_other_core hw hoom hcut hal_arr hlen' href hout_r
    hnext_c (by rw [hnext_c, hsz_c]; exact ⟨hwf.1, h3,
      Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt) _) hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩)
    (fun _ => by
      by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32
      · exact ⟨cref + 3 + arenaClauseSize vs.arena cref - 1,
          hsz_c.symm ▸ (hsub_eq ▸ Nat.add_le_add_left (Nat.le_sub_one_of_lt hlt) (cref + 3)),
          Nat.lt_of_lt_of_le (Nat.sub_lt hsz_end_pos (d_true rfl)) hcb_al, hlast_sent hsh0⟩
      · obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term cref href hsh0
        exact ⟨t, hsz_c.symm ▸ Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt) _) ht1,
          ht2, by rw [hout t (Or.inr ht1)]; exact hts⟩)
    (fun _ => hlits_lt) (fun _ => hent) (fun _ => hnodup)
    (fun _ => by
      rw [hsrch_c, hsz_c, Option.getD_some, show (2#32 : BitVec 32).toNat = 2 from rfl]
      exact ⟨Nat.le_refl 2, h3⟩)
    (fun idx hi hcond hne hlg heq _ => False.elim (hunused idx hi hcond hne hlg heq))
  exact ⟨hw', hrefs', hsz_c, hgb_c, hother⟩
public theorem otfs_pw_lt_map_nodup {α : Type} (f : Nat → α) (bd : Nat)
    (hinj : ∀ p1 p2, p1 < bd → p2 < bd → f p1 = f p2 → p1 = p2) :
    ∀ l : List Nat, l.Pairwise (· < ·) → (∀ p ∈ l, p < bd) → (l.map f).Nodup := by
  intro l; induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons p l ih =>
      intro hpw hlt; rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hpw.2 fun q hq => hlt q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨q, hq, hfeq⟩ := List.mem_map.mp hm
      have heq := hinj q p (hlt q (List.mem_cons_of_mem _ hq)) (hlt p List.mem_cons_self) hfeq
      exact Nat.lt_irrefl p (heq ▸ hpw.1 q hq)

public theorem otfs_large_shrink_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u nsz : Nat}
    {h : FullHdr} {vs vs2 : ArrVals} {cref l0 uip : BitVec 32}
    {ar3 : List (BitVec 32)} {origMap : List Nat}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hoom : h.oom ≠ 0#64)
    (hok2 : OtfsLargeOk h vs2) (hw2 : DeduceCutCoreInvW F0 F_cur cut h vs2)
    (htrl2 : vs2.trail = vs.trail) (hrsns2 : vs2.reason = vs.reason) (hlvl2 : vs2.level = vs.level)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcref2 : cref.toNat ∈ arenaClauseRefs h vs2.arena)
    (hng2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hsz2 : arenaClauseSize vs2.arena cref.toNat = arenaClauseSize vs.arena cref.toNat)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hent_f : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vs.arena cref.toNat).filter fun l =>
        decide (l ≠ uip.toNat ∧ (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat)))))
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize vs.arena cref.toNat)
    (hlen_map : origMap.length = nsz) (hpw : origMap.Pairwise (· < ·))
    (hlt_map : ∀ p ∈ origMap, p < arenaClauseSize vs.arena cref.toNat)
    (h01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = uip ∧ 0 ∈ origMap ∧ 1 ∉ origMap) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = uip ∧ 1 ∈ origMap ∧ 0 ∉ origMap))
    (hcov : ∀ p, 2 ≤ p → p < arenaClauseSize vs.arena cref.toNat →
      0 < (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
      p ∈ origMap) (hmap_eq : ∀ k, k < nsz →
      ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?)
    (har3_len : ar3.length = h.arena_cap.toNat) (hhdr3 : ar3[cref.toNat]? = some
      (if (arenaHdr vs2.arena cref.toNat &&& 0x00800000#32) = 0#32 then
        arenaHdr vs2.arena cref.toNat ||| 0x00800000#32 else arenaHdr vs2.arena cref.toNat))
    (hsrch3 : ar3[cref.toNat + 1]? = some 2#32)
    (hsz3 : ar3[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad_ne : ∀ j, nsz ≤ j → j < arenaClauseSize vs.arena cref.toNat - 1 →
      ar3[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]?)
    (hlast_sent : (arenaHdr vs2.arena cref.toNat &&& 0x00800000#32) = 0#32 →
      ar3[cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : (arenaHdr vs2.arena cref.toNat &&& 0x00800000#32) ≠ 0#32 →
      ar3[cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat - 1]? =
        vs2.arena[cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat - 1]?)
    (hout : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ i →
      ar3[i]? = vs2.arena[i]?) : let vs3 : ArrVals := { vs2 with arena := ar3 }
    OtfsLargeOk h vs3 ∧ DeduceCutCoreInvW F0 F_cur idx_u h vs3 ∧
    arenaClauseRefs h ar3 = arenaClauseRefs h vs2.arena ∧ cref.toNat ∈ arenaClauseRefs h ar3 ∧
    arenaClauseSize ar3 cref.toNat = nsz ∧ arenaClauseGarb ar3 cref.toNat = false ∧
    ar3[cref.toNat + 3]? = some l0 ∧ (∀ l ∈ arenaClauseLits ar3 cref.toNat,
      l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) ∧
    (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
  intro vs3; let old_sz := arenaClauseSize vs.arena cref.toNat
  have hwf := hw.arena.refs_wf cref.toNat hcref; have hwf2 := hw2.arena.refs_wf cref.toNat hcref2
  have hold_cap := Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hok.arena_len_le)
  have hold_bd : cref.toNat + 3 + old_sz ≤ vs.arena.length := hok.arena_len_arr.symm ▸ hold_cap
  have hnsz_ar3 : cref.toNat + 3 + nsz ≤ ar3.length := har3_len.symm ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) (cref.toNat + 3)) hold_cap
  have h0_old : 0 < old_sz := Nat.lt_of_lt_of_le (d_true rfl) hwf.2.1
  have h1_old : 1 < old_sz := Nat.lt_of_lt_of_le (d_true rfl) hwf.2.1
  have hlits_rw : arenaClauseLits vs.arena cref.toNat =
      (List.range old_sz).map fun p => (vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat := by
    have htake : (vs.arena.drop (cref.toNat + 3)).take old_sz =
        (List.range old_sz).map fun p => vs.arena[cref.toNat + 3 + p]?.getD 0#32 :=
      List.ext_getElem (by rw [List.length_take, List.length_drop, List.length_map,
          List.length_range, Nat.min_eq_left (Nat.le_sub_of_add_le' hold_bd)]) fun k _ hk2 => by
        rw [List.length_map, List.length_range] at hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        rw [List.getElem?_eq_getElem (add_lt_of_add_le hk2 hold_bd), Option.getD_some]
    unfold arenaClauseLits; rw [htake, List.map_map]; rfl
  have hszv : arenaClauseSize ar3 cref.toNat = nsz := by
    unfold arenaClauseSize
    rw [hsz3, Option.getD_some,
      bv32_ofNat_toNat (Nat.lt_trans hnsz_lt (vs.arena[cref.toNat + 2]?.getD 0#32).isLt)]
  have hlits_map : arenaClauseLits ar3 cref.toNat =
      origMap.map fun p => (vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat := by
    have htake3 : (ar3.drop (cref.toNat + 3)).take nsz =
        origMap.map fun p => vs.arena[cref.toNat + 3 + p]?.getD 0#32 :=
      List.ext_getElem (by rw [List.length_take, List.length_drop, List.length_map, hlen_map,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hnsz_ar3)]) fun k _ hk2 => by
        rw [List.length_map, hlen_map] at hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
        have hkm : k < origMap.length := hlen_map.symm ▸ hk2
        have hbo := add_lt_of_add_le (hlt_map _ (List.getElem_mem hkm)) hold_bd
        have hm := hmap_eq k hk2
        rw [List.getElem?_eq_getElem (add_lt_of_add_le hk2 hnsz_ar3),
          List.getElem?_eq_getElem hkm, Option.getD_some, List.getElem?_eq_getElem hbo] at hm
        exact (Option.some.inj hm).trans (by rw [List.getElem?_eq_getElem hbo, Option.getD_some])
    unfold arenaClauseLits; rw [hszv, htake3, List.map_map]; rfl
  have hinj_old : ∀ p1 p2, p1 < old_sz → p2 < old_sz →
      (vs.arena[cref.toNat + 3 + p1]?.getD 0#32).toNat / 2 =
      (vs.arena[cref.toNat + 3 + p2]?.getD 0#32).toNat / 2 → p1 = p2 := by
    have hnd_r := hw.arena_nodup cref.toNat hcref hng; rw [hlits_rw, List.map_map] at hnd_r
    have hget := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hnd_r)
    intro p1 p2 hp1 hp2 heq
    exact Classical.byContradiction fun hne => (Nat.lt_or_gt_of_ne hne).elim
      (fun h => hget p1 p2 (List.length_range.symm ▸ hp1) (List.length_range.symm ▸ hp2) h
        (by simp only [Function.comp_apply, List.getElem_range]; exact heq))
      (fun h => hget p2 p1 (List.length_range.symm ▸ hp2) (List.length_range.symm ▸ hp1) h
        (by simp only [Function.comp_apply, List.getElem_range]; exact heq.symm))
  have hlits_sub : ∀ l ∈ arenaClauseLits ar3 cref.toNat,
      l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat := fun l hl => by
    rw [hlits_map, List.mem_map] at hl; obtain ⟨p, hp_in, rfl⟩ := hl; have hp_lt := hlt_map p hp_in
    refine ⟨fun heq => ?_, by rw [hlits_rw, List.mem_map]; exact ⟨p, List.mem_range.mpr hp_lt, rfl⟩⟩
    rcases h01 with ⟨_, hu4, _, h1no⟩ | ⟨_, hu3, _, h0no⟩
    · exact h1no (hinj_old p 1 hp_lt h1_old (by rw [heq, hu4]) ▸ hp_in)
    · exact h0no (hinj_old p 0 hp_lt h0_old (by rw [heq, hu3]) ▸ hp_in)
  have hent' : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar3 cref.toNat)) := by
    refine entails_of_mem_or_false hent_f fun l hl => Or.inl ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hl; obtain ⟨hl_mem, hne_u, hcond⟩ := hl
    rw [hlits_rw, List.mem_map] at hl_mem; obtain ⟨p, hp_r, rfl⟩ := hl_mem
    have hp_lt := List.mem_range.mp hp_r; have hp_in : p ∈ origMap := by
      rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
      · obtain rfl := Nat.lt_one_iff.mp hp0
        rcases h01 with ⟨_, _, h0, _⟩ | ⟨_, hu3, _, _⟩
        · exact h0
        · exact absurd (congrArg BitVec.toNat hu3) hne_u
      · rcases h01 with ⟨_, hu4, _, _⟩ | ⟨_, _, h1, _⟩
        · exact absurd (congrArg BitVec.toNat hu4) hne_u
        · exact h1
      · refine hcov p hp2 hp_lt ?_; rcases hcond with hpos | hl3 | hl4
        · exact hpos
        · exact False.elim (Nat.ne_of_gt (Nat.lt_trans (d_true rfl) hp2)
            (hinj_old p 0 hp_lt h0_old (by rw [hl3])))
        · exact False.elim (Nat.ne_of_gt hp2 (hinj_old p 1 hp_lt h1_old (by rw [hl4])))
    rw [hlits_map, List.mem_map]; exact ⟨p, hp_in, rfl⟩
  obtain ⟨hw3, hrefs3, hsz_3, hng_3, _⟩ := otfs_inPlaceShrink_preserves_cutCore hw2 hoom hok2
    (Nat.le_of_lt hiu_cut) hcref2 hng2 hnsz3 (hsz2.symm ▸ hnsz_lt)
    (har3_len.trans hok2.arena_len_arr.symm) hhdr3 hsrch3 hsz3
    (fun j hj1 hj2 => hpad_ne j hj1 (hsz2 ▸ hj2)) (hsz2 ▸ hlast_sent)
    (hsz2 ▸ hlast_keep) (fun i hi => hout i (hsz2 ▸ hi))
    (fun l hl => hw.arena.lits_lt cref.toNat hcref hng l (hlits_sub l hl).2)
    (by rw [hlits_map, List.map_map]
        exact otfs_pw_lt_map_nodup _ old_sz hinj_old origMap hpw hlt_map)
    hent' (otfs_nonactive_on_trail hok2 hw2 hiu_cut hiu_te (htrl2 ▸ ht_u) (hrsns2 ▸ hr_u)
      (hlvl2 ▸ hlev_u) hcref2)
  have hcref3 : cref.toNat ∈ arenaClauseRefs h ar3 := hrefs3 ▸ hcref2
  have har3_l0 : ar3[cref.toNat + 3]? = some l0 := by
    have h0_nsz : 0 < nsz := Nat.lt_of_lt_of_le (d_true rfl) hnsz3
    rw [hmap_eq 0 h0_nsz]; cases origMap with
    | nil => exact False.elim (Nat.not_lt_zero _ (hlen_map ▸ h0_nsz))
    | cons a tl =>
        rw [List.pairwise_cons] at hpw; rcases h01 with ⟨rfl, _, h0in, _⟩ | ⟨rfl, _, h1in, h0no⟩
        · have ha : a = 0 := (List.mem_cons.mp h0in).elim Eq.symm fun h =>
            absurd (hpw.1 0 h) (Nat.not_lt_zero _)
          simp only [List.getElem?_cons_zero, Option.getD_some, ha, Nat.add_zero]
          rw [List.getElem?_eq_getElem (add_lt_of_add_le (a := cref.toNat + 3) h0_old hold_bd),
            Option.getD_some]
        · have ha : a = 1 := (List.mem_cons.mp h1in).elim Eq.symm fun h =>
            False.elim (h0no (Nat.lt_one_iff.mp (hpw.1 1 h) ▸ List.mem_cons_self))
          simp only [List.getElem?_cons_zero, Option.getD_some, ha]
          rw [List.getElem?_eq_getElem (add_lt_of_add_le (a := cref.toNat + 3) h1_old hold_bd),
            Option.getD_some]
  have h1_nsz : 1 < nsz := Nat.lt_of_lt_of_le (d_true rfl) hnsz3
  have h4_ar3 : cref.toNat + 4 < ar3.length :=
    add_lt_of_add_le (a := cref.toNat + 3) h1_nsz hnsz_ar3
  have hm4 : (ar3[cref.toNat + 4]?.getD 0#32).toNat ∈ arenaClauseLits ar3 cref.toNat := by
    rw [arenaClauseLits, List.mem_map]
    exact ⟨ar3[cref.toNat + 4]'h4_ar3, List.mem_iff_getElem.mpr ⟨1, by
      rw [List.length_take, List.length_drop, hsz_3,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hnsz_ar3)]; exact h1_nsz,
      by rw [List.getElem_take, List.getElem_drop]⟩,
      by rw [List.getElem?_eq_getElem h4_ar3, Option.getD_some]⟩
  exact ⟨otfsLargeOk_with hok2 (otfsLargeHdrPres_refl h) hok2.wlen_le har3_len hok2.level_len
      hok2.flags_len hok2.watch_vec_len hok2.watch_stk_len hok2.wsort_len hok2.glue_used_len,
    hw3, hrefs3, hcref3, hsz_3, hng_3, har3_l0, hlits_sub, hw3.arena.lits_lt _ hcref3 hng_3 _ hm4⟩

public theorem otfs_large_fin {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {h h' : FullHdr} {vs vs' : ArrVals} {cref uip : BitVec 32}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hvals' : vs'.values = vs.values) (hlvl' : vs'.level = vs.level)
    (htrl' : vs'.trail = vs.trail) (hcl' : h'.cur_level = h.cur_level)
    (hsub : ∀ l ∈ arenaClauseLits vs'.arena cref.toNat,
      l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) :
    ∀ l ∈ arenaClauseLits vs'.arena cref.toNat, vs'.values[l]?.getD 0#8 = 0xFF#8 ∧
      ((vs'.level[l / 2]?.getD 0#32).toNat = h'.cur_level.toNat →
        ∃ m < idx_u, (vs'.trail[m]?.getD 0#32).toNat = l ^^^ 1) := by
  obtain ⟨hcr_ne, hcr_lits⟩ := otfs_cref_reason_cut hok hw hiu_cut ht_u hr_u hcref
  intro l hl; obtain ⟨hne_u, hl_old⟩ := hsub l hl
  have hl_lt := hw.arena.lits_lt cref.toNat hcref hng l hl_old
  rcases hcr_lits l hl_old with rfl | ⟨hf0, hfv⟩ | ⟨m, hm, hmeq, _⟩
  · exact absurd rfl hne_u
  · rw [hvals', hlvl', htrl', hcl']
    exact ⟨hfv, fun hcur => False.elim (by
      have htu_val := ht_u ▸ hw.trail_vals_true idx_u hiu_te
      have htu_lt := ht_u ▸ hw.trail_lits_lt idx_u hiu_te
      exact hcr_ne (hr_u ▸ hw.vals_level0_rsn_none uip.toNat htu_lt htu_val
        (Nat.le_zero.mp (hcur.symm.trans hf0 ▸ hw.vals_lvl_le uip.toNat htu_lt htu_val))))⟩
  · rw [hvals', hlvl', htrl', hcl']
    have hm_val := hw.trail_vals_true m (Nat.lt_trans hm hiu_te)
    rw [hmeq] at hm_val
    exact ⟨(hw.vals_neg_iff l hl_lt).mpr hm_val, fun _ => ⟨m, hm, hmeq⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
