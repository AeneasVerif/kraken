/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen

/-!
# Helpers for `kissat_large_on_the_fly_strengthen` (`Proofs.Deduce.OtfsLargeHelpers`)

Pure BitVec, header/footprint framing, active-literal count, swap, in-place shrink, watch-slice,
and postcondition lemmas over `OtfsLargeOk`, `DeduceCutCoreInvW`, and `ArrSet otfsLargeArrs`
for `Proofs.Deduce.kissat_large_on_the_fly_strengthen`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce

/-! ## 1. BitVec, Header & `OtfsLargeOk` Frame Helpers -/

public theorem otfs_bv32_ofNat_add1 (n : Nat) :
    BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]

public theorem otfs_bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := bv32_lshr1_toNat x

public theorem otfs_bv32_lshr31_nat_cases (w : BitVec 32) :
    ((w &&& 0x80000000#32) = 0#32 → (w >>> (31 : BitVec 32)).toNat = 0) ∧
    ((w &&& 0x80000000#32) ≠ 0#32 → (w >>> (31 : BitVec 32)).toNat = 1) := by
  have hsh : (w >>> (31 : BitVec 32)).toNat = w.toNat / 2 ^ 31 := by
    rw [show w >>> (31 : BitVec 32) = w >>> (31 : Nat) from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hlt := w.isLt; have hiff := bv32_lt_highbit_iff w
  change (w &&& 0x80000000#32 = 0#32 → _) ∧ (w &&& 0x80000000#32 ≠ 0#32 → _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hlt' := hiff.mpr h; rw [hsh]; omega
  · have hge : ¬ w.toNat < 0x80000000 := fun hlt' => h (hiff.mp hlt'); rw [hsh]; omega

public theorem otfs_bv64_sub1_toNat {p : BitVec 64} (hp : 1 ≤ p.toNat) :
    (p - (1 : BitVec 64)).toNat = p.toNat - 1 := by
  have hle : (1 : BitVec 64) ≤ p := BitVec.le_def.mpr hp
  rw [BitVec.toNat_sub_of_le hle, show (1 : BitVec 64).toNat = 1 from rfl]
public theorem otfs_bv64_sub2_toNat {p : BitVec 64} (hp : 2 ≤ p.toNat) :
    (p - (2 : BitVec 64)).toNat = p.toNat - 2 := by
  have hle : (2 : BitVec 64) ≤ p := BitVec.le_def.mpr hp
  rw [BitVec.toNat_sub_of_le hle, show (2 : BitVec 64).toNat = 2 from rfl]

public theorem otfs_bv64_zext_shl1 {l : BitVec 32} (hl : 2 * l.toNat < 2 ^ 64) :
    (l.setWidth 64 <<< (1 : BitVec 64)).toNat = 2 * l.toNat := by
  rw [show l.setWidth 64 <<< (1 : BitVec 64) = l.setWidth 64 <<< (1 : Nat) from rfl,
    BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt hl]
public theorem otfs_bv64_zext_shl1_add1 {l : BitVec 32} (hl : 2 * l.toNat + 1 < 2 ^ 64) :
    (l.setWidth 64 <<< (1 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * l.toNat + 1 := by
  rw [BitVec.toNat_add, otfs_bv64_zext_shl1 (by omega), show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hl]

public theorem otfs_bv_idx3_64 (cref : BitVec 32) (k : Nat) (hbd : cref.toNat + 3 + k < 2 ^ 64)
    (hk : k < 2 ^ 32) : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 k).setWidth 64).toNat =
    cref.toNat + 3 + k := by
  rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
    bv32_ofNat_toNat hk, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (show cref.toNat + 3 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hbd]

public theorem otfs_glue_tighten_bits (hdr0 : BitVec 32) (nsz : Nat) (h3 : 3 ≤ nsz)
    (hle : nsz ≤ (hdr0 &&& phGlueMask).toNat) :
    let g := (hdr0 &&& ~~~phGlueMask) ||| (BitVec.ofNat 32 nsz - 1#32)
    (g &&& phGarb) = (hdr0 &&& phGarb) ∧ (g &&& phShrk) = (hdr0 &&& phShrk) := by
  have hnsz19 : nsz < 2 ^ 19 := Nat.lt_of_le_of_lt hle (bv32_and_glue19_lt hdr0)
  have hsub_lt : (BitVec.ofNat 32 nsz - 1#32).toNat < 2 ^ 19 := by
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    have hn : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn, h1]; omega), hn, h1]; omega
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ nsz)] using
    bv32_setGlue_bits hdr0 (BitVec.ofNat 32 nsz - 1#32) hsub_lt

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
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases h; rfl)
public theorem otfsLargeHdr_set_wlen_wusable (h : FullHdr) (wl wu : BitVec 64) :
    OtfsLargeHdrPres h ((h.set_wlen wl).set_wusable wu) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases h; rfl)
public theorem otfsLargeHdr_set_wusable (h : FullHdr) (wu : BitVec 64) :
    OtfsLargeHdrPres h (h.set_wusable wu) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases h; rfl)
public theorem otfsLargeHdr_set_otfs_cnt (h : FullHdr) (x : BitVec 64) :
    OtfsLargeHdrPres h (h.set_otfs_cnt x) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases h; rfl)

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
    cur_vars_le := by rw [hcv, hmv]; exact hok.cur_vars_le
    arena_len_le := by rw [hal, hac]; exact hok.arena_len_le
    trail_end_le := by rw [hte, hcv]; exact hok.trail_end_le
    arena_len_arr := har, wcap_lt := hwc ▸ hok.wcap_lt, wlen_le := hwl, level_len := hlv
    watch_vec_len := hwv, watch_stk_len := hws, wsort_len := hwso, flags_len := hfl,
    glue_used_len := hgu }

/-! ## 2. `DeduceCutCoreInvW` Frame, Early-Return & OOM Helpers -/

private theorem otfs_reason_upd {F_cur : List (List Nat)} {h h' : FullHdr} {vs : ArrVals}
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
  split at hr' <;> rename_i h1 <;> split <;> rename_i h2
  · rw [hcv]; exact hr'
  · exact absurd h1 h2
  · exact absurd h2 h1
  · have hbin0 : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32 &&& pwBinFlag) = 0#32 := Classical.not_not.mp h1
    obtain ⟨hm, hgb, hqs⟩ := hr'; obtain ⟨hgb', hsub⟩ := hcl hne hbin0 hm hgb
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
  have har_inv : ArenaClausesInv F_cur h' vs.arena := {
      len_ok := hal ▸ hw.arena.len_ok
      refs_wf := fun r hr => hal ▸ hw.arena.refs_wf r (har_refs ▸ hr)
      shrk_term := fun r hr hsh => hal ▸ hw.arena.shrk_term r (har_refs ▸ hr) hsh
      lits_lt := fun r hr hng => hcv ▸ hw.arena.lits_lt r (har_refs ▸ hr) hng
      entails := fun r hr hng => hw.arena.entails r (har_refs ▸ hr) hng }
  have har_nd : ArenaVarsNodup h' vs.arena := fun r hr => hw.arena_nodup r (har_refs ▸ hr)
  have hru := fun idx => otfs_reason_upd (F_cur := F_cur) (h := h) (h' := h') (vs := vs)
    (ar' := vs.arena) hcv har_refs idx fun _ _ _ hgb => ⟨hgb, fun _ hq => hq⟩
  exact {
      ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
      dense_zero := hdm ▸ hw.dense_zero, arena := har_inv, arena_nodup := har_nd, watches := hmw
      cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
      trail_lits_lt := fun i hi => hcv ▸ hw.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
      vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hw.vals_neg_iff l (hcv ▸ hl)
      trail_vals_true := fun i hi => hw.trail_vals_true i (hte ▸ hi)
      vals_pos_on_trail := fun l hl hpos hpl =>
        hte ▸ hw.vals_pos_on_trail l (hcv ▸ hl) hpos hpl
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
      cut_le := hte ▸ hw.cut_le, reason_inv_cut := fun idx hi => hru idx (hw.reason_inv_cut idx hi)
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
    (deduceCutCoreInvW_shrink_cut hw (Nat.le_of_lt hiu)) (fun hlp => hlp) rfl
    (fun _ _ _ => rfl) (fun h => absurd h (by decide)) hm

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
  have hwl : h'.wlen = h1.wlen := by cases h1; rfl
  have hoom' : h'.oom = 1#64 := by cases h1; rfl
  have hok' : OtfsLargeOk h' { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 } :=
    otfsLargeOk_with hok hpr (hwl ▸ hwc ▸ hwc1 ▸ hwl1) (hac ▸ hok.arena_len_arr)
      (hmv ▸ hok.level_len) (hmv ▸ hok.flags_len) (hmv ▸ hwv1) (hwc ▸ hws1) (hmv ▸ hwso1)
  have hmw' : SparseWatchesInv F_cur h' vs.arena wv1 ws1 :=
    { bounds := fun l hl => hwl ▸ hmw1.bounds l (hcv1 ▸ hcv ▸ hl)
      pos_off := fun l hl => hmw1.pos_off l (hcv1 ▸ hcv ▸ hl)
      disjoint := fun l1 l2 a1 a2 => hmw1.disjoint l1 l2 (hcv1 ▸ hcv ▸ a1) (hcv1 ▸ hcv ▸ a2)
      no_sentinel := fun l hl => hmw1.no_sentinel l (hcv1 ▸ hcv ▸ hl)
      slices := fun l hl => sparseWatchSliceOk_mono (by rw [hcv, ← hcv1]; exact Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal, ← hal1])
        (fun _ _ _ => rfl) (hmw1.slices l (hcv1 ▸ hcv ▸ hl))
      srch_ok := by unfold arenaClauseRefs; rw [hal, ← hal1]; exact hmw1.srch_ok
      large_pairs_ok := fun l hl => by
        have hp0 := hmw1.large_pairs_ok l (hcv1 ▸ hcv ▸ hl)
        refine ⟨hp0.1, fun pr hmem => ⟨by rw [hcv, ← hcv1]; exact (hp0.2 pr hmem).1,
          by unfold arenaClauseRefs; rw [hal, ← hal1]; exact (hp0.2 pr hmem).2.1,
          fun ho => absurd (hoom' ▸ ho) (by decide)⟩⟩ }
  exact hPost false h' vs.flags vs.arena wv1 ws1 wso1 m hpr hok'
    (deduceCutCoreInvW_shrink_cut (otfs_cutCore_watches hw hpr hmw') (Nat.le_of_lt hiu))
    (fun hlp => SparseWatchLargePairs0.congr (by cases h1; rfl) (by cases h1; rfl)
      (by cases h1; rfl) rfl rfl rfl (hlp1 hlp))
    (by unfold arenaClauseRefs; rw [hal]) (fun _ _ _ => rfl) (fun h => absurd h (by decide)) hm

public theorem otfs_lits_all_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32} (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (href : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false) :
    let old_sz := arenaClauseSize vs.arena cref.toNat
    cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat ∧ ∀ j < old_sz,
      (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vs.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
  have hwf := hw.arena.refs_wf cref.toNat href; have hal := hok.arena_len_le
  have hwf1 := hwf.1; have hwf2 := hwf.2.2.1; have hwf3 := hwf.2.2.2.1
  have har := hok.arena_len_arr
  have hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  refine ⟨by omega, fun j hj => ?_⟩; have hk_bd : cref.toNat + 3 + j < vs.arena.length := by omega
  have hlt := hw.arena.lits_lt cref.toNat href hng _ (arenaClauseLits_getElem hbd hj ▸
    List.getElem_mem (by rw [arenaClauseLits_length hbd]; exact hj))
  have hcv := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hmv
  rw [List.getElem?_eq_getElem hk_bd, Option.getD_some]; refine ⟨hlt, fun heq => by
    rw [congrArg BitVec.toNat heq,
      show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at hlt; omega⟩

/-! ## 3. Active-Literal Count, Swap & In-Place Shrink Helpers -/

public def otfsActCnt (lvl arena : List (BitVec 32)) (cref j : Nat) : Nat :=
  ((List.range j).drop 2).countP fun q =>
    decide (0 < (lvl[(arena[cref + 3 + q]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
public theorem otfsActCnt_le (lvl arena : List (BitVec 32)) (cref j : Nat) :
    otfsActCnt lvl arena cref j ≤ j - 2 :=
  Nat.le_trans List.countP_le_length (by simp [List.length_drop, List.length_range])
public theorem otfsActCnt_succ {lvl arena : List (BitVec 32)} {cref j : Nat} (hj : 2 ≤ j) :
    otfsActCnt lvl arena cref (j + 1) = otfsActCnt lvl arena cref j +
      if 0 < (lvl[(arena[cref + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat then 1 else 0 := by
  unfold otfsActCnt
  rw [List.range_succ, List.drop_append_of_le_length (by simp [List.length_range]; omega),
    List.countP_append]; simp [List.countP_cons]
public theorem otfsActCnt_mono {lvl arena : List (BitVec 32)} {cref : Nat} :
    ∀ {i j : Nat}, 2 ≤ i → i ≤ j → otfsActCnt lvl arena cref i ≤ otfsActCnt lvl arena cref j := by
  intro i j hi hij; induction hij with
  | refl => exact Nat.le_refl _
  | @step m hm ih => rw [otfsActCnt_succ (Nat.le_trans hi hm)]; omega
public theorem otfsActCnt_two (lvl arena : List (BitVec 32)) (cref : Nat) :
    otfsActCnt lvl arena cref 2 = 0 := by
  simp [otfsActCnt, List.drop_eq_nil_of_le (show (List.range 2).length ≤ 2 by simp)]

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
  have hrs_u := hw.reason_inv_cut idx_u hiu_cut; dsimp only at hrs_u; rw [ht_u, hr_u] at hrs_u
  have hwf := hw.arena.refs_wf cref.toNat hcref; have hcap := hok.arena_cap_lt
  have hal := hok.arena_len_le; unfold dimacsBound at hcap
  have hcr_bd : cref.toNat < 2 ^ 31 - 1 := by
    have := hwf.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun h0 => by
    rw [h0, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at hcr_bd; omega
  have hcr_nb : ¬ ((cref &&& pwBinFlag) ≠ 0#32) := by
    simpa only [Classical.not_not] using (bv32_lt_highbit_iff cref).mp (by omega)
  have hrs_u' := hrs_u hcr_ne; simp only [hcr_nb, ↓reduceIte] at hrs_u'
  intro idx hi hcond v rsn hne hlg heq
  have hp_mem : (vs.trail[idx]?.getD 0#32).toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
    hcond.elim (fun hlt_u => hw.reason_lit_mem_cut idx (Nat.lt_trans hlt_u hiu_cut) hne hlg)
      (fun hlt_lvl => hw.reason_lit_mem_below idx hi hlt_lvl hne hlg)
  rw [heq] at hp_mem; rcases hrs_u'.2.2 _ hp_mem with hpu | ⟨_, hff⟩ | ⟨m, hm, hmeq, _⟩
  · have hne_u : idx ≠ idx_u := hcond.elim (fun _ => by omega) fun hlt_lvl h0 => by
      subst h0; rw [ht_u] at hlt_lvl; exact Nat.ne_of_lt hlt_lvl hlev_u
    exact hne_u (hw.trail_vars_nodup idx idx_u hi hiu_te (by rw [ht_u, hpu]))
  · have hpu_val : vs.values[(vs.trail[idx]?.getD 0#32).toNat]?.getD 0#8 = 1#8 :=
      hw.trail_vals_true idx hi
    rw [hpu_val] at hff; cases hff
  · have hm_te := Nat.lt_trans hm hiu_te
    have hidx_m := hw.trail_vars_nodup idx m hi hm_te (by rw [hmeq, nat_xor1_div2]); subst hidx_m
    have htb := congrArg (fun n => n.testBit 0) hmeq
    rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl] at htb
    cases hb : (vs.trail[idx]?.getD 0#32).toNat.testBit 0 <;> simp [hb] at htb

private theorem arenaScanRefs_mem_ge_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel x, x ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) → pos ≤ x
  | _, 0, _, hx, _ => by simp [arenaScanRefs] at hx
  | pos, fuel + 1, x, hx, hstep => by
    unfold arenaScanRefs at hx; split at hx
    · rename_i hpos; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact Nat.le_refl _
      · have h1 := hstep pos (by unfold arenaScanRefs; simp [hpos])
        have h2 := arenaScanRefs_mem_ge_otfs (arenaNextOff ar alen pos) fuel x hx
          fun q hq => hstep q (by unfold arenaScanRefs; simp [hpos, hq]); omega
    · simp at hx

private theorem arenaScanRefs_disjoint_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ pos fuel r1 r2, r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      (∀ q ∈ arenaScanRefs ar alen pos fuel, q + 3 ≤ arenaNextOff ar alen q) → r1 ≠ r2 →
      (r1 < r2 ∧ arenaNextOff ar alen r1 ≤ r2) ∨ (r2 < r1 ∧ arenaNextOff ar alen r2 ≤ r1)
  | _, 0, _, _, hr1, _, _, _ => by simp [arenaScanRefs] at hr1
  | pos, fuel + 1, r1, r2, hr1, hr2, hstep, hne => by
    unfold arenaScanRefs at hr1 hr2; split at hr1
    · rename_i hpos; have hp_step := hstep pos (by unfold arenaScanRefs; simp [hpos])
      have hsub_step : ∀ q ∈ arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel,
          q + 3 ≤ arenaNextOff ar alen q := fun q hq =>
        hstep q (by unfold arenaScanRefs; simp [hpos, hq])
      have hpos' : pos + 3 ≤ alen := hpos; simp only [hpos', ↓reduceIte, List.mem_cons] at hr1 hr2
      rcases hr1 with rfl | hr1 <;> rcases hr2 with rfl | hr2
      · exact absurd rfl hne
      · have := arenaScanRefs_mem_ge_otfs _ fuel r2 hr2 hsub_step; exact Or.inl ⟨by omega, this⟩
      · have := arenaScanRefs_mem_ge_otfs _ fuel r1 hr1 hsub_step; exact Or.inr ⟨by omega, this⟩
      · exact arenaScanRefs_disjoint_otfs _ fuel r1 r2 hr1 hr2 hsub_step hne
    · simp at hr1

private theorem arenaSkipShrk_hits_sentinel_otfs {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → ar[t]? = some 0xFFFFFFFF#32 → t - p < fuel →
      ∃ t0, p ≤ t0 ∧ t0 ≤ t ∧ arenaSkipShrk ar alen p fuel = t0 + 1 ∧ ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, _, hfl => by omega
  | p, fuel + 1, t, hpt, ht, hsent, hfl => by
    have hplt : p < alen := by omega
    unfold arenaSkipShrk; simp only [hplt, ↓reduceIte]; split
    · rename_i hne; have hpne : p ≠ t := fun heq => by subst heq; simp [hsent] at hne
      obtain ⟨t0, h1, h2, h3, h4⟩ := arenaSkipShrk_hits_sentinel_otfs (ar := ar) (alen := alen)
        (p := p + 1) (fuel := fuel) (t := t) (by omega) ht hsent (by omega)
      exact ⟨t0, by omega, h2, h3, h4⟩
    · rename_i heq; have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none =>
          have : ar.length ≤ p := if h : p < ar.length then by
            rw [List.getElem?_eq_getElem h] at hget; cases hget else by omega
          have : t < ar.length := if h : t < ar.length then h else by
            exfalso; rw [List.getElem?_eq_none (by omega)] at hsent; cases hsent
          omega
        | some v => rw [hget, Option.getD_some] at heq; rw [Classical.byContradiction heq]
      exact ⟨p, Nat.le_refl _, hpt, rfl, hsent_p⟩

private theorem arenaNextOff_hits_sentinel_otfs {ar : List (BitVec 32)} {alen r t : Nat}
    (hr3 : r + 3 ≤ alen) (_hshrk : (ar[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32)
    (ht1 : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t) (ht2 : t < alen)
    (hsent : ar[t]? = some 0xFFFFFFFF#32) :
    ∃ t0, r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ t0 ∧ t0 ≤ t ∧ arenaNextOff ar alen r = t0 + 1 ∧
      ar[t0]? = some 0xFFFFFFFF#32 := by
  have hnot1 : ¬ (r + 3 > alen) := by omega
  have hnot2 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) := by omega
  change ∃ t0, _ ∧ _ ∧ arenaNextOff ar alen r = t0 + 1 ∧ _; unfold arenaNextOff; split
  · exact absurd ‹_› hnot1
  · dsimp only; split
    · exact absurd ‹_› hnot2
    · exact arenaSkipShrk_hits_sentinel_otfs (ar := ar) (alen := alen)
        (p := r + 3 + (ar[r + 2]?.getD 0#32).toNat)
        (fuel := alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) (t := t) ht1 ht2 hsent (by omega)

private theorem arenaSkipShrk_congr_range {ar ar' : List (BitVec 32)} {alen : Nat} :
    ∀ {p fuel : Nat}, (∀ q, p ≤ q → q < p + fuel → ar'[q]? = ar[q]?) →
      arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel
  | _, 0, _ => rfl
  | p, fuel + 1, h => by
    unfold arenaSkipShrk; split
    · rw [h p (Nat.le_refl _) (by omega)]; split <;>
        first | exact arenaSkipShrk_congr_range fun q h1 h2 => h q (by omega) (by omega) | rfl
    · rfl
private theorem arenaSkipShrk_congr_upto {ar ar' : List (BitVec 32)} {alen t0 : Nat}
    (hsent : ar[t0]? = some 0xFFFFFFFF#32) : ∀ {p fuel : Nat}, p ≤ t0 → p + fuel = alen →
    t0 < alen → (∀ q, p ≤ q → q ≤ t0 → ar'[q]? = ar[q]?) →
    arenaSkipShrk ar' alen p fuel = arenaSkipShrk ar alen p fuel
  | _, 0, _, _, _, _ => by omega
  | p, fuel + 1, hp, hfl, ht, h => by
    unfold arenaSkipShrk; split
    · rw [h p (Nat.le_refl _) hp]; split
      · rename_i hne; exact arenaSkipShrk_congr_upto hsent (if hpt : p = t0 then by
          subst hpt; exfalso; simp [hsent] at hne else by omega)
          (by omega) ht fun q h1 => h q (by omega)
      · rfl
    · rfl

private theorem otfs_cutCore_arena_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {cut cut' : Nat}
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
      slices := fun l hl => sparseWatchSliceOk_mono (Nat.le_refl _)
        (fun r hr => hrefs ▸ hr) (fun _ _ _ => rfl) (hw.watches.slices l hl)
      srch_ok := hsrch'
      large_pairs_ok := hpair' }
  have hru := fun idx hi hc => otfs_reason_upd (F_cur := F_cur) (h := h) (h' := h)
    (vs := vs) (ar' := ar') rfl hrefs idx fun hne hbin hm hgb =>
    let hg := hgb_rsn idx hi hc hne hbin hm hgb; ⟨hg.1, fun q hq => (hg.2 q).mp hq⟩
  refine ⟨{ hw.toDeduceOtfsCoreInvW with
      arena := har_inv, arena_nodup := har_nd, watches := hwat'
      reason_inv_below := fun idx hi hlt => hru idx hi (Or.inr hlt) (hw.reason_inv_below idx hi hlt)
      reason_lit_mem_below := fun idx hi hlt hne hlg => by
        have hr := hw.reason_inv_below idx hi hlt hne; dsimp only at hr
        have hn : ¬((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32) := by simpa using hlg
        simp only [hn, ↓reduceIte] at hr
        rw [(hgb_rsn idx hi (Or.inr hlt) hne hlg hr.1 hr.2.1).2 _]
        exact hw.reason_lit_mem_below idx hi hlt hne hlg },
    Nat.le_trans hcut hw.cut_le, fun idx hi => hru idx
      (Nat.lt_of_lt_of_le hi (Nat.le_trans hcut hw.cut_le)) (Or.inl hi)
      (hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hi hcut)), fun idx hi hne hlg => by
      have hr := hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hi hcut) hne; dsimp only at hr
      have hn : ¬((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32) := by simpa using hlg
      simp only [hn, ↓reduceIte] at hr
      rw [(hgb_rsn idx (Nat.lt_of_lt_of_le hi (Nat.le_trans hcut hw.cut_le)) (Or.inl hi)
        hne hlg hr.1 hr.2.1).2 _]
      exact hw.reason_lit_mem_cut idx (Nat.lt_of_lt_of_le hi hcut) hne hlg⟩

private theorem list_swap_perm {α : Type _} [DecidableEq α] {L0 : List α} {i j : Nat}
    {w1 w2 : α} (hi : i < L0.length) (hj : j < L0.length) (hgi : L0[i]? = some w1)
    (hgj : L0[j]? = some w2) : ((L0.set i w2).set j w1).Perm L0 := by
  have hi' : L0[i]'hi = w1 := Option.some.inj (by rw [← List.getElem?_eq_getElem hi]; exact hgi)
  have hj' : L0[j]'hj = w2 := Option.some.inj (by rw [← List.getElem?_eq_getElem hj]; exact hgj)
  by_cases hij : i = j
  · subst hij; rw [List.set_set, ← hi', List.set_getElem_self hi]
  · have hgj' : (L0.set i w2)[j]'(by simp [hj]) = w2 := Option.some.inj (by
      rw [← List.getElem?_eq_getElem (by simp [hj]), List.getElem?_set_ne hij]; exact hgj)
    rw [List.perm_iff_count]; intro a
    rw [List.count_set (by simp [hj]), hgj', List.count_set hi, hi']
    have hci : w1 = a → 1 ≤ L0.count a := fun h =>
      List.count_pos_iff.mpr (h ▸ hi' ▸ List.getElem_mem hi)
    have hcj : w2 = a → 1 ≤ L0.count a := fun h =>
      List.count_pos_iff.mpr (h ▸ hj' ▸ List.getElem_mem hj)
    by_cases ha1 : w1 = a <;> by_cases ha2 : w2 = a <;> simp_all <;> omega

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
  have hwf1 := hwf.1; have hwf2 := hwf.2.2.1; have hwf3 := hwf.2.2.2.1
  have hpi : cref + 3 + i < vs.arena.length := by omega
  have hpj : cref + 3 + j < vs.arena.length := by omega
  have har_len' : ar'.length = vs.arena.length := by simp [ar']
  have houtside : ∀ p, (p ≠ cref + 3 + i ∧ p ≠ cref + 3 + j) → ar'[p]? = vs.arena[p]? :=
    fun p ⟨hp1, hp2⟩ => by
      dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hp2), List.getElem?_set_ne (Ne.symm hp1)]
  have hdisj : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      (cref + 3 + i < r ∨ arenaNextOff vs.arena h.arena_len.toNat r ≤ cref + 3 + i) ∧
      (cref + 3 + j < r ∨ arenaNextOff vs.arena h.arena_len.toNat r ≤ cref + 3 + j) ∧
      (r < cref ∨ arenaNextOff vs.arena h.arena_len.toNat cref ≤ r) := fun r hr hne => by
    rcases arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat r cref hr href (fun q hq => by
      have h1 := (hw.arena.refs_wf q hq).1; have h2 := (hw.arena.refs_wf q hq).2.2.1
      omega) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inl h1⟩
    · exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inr h2⟩
  have hout_r : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref → ∀ q, r ≤ q →
      q < arenaNextOff vs.arena h.arena_len.toNat r → q ≠ cref + 3 + i ∧ q ≠ cref + 3 + j :=
    fun r hr hne q _ _ => let hd := hdisj r hr hne
      ⟨by rcases hd.1 with h1 | h2 <;> omega, by rcases hd.2.1 with h1 | h2 <;> omega⟩
  have hnext : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr; by_cases hrc : r = cref
    · subst hrc; refine arenaNextOff_congr_block (houtside _ ⟨by omega, by omega⟩)
        (houtside _ ⟨by omega, by omega⟩) fun k hk1 _ => by
          have hk1' : r + 3 + arenaClauseSize vs.arena r ≤ k := hk1
          exact houtside _ ⟨by omega, by omega⟩
    · have hwf_r := hw.arena.refs_wf r hr; have hr1 := hwf_r.1
      have hr2 := hwf_r.2.2.1; have hr3 := hwf_r.2.2.2.1
      refine arenaNextOff_congr_block (houtside _ (hout_r r hr hrc r (by omega) (by omega)))
        (houtside _ (hout_r r hr hrc (r + 2) (by omega) (by omega)))
        fun k _ _ => houtside _ (hout_r r hr hrc k (by omega) (by omega))
  have hrefs_eq : arenaClauseRefs h ar' = arenaClauseRefs h vs.arena :=
    arenaScanRefs_congr 0 h.arena_len.toNat hnext
  have hsz_c : arenaClauseSize ar' cref = arenaClauseSize vs.arena cref := by
    unfold arenaClauseSize; rw [houtside _ ⟨by omega, by omega⟩]
  have hgb_c : arenaClauseGarb ar' cref = arenaClauseGarb vs.arena cref := by
    unfold arenaClauseGarb arenaHdr; rw [houtside _ ⟨by omega, by omega⟩]
  have hperm_c : (arenaClauseLits ar' cref).Perm (arenaClauseLits vs.arena cref) := by
    let s0 := (vs.arena.drop (cref + 3)).take (arenaClauseSize vs.arena cref)
    let s1 := (ar'.drop (cref + 3)).take (arenaClauseSize ar' cref)
    have hlen0 : s0.length = arenaClauseSize vs.arena cref := by simp [s0]; omega
    have hlen1 : s1.length = arenaClauseSize vs.arena cref := by simp [s1, har_len', hsz_c]; omega
    have hs1_eq : s1 = (s0.set i w2).set j w1 := by
      refine List.ext_getElem (by simp [hlen0, hlen1]) fun k hk1 hk2 => ?_
      have hks : k < arenaClauseSize vs.arena cref := hlen1 ▸ hk1
      rw [show s1[k]'hk1 = ar'[cref + 3 + k]'(by rw [har_len']; omega) by
        simp only [s1, List.getElem_take, List.getElem_drop]]
      by_cases hkj : k = j
      · subst hkj; have hl : ar'[cref + 3 + k]'(by rw [har_len']; omega) = w1 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem (by rw [har_len']; omega)]
          dsimp only [ar']; rw [List.getElem?_set_self (by simp; omega)])
        exact hl.trans (Option.some.inj (by rw [← List.getElem?_eq_getElem hk2,
          List.getElem?_set_self (by simp [hlen0]; exact hks)])).symm
      · by_cases hki : k = i
        · subst hki; have hl : ar'[cref + 3 + k]'(by rw [har_len']; omega) = w2 :=
            Option.some.inj (by
              rw [← List.getElem?_eq_getElem (by rw [har_len']; omega)]
              dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hpi])
          exact hl.trans (Option.some.inj (by rw [← List.getElem?_eq_getElem hk2,
            List.getElem?_set_ne (by omega), List.getElem?_set_self (hlen0 ▸ hks)])).symm
        · have hl : ar'[cref + 3 + k]'(by rw [har_len']; omega) =
              vs.arena[cref + 3 + k]'(by omega) := Option.some.inj (by
            rw [← List.getElem?_eq_getElem (by rw [har_len']; omega),
              ← List.getElem?_eq_getElem (by omega : cref + 3 + k < vs.arena.length)]
            exact houtside (cref + 3 + k) ⟨by omega, by omega⟩)
          rw [hl, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          simp only [s0, List.getElem_take, List.getElem_drop]
    have hsi : s0[i]? = some w1 := by
      simp only [s0, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop, w1,
        List.getElem?_eq_getElem hpi, Option.getD_some]
    have hsj : s0[j]? = some w2 := by
      simp only [s0, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop, w2,
        List.getElem?_eq_getElem hpj, Option.getD_some]
    have hps := list_swap_perm (hlen0 ▸ hi) (hlen0 ▸ hj) hsi hsj
    rw [← hs1_eq] at hps; simpa [arenaClauseLits, s1, s0] using hps.map BitVec.toNat
  have hother : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr hne => by
    have hwf_r := hw.arena.refs_wf r hr; have hr1 := hwf_r.1
    have hr2 := hwf_r.2.2.1; have hr3 := hwf_r.2.2.2.1
    have ho : ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs.arena r → ar'[q]? = vs.arena[q]? :=
      fun q h1 h2 => houtside q (hout_r r hr hne q h1 (by omega))
    have hsz : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize; rw [ho (r + 2) (by omega) (by omega)]
    exact ⟨hsz, by unfold arenaClauseGarb arenaHdr; rw [ho r (by omega) (by omega)],
      arenaClauseLits_congr hsz (by omega) (by rw [har_len']; omega) fun k _ =>
        ho (r + 3 + k) (by omega) (by omega)⟩
  have hmem := fun l => hperm_c.mem_iff (a := l); have har_inv : ArenaClausesInv F_cur h ar' := {
      len_ok := hw.arena.len_ok, refs_wf := fun r hr => by
        rw [hrefs_eq] at hr; rw [hnext r hr]; by_cases hrc : r = cref
        · subst hrc; rw [hsz_c]; exact hw.arena.refs_wf r hr
        · rw [(hother r hr hrc).1]; exact hw.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs_eq] at hr; have hwf_r := hw.arena.refs_wf r hr
        have hr1 := hwf_r.1; have hr2 := hwf_r.2.2.1; have hr3 := hwf_r.2.2.2.1
        have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; by_cases hrc : r = cref
          · subst hrc; rwa [houtside r ⟨by omega, by omega⟩] at hsh
          · rwa [houtside r (hout_r r hr hrc r (by omega) (by omega))] at hsh
        obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh0
        obtain ⟨t0, ht0_1, ht0_2, _, ht0_s⟩ := arenaNextOff_hits_sentinel_otfs hr1 hsh0 ht1 ht2 hts
        have hsz_r := if hrc : r = cref then hrc ▸ hsz_c else (hother r hr hrc).1
        have hne_ij : t0 ≠ cref + 3 + i ∧ t0 ≠ cref + 3 + j := if hrc : r = cref then
          ⟨by subst hrc; change r + 3 + arenaClauseSize vs.arena r ≤ t0 at ht0_1; omega,
           by subst hrc; change r + 3 + arenaClauseSize vs.arena r ≤ t0 at ht0_1; omega⟩
          else hout_r r hr hrc t0 (by omega) (by omega)
        exact ⟨t0, hsz_r ▸ ht0_1, by omega, by rw [houtside t0 hne_ij]; exact ht0_s⟩
      lits_lt := fun r hr hng l hl => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref
        · subst hrc; exact hw.arena.lits_lt r hr (hgb_c ▸ hng) l ((hmem l).mp hl)
        · have ho := hother r hr hrc; exact hw.arena.lits_lt r hr (ho.2.1 ▸ hng) l (ho.2.2 ▸ hl)
      entails := fun r hr hng => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref
        · subst hrc; exact entails_of_mem_or_false (hw.arena.entails r hr (hgb_c ▸ hng)) fun l hl =>
            Or.inl ((hmem l).mpr hl)
        · have ho := hother r hr hrc; rw [ho.2.1] at hng; exact ho.2.2 ▸ hw.arena.entails r hr hng }
  have har_nd : ArenaVarsNodup h ar' := fun r hr hng => by
    rw [hrefs_eq] at hr; by_cases hrc : r = cref
    · subst hrc; exact (hperm_c.map (· / 2)).nodup_iff.mpr (hw.arena_nodup r hr (hgb_c ▸ hng))
    · have ho := hother r hr hrc; rw [ho.2.1] at hng; rw [ho.2.2]; exact hw.arena_nodup r hr hng
  have hsrch_upd : arenaLargeSrchOk (arenaClauseRefs h ar') ar' := fun r hr hng => by
    rw [hrefs_eq] at hr
    by_cases hrc : r = cref
    · subst hrc
      have h0_eq := houtside r ⟨by omega, by omega⟩
      have h1_eq := houtside (r + 1) ⟨by omega, by omega⟩
      have h2_eq := houtside (r + 2) ⟨by omega, by omega⟩
      have hng_vs : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        rwa [h0_eq] at hng
      have hs0 := hw.watches.srch_ok r hr hng_vs
      rwa [h1_eq, h2_eq]
    · have _ho := hother r hr hrc
      have hwf_r := hw.arena.refs_wf r hr; have hr2 := hwf_r.2.2.1
      have h0_eq := houtside r (hout_r r hr hrc r (by omega) (by omega))
      have h1_eq := houtside (r + 1) (hout_r r hr hrc (r + 1) (by omega) (by omega))
      have h2_eq := houtside (r + 2) (hout_r r hr hrc (r + 2) (by omega) (by omega))
      have hng_vs : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        rwa [h0_eq] at hng
      have hs0 := hw.watches.srch_ok r hr hng_vs
      rwa [h1_eq, h2_eq]
  have hpair_upd : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs h ar') ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) :=
    fun l hl =>
      let hp := hw.watches.large_pairs_ok l hl
      ⟨hp.1, fun pr hmem => ⟨(hp.2 pr hmem).1, hrefs_eq ▸ (hp.2 pr hmem).2.1,
        fun ho => absurd ho hoom⟩⟩
  refine ⟨otfs_cutCore_arena_upd hw (Nat.le_refl _) hrefs_eq har_inv har_nd hsrch_upd hpair_upd
      (fun idx _ _ _ _ hm hgb => ?_), hrefs_eq, hsz_c, hgb_c, hperm_c, hother⟩
  by_cases hrc : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = cref
  · exact ⟨hrc ▸ hgb_c.trans (hrc ▸ hgb), fun q => hrc ▸ hmem q⟩
  · have ho := hother _ hm hrc; exact ⟨ho.2.1.trans hgb, fun q => ho.2.2 ▸ Iff.rfl⟩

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
  have h3 : cref.toNat + 3 < vs.arena.length := by omega
  have h4 : cref.toNat + 4 < vs.arena.length := by omega
  rcases hs01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ha1 : ar1 = vs.arena := by
      dsimp only [ar1]; rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4,
        Option.getD_some, Option.getD_some, List.set_getElem_self, List.set_getElem_self]
    have hv1 : vs1 = vs := by cases vs; simp [vs1, ha1]
    refine ⟨hv1 ▸ hw, hv1 ▸ hok, ha1 ▸ rfl, ha1 ▸ rfl, ha1 ▸ hng, fun _ _ => ha1 ▸ rfl, ?_, ?_⟩
    · rw [ha1, List.getElem?_eq_getElem h3, Option.getD_some]
    · rw [ha1, List.getElem?_eq_getElem h4, Option.getD_some]
  · obtain ⟨hw1, hrefs1, hsz1, hng1, _, _⟩ :=
      otfs_swapCl_preserves_cutCore hw hoom (har_len ▸ hal) hcref (i := 0) (j := 1)
        (by omega) (by omega)
    have hok1 : OtfsLargeOk h vs1 := otfsLargeOk_with hok (otfsLargeHdrPres_refl h) hok.wlen_le
      (by rw [List.length_set, List.length_set, har_len]) hok.level_len hok.flags_len
      hok.watch_vec_len hok.watch_stk_len hok.wsort_len
    refine ⟨hw1, hok1, hrefs1, hsz1, hng1.trans hng, fun q hq => by
        dsimp only [ar1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
      by dsimp only [ar1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self h3],
      by dsimp only [ar1]; rw [List.getElem?_set_self (by simp [h4])]⟩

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
  have h4 : cref.toNat + 4 < vs.arena.length := by omega
  obtain ⟨hw', hrefs', hsz', hng', hperm', _⟩ :=
    otfs_swapCl_preserves_cutCore hw hoom (har_len ▸ hal) hcref (i := 1) (j := bp)
      (by omega) hbp_lt
  have hok' : OtfsLargeOk h vs' := otfsLargeOk_with hok (otfsLargeHdrPres_refl h) hok.wlen_le
    (by rw [List.length_set, List.length_set, har_len]) hok.level_len hok.flags_len
    hok.watch_vec_len hok.watch_stk_len hok.wsort_len
  refine ⟨hw', hok', hrefs', hsz', hng'.trans hng, hperm', ?_⟩
  dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self h4]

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
  have hwf1 := hwf.1; have hwf2 := hwf.2.2.1; have hwf3 := hwf.2.2.2.1
  have hnsz32 : nsz < 2 ^ 32 := by
    have : arenaClauseSize vs.arena cref < 2 ^ 32 := (vs.arena[cref + 2]?.getD 0#32).isLt; omega
  have hsz_c : arenaClauseSize ar' cref = nsz := by
    unfold arenaClauseSize; rw [hsz', Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hhdr_c : arenaHdr ar' cref = if (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 then
      arenaHdr vs.arena cref ||| 0x00800000#32 else arenaHdr vs.arena cref := by
    conv => lhs; unfold arenaHdr; rw [hhdr', Option.getD_some]
  have hsh_c : (arenaHdr ar' cref &&& 0x00800000#32) ≠ 0#32 := by
    rw [hhdr_c]; by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 <;>
      simp only [hsh0, ↓reduceIte] <;> first | exact (bv32_or_shrk_bits _).2 | exact hsh0
  have hgb_c : arenaClauseGarb ar' cref = false := by
    unfold arenaClauseGarb; rw [hhdr_c]
    by_cases hsh0 : (arenaHdr vs.arena cref &&& 0x00800000#32) = 0#32 <;>
      simp only [hsh0, ↓reduceIte]
    · have h1 := (bv32_or_shrk_bits (arenaHdr vs.arena cref)).1
      change (arenaHdr vs.arena cref ||| phShrk) &&& phGarb = _ at h1
      change ((arenaHdr vs.arena cref ||| phShrk) &&& phGarb != 0#32) = false; rw [h1]; exact hng
    · exact hng
  have hdisj : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      (r < cref ∧ arenaNextOff vs.arena h.arena_len.toNat r ≤ cref) ∨
      (cref < r ∧ arenaNextOff vs.arena h.arena_len.toNat cref ≤ r) := fun r hr hne =>
    arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat r cref hr href (fun q hq => by
      have := (hw.arena.refs_wf q hq).1; have := (hw.arena.refs_wf q hq).2.2.1; omega) hne
  have hnext : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr; have hwf_r := hw.arena.refs_wf r hr
    have hr1 := hwf_r.1; have hr2 := hwf_r.2.2.1; have hr3 := hwf_r.2.2.2.1
    by_cases hrc : r = cref
    · subst hrc; unfold arenaNextOff
      have hskip : ∀ p fuel, r + 3 + nsz ≤ p → p ≤ r + 3 + arenaClauseSize vs.arena r - 1 →
          (∀ j, nsz ≤ j → j < arenaClauseSize vs.arena r - 1 → p ≤ r + 3 + j →
            ar'[r + 3 + j]? = vs.arena[r + 3 + j]?) →
          fuel = h.arena_len.toNat - p → arenaSkipShrk ar' h.arena_len.toNat p fuel =
          if (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32 then r + 3 + arenaClauseSize vs.arena r
          else arenaSkipShrk vs.arena h.arena_len.toNat (r + 3 + arenaClauseSize vs.arena r)
              (h.arena_len.toNat - (r + 3 + arenaClauseSize vs.arena r)) := by
        intro p fuel; induction fuel generalizing p with
        | zero => intro _ _ _ _; omega
        | succ f ih =>
          intro hp1 hp2 hpad hfl; conv => lhs; unfold arenaSkipShrk
          simp only [show p < h.arena_len.toNat by omega, ↓reduceIte]
          have hsent_n : vs.arena[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            have ho_lt : p < vs.arena.length := by omega
            have hbd_r : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by omega
            have hlt := hw.arena.lits_lt r href hng _ (arenaClauseLits_getElem hbd_r
              (j := p - (r + 3)) (by omega) ▸
              List.getElem_mem (by rw [arenaClauseLits_length hbd_r]; omega))
            rw [show vs.arena[r + 3 + (p - (r + 3))]'(by omega) = vs.arena[p]'ho_lt by
              congr 1; omega] at hlt
            have hcv := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hmv
            rw [List.getElem?_eq_getElem ho_lt, Option.getD_some]; intro hff
            rw [hff, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at hlt; omega
          by_cases hpend : p < r + 3 + arenaClauseSize vs.arena r - 1
          · have har_eq : ar'[p]? = vs.arena[p]? := by
              have heq := hpad (p - (r + 3)) (by omega) (by omega) (by omega)
              rwa [show r + 3 + (p - (r + 3)) = p by omega] at heq
            simp only [har_eq, hsent_n, ne_eq, not_false_eq_true, ↓reduceIte]
            exact ih (p + 1) (by omega) (by omega)
              (fun j hj1 hj2 _ => hpad j hj1 hj2 (by omega)) (by omega)
          · have hpend_eq : p = r + 3 + arenaClauseSize vs.arena r - 1 := by omega
            by_cases hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32
            · simp only [hpend_eq ▸ hlast_sent hsh0, Option.getD_some, ne_eq, not_true_eq_false,
                ↓reduceIte, hsh0]; omega
            · simp only [hpend_eq ▸ hlast_keep hsh0, hsent_n, ne_eq, not_false_eq_true, ↓reduceIte,
                hsh0]; rw [show p + 1 = r + 3 + arenaClauseSize vs.arena r by omega,
                show f = h.arena_len.toNat - (r + 3 + arenaClauseSize vs.arena r) by omega]
              exact arenaSkipShrk_congr_range fun q hq _ => hout q (Or.inr hq)
      have hskip_res := hskip (r + 3 + nsz) (h.arena_len.toNat - (r + 3 + nsz)) (Nat.le_refl _)
        (by omega) (fun j _ _ _ => hpad_ne j (by omega) (by omega)) rfl
      have hn1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
      have hn2 : ¬ (r + 3 + nsz > h.arena_len.toNat) := by omega
      have hn2' : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
        change ¬ (r + 3 + arenaClauseSize vs.arena r > h.arena_len.toNat); omega
      have hsh_c' : (ar'[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh_c
      conv =>
        lhs; unfold arenaNextOff; rw [ite_eq_right hn1]; dsimp only
        rw [show (ar'[r + 2]?.getD 0#32).toNat = nsz from hsz_c, ite_eq_right hn2,
          ite_eq_left hsh_c', hskip_res]
      conv =>
        rhs; unfold arenaNextOff; rw [ite_eq_right hn1]; dsimp only; rw [ite_eq_right hn2']
      by_cases hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32
      · have hsh0' : ¬ ((vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32) := fun hc => hc hsh0
        rw [ite_eq_left hsh0, ite_eq_right hsh0']; rfl
      · have hsh0' : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh0
        rw [ite_eq_right hsh0, ite_eq_left hsh0']; rfl
    · have hout_r : ∀ q, r ≤ q → q < arenaNextOff vs.arena h.arena_len.toNat r →
          ar'[q]? = vs.arena[q]? := fun q _ _ => (hdisj r hr hrc).elim
        (fun _ => hout q (Or.inl (by omega))) (fun _ => hout q (Or.inr (by omega)))
      by_cases hsh_r : (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32
      · exact arenaNextOff_congr_block (hout_r r (by omega) (by omega))
          (hout_r (r + 2) (by omega) (by omega)) fun k _ _ => hout_r k (by omega) (by omega)
      · obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh_r
        obtain ⟨t0, ht0_1, ht0_2, _, ht0_s⟩ := arenaNextOff_hits_sentinel_otfs hr1 hsh_r ht1 ht2 hts
        have h0_eq := hout_r r (by omega) (by omega)
        have h2_eq := hout_r (r + 2) (by omega) (by omega)
        have hsh_ar' : ((ar'[r]?.getD 0#32) &&& 0x00800000#32) ≠ 0#32 := h0_eq ▸ hsh_r
        have hsh_r' : ((vs.arena[r]?.getD 0#32) &&& 0x00800000#32) ≠ 0#32 := hsh_r
        unfold arenaNextOff; have hn1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
        have hn2 : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
          unfold arenaClauseSize at hr2; omega
        conv => lhs; simp only [hn1, h2_eq, hn2, eq_true hsh_ar', ↓reduceIte]
        conv => rhs; simp only [hn1, hn2, eq_true hsh_r', ↓reduceIte]
        refine arenaSkipShrk_congr_upto ht0_s (by unfold arenaClauseSize at hr2; omega)
          (by unfold arenaClauseSize at hr2; omega) (Nat.lt_of_le_of_lt ht0_2 ht2) fun q h1 _ =>
          hout_r q (by omega) (by omega)
  have hrefs_eq : arenaClauseRefs h ar' = arenaClauseRefs h vs.arena :=
    arenaScanRefs_congr 0 h.arena_len.toNat hnext
  have hother : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := fun r hr hne => by
    have hwf_r := hw.arena.refs_wf r hr; have hr1 := hwf_r.1
    have hr2 := hwf_r.2.2.1; have hr3 := hwf_r.2.2.2.1
    have ho : ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs.arena r → ar'[q]? = vs.arena[q]? :=
      fun q _ _ => (hdisj r hr hne).elim (fun _ => hout q (Or.inl (by omega)))
        (fun _ => hout q (Or.inr (by omega)))
    have hsz_r : arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
      unfold arenaClauseSize; rw [ho (r + 2) (by omega) (by omega)]
    exact ⟨hsz_r, by unfold arenaClauseGarb arenaHdr; rw [ho r (by omega) (by omega)],
      arenaClauseLits_congr hsz_r (by omega) (by rw [hlen']; omega) fun k _ =>
        ho (r + 3 + k) (by omega) (by omega)⟩
  have hgb_rsn : ∀ idx < h.trail_end.toNat, (idx < cut' ∨
        (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena → arenaClauseGarb vs.arena rsn.toNat = false →
      arenaClauseGarb ar' rsn.toNat = false ∧
      ∀ q, q ∈ arenaClauseLits ar' rsn.toNat ↔ q ∈ arenaClauseLits vs.arena rsn.toNat :=
    fun idx hi hcond hne hlg hrm hgb0 => let ho := hother _ hrm (hunused idx hi hcond hne hlg)
      ⟨ho.2.1.trans hgb0, fun q => ho.2.2 ▸ Iff.rfl⟩
  have har_inv : ArenaClausesInv F_cur h ar' := {
      len_ok := hw.arena.len_ok, refs_wf := fun r hr => by
        rw [hrefs_eq] at hr; rw [hnext r hr]; by_cases hrc : r = cref
        · subst hrc; rw [hsz_c]; have := hw.arena.refs_wf r hr; omega
        · rw [(hother r hr hrc).1]; exact hw.arena.refs_wf r hr
      shrk_term := fun r hr hsh => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref
        · subst hrc; have hwf_r := hw.arena.refs_wf r hr
          by_cases hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32
          · exact ⟨r + 3 + arenaClauseSize vs.arena r - 1, hsz_c ▸ by omega, by omega,
              hlast_sent hsh0⟩
          · obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh0
            exact ⟨t, hsz_c ▸ by omega, ht2, by rw [hout t (Or.inr ht1)]; exact hts⟩
        · have ho := hother r hr hrc; have hwf_r := hw.arena.refs_wf r hr
          have h1 := hwf_r.1; have h2 := hwf_r.2.2.1; have h3' := hwf_r.2.2.2.1
          have har_r : ∀ q, q = r ∨ (r + 3 + arenaClauseSize vs.arena r ≤ q ∧
                q < arenaNextOff vs.arena h.arena_len.toNat r) → ar'[q]? = vs.arena[q]? :=
            fun q hq => (hdisj r hr hrc).elim
              (fun _ => hout q (Or.inl (by rcases hq with rfl | ⟨_, _⟩ <;> omega)))
              (fun _ => hout q (Or.inr (by rcases hq with rfl | ⟨_, _⟩ <;> omega)))
          have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
            unfold arenaHdr at hsh ⊢; rwa [har_r r (Or.inl rfl)] at hsh
          obtain ⟨t, ht1, ht2, hts⟩ := hw.arena.shrk_term r hr hsh0
          obtain ⟨t0, ht0_1, _, _, ht0_s⟩ := arenaNextOff_hits_sentinel_otfs h1 hsh0 ht1 ht2 hts
          exact ⟨t0, ho.1 ▸ ht0_1, by omega, har_r t0 (Or.inr ⟨ht0_1, by omega⟩) ▸ ht0_s⟩
      lits_lt := fun r hr hng' l hl => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref
        · subst hrc; exact hlits_lt l hl
        · have ho := hother r hr hrc; exact hw.arena.lits_lt r hr (ho.2.1 ▸ hng') l (ho.2.2 ▸ hl)
      entails := fun r hr hng' => by
        rw [hrefs_eq] at hr; by_cases hrc : r = cref
        · subst hrc; exact hent
        · have ho := hother r hr hrc; rw [ho.2.1] at hng'
          exact ho.2.2 ▸ hw.arena.entails r hr hng' }
  have har_nd : ArenaVarsNodup h ar' := fun r hr hng' => by
    rw [hrefs_eq] at hr; by_cases hrc : r = cref
    · subst hrc; exact hnodup
    · have ho := hother r hr hrc; rw [ho.2.1] at hng'; rw [ho.2.2]; exact hw.arena_nodup r hr hng'
  have hsrch_upd : arenaLargeSrchOk (arenaClauseRefs h ar') ar' := fun r hr hng' => by
    rw [hrefs_eq] at hr
    by_cases hrc : r = cref
    · subst hrc
      change 2 ≤ (ar'[r + 1]?.getD 0#32).toNat ∧
        (ar'[r + 1]?.getD 0#32).toNat < arenaClauseSize ar' r
      rw [hsrch_c, hsz_c, Option.getD_some, show (2#32 : BitVec 32).toNat = 2 from rfl]
      exact ⟨Nat.le_refl 2, h3⟩
    · have ho := hother r hr hrc; have hwf_r := hw.arena.refs_wf r hr
      have h1 := hwf_r.1; have h2 := hwf_r.2.2.1; have h3' := hwf_r.2.2.2.1
      have h0_eq : ar'[r]? = vs.arena[r]? :=
        (hdisj r hr hrc).elim (fun _ => hout r (Or.inl (by omega)))
          (fun _ => hout r (Or.inr (by omega)))
      have h1_eq : ar'[r + 1]? = vs.arena[r + 1]? :=
        (hdisj r hr hrc).elim (fun _ => hout (r + 1) (Or.inl (by omega)))
          (fun _ => hout (r + 1) (Or.inr (by omega)))
      have h2_eq : ar'[r + 2]? = vs.arena[r + 2]? :=
        (hdisj r hr hrc).elim (fun _ => hout (r + 2) (Or.inl (by omega)))
          (fun _ => hout (r + 2) (Or.inr (by omega)))
      have hng_vs : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        rwa [h0_eq] at hng'
      have hs0 := hw.watches.srch_ok r hr hng_vs
      rwa [h1_eq, h2_eq]
  have hpair_upd : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs h ar') ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) :=
    fun l hl =>
      let hp := hw.watches.large_pairs_ok l hl
      ⟨hp.1, fun pr hmem => ⟨(hp.2 pr hmem).1, hrefs_eq ▸ (hp.2 pr hmem).2.1,
        fun ho => absurd ho hoom⟩⟩
  exact ⟨otfs_cutCore_arena_upd hw hcut hrefs_eq har_inv har_nd hsrch_upd hpair_upd hgb_rsn,
    hrefs_eq, hsz_c, hgb_c, hother⟩

private theorem otfs_pw_lt_map_nodup {α : Type} (f : Nat → α) (bd : Nat)
    (hinj : ∀ p1 p2, p1 < bd → p2 < bd → f p1 = f p2 → p1 = p2) :
    ∀ l : List Nat, l.Pairwise (· < ·) → (∀ p ∈ l, p < bd) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | p :: l, hpw, hlt => by
    rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, otfs_pw_lt_map_nodup f bd hinj l hpw.2 fun q hq =>
      hlt q (List.mem_cons_of_mem _ hq)⟩; obtain ⟨q, hq, hfeq⟩ := List.mem_map.mp hm
    have heq := hinj q p (hlt q (List.mem_cons_of_mem _ hq)) (hlt p List.mem_cons_self) hfeq
    have := hpw.1 q hq; omega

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
  have har_len := hok.arena_len_arr; have hal := hok.arena_len_le
  have har2_len := hok2.arena_len_arr
  have hold_bd : cref.toNat + 3 + old_sz ≤ vs.arena.length := by omega
  have hnsz_s2 : nsz < arenaClauseSize vs2.arena cref.toNat := hsz2.symm ▸ hnsz_lt
  have hnsz32 : nsz < 2 ^ 32 := Nat.lt_trans hnsz_lt (vs.arena[cref.toNat + 2]?.getD 0#32).isLt
  have hlits_rw : arenaClauseLits vs.arena cref.toNat =
      (List.range old_sz).map fun p => (vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat := by
    have htake : (vs.arena.drop (cref.toNat + 3)).take old_sz =
        (List.range old_sz).map fun p => vs.arena[cref.toNat + 3 + p]?.getD 0#32 :=
      List.ext_getElem (by simp; omega) fun k _ hk2 => by
        simp only [List.length_map, List.length_range] at hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    unfold arenaClauseLits
    change ((vs.arena.drop (cref.toNat + 3)).take old_sz).map BitVec.toNat = _
    rw [htake, List.map_map]; rfl
  have hszv : arenaClauseSize ar3 cref.toNat = nsz := by
    unfold arenaClauseSize; rw [hsz3, Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hlits_map : arenaClauseLits ar3 cref.toNat =
      origMap.map fun p => (vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat := by
    have htake3 : (ar3.drop (cref.toNat + 3)).take nsz =
        origMap.map fun p => vs.arena[cref.toNat + 3 + p]?.getD 0#32 :=
      List.ext_getElem (by simp [har3_len, hlen_map]; rw [← har2_len]; omega) fun k _ hk2 => by
        simp only [List.length_map, hlen_map] at hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
        have hmp_lt := hlt_map _ (List.getElem_mem (by omega : k < origMap.length))
        have hm := hmap_eq k hk2
        have hbo : cref.toNat + 3 + origMap[k] < vs.arena.length := by omega
        rw [List.getElem?_eq_getElem (by rw [har3_len, ← har2_len]; omega),
          List.getElem?_eq_getElem (by omega : k < origMap.length), Option.getD_some,
          List.getElem?_eq_getElem hbo] at hm
        exact (Option.some.inj hm).trans (by rw [List.getElem?_eq_getElem hbo, Option.getD_some])
    unfold arenaClauseLits; rw [hszv, htake3, List.map_map]; rfl
  have hinj_old : ∀ p1 p2, p1 < old_sz → p2 < old_sz →
      (vs.arena[cref.toNat + 3 + p1]?.getD 0#32).toNat / 2 =
      (vs.arena[cref.toNat + 3 + p2]?.getD 0#32).toNat / 2 → p1 = p2 := by
    have hnd_r := hw.arena_nodup cref.toNat hcref hng; rw [hlits_rw, List.map_map] at hnd_r
    have hget := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hnd_r); intro p1 p2 hp1 hp2 heq
    exact Classical.byContradiction fun hne => (Nat.lt_or_gt_of_ne hne).elim
      (fun h => hget p1 p2 (by simp; omega) (by simp; omega) h (by simpa using heq))
      (fun h => hget p2 p1 (by simp; omega) (by simp; omega) h (by simpa using heq.symm))
  have hlits_sub : ∀ l ∈ arenaClauseLits ar3 cref.toNat,
      l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat := fun l hl => by
    rw [hlits_map, List.mem_map] at hl; obtain ⟨p, hp_in, rfl⟩ := hl; have hp_lt := hlt_map p hp_in
    refine ⟨fun heq => ?_, by rw [hlits_rw, List.mem_map]; exact ⟨p, List.mem_range.mpr hp_lt, rfl⟩⟩
    rcases h01 with ⟨_, hu4, _, h1no⟩ | ⟨_, hu3, _, h0no⟩
    · exact h1no (hinj_old p 1 hp_lt (by omega) (by rw [heq, hu4]) ▸ hp_in)
    · exact h0no (hinj_old p 0 hp_lt (by omega) (by rw [heq, hu3]) ▸ hp_in)
  have hlits_lt' : ∀ l ∈ arenaClauseLits ar3 cref.toNat, l < 2 * h.cur_vars.toNat :=
    fun l hl => hw.arena.lits_lt cref.toNat hcref hng l (hlits_sub l hl).2
  have hnodup' : ((arenaClauseLits ar3 cref.toNat).map (· / 2)).Nodup := by
    rw [hlits_map, List.map_map]; exact otfs_pw_lt_map_nodup _ old_sz hinj_old origMap hpw hlt_map
  have hent' : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar3 cref.toNat)) := by
    refine entails_of_mem_or_false hent_f fun l hl => Or.inl ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hl; obtain ⟨hl_mem, hne_u, hcond⟩ := hl
    rw [hlits_rw, List.mem_map] at hl_mem; obtain ⟨p, hp_r, rfl⟩ := hl_mem
    have hp_lt := List.mem_range.mp hp_r; have hp_in : p ∈ origMap := by
      rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
      · obtain rfl : p = 0 := by omega
        rcases h01 with ⟨_, _, h0, _⟩ | ⟨_, hu3, _, _⟩
        · exact h0
        · exact absurd (congrArg BitVec.toNat hu3) hne_u
      · rcases h01 with ⟨_, hu4, _, _⟩ | ⟨_, _, h1, _⟩
        · exact absurd (congrArg BitVec.toNat hu4) hne_u
        · exact h1
      · refine hcov p (by omega) hp_lt ?_; rcases hcond with hpos | hl3 | hl4
        · exact hpos
        · have := hinj_old p 0 hp_lt (by omega) (by rw [hl3]); omega
        · have := hinj_old p 1 hp_lt (by omega) (by rw [hl4]); omega
    rw [hlits_map, List.mem_map]; exact ⟨p, hp_in, rfl⟩
  have hna := otfs_nonactive_on_trail hok2 hw2 hiu_cut hiu_te (htrl2 ▸ ht_u) (hrsns2 ▸ hr_u)
    (hlvl2 ▸ hlev_u) hcref2
  obtain ⟨hw3, hrefs3, hsz_3, hng_3, _⟩ := otfs_inPlaceShrink_preserves_cutCore hw2 hoom hok2
    (Nat.le_of_lt hiu_cut) hcref2 hng2 hnsz3 hnsz_s2 (by rw [har3_len, har2_len]) hhdr3 hsrch3 hsz3
    (fun j hj1 hj2 => hpad_ne j hj1 (by simpa [hsz2] using hj2)) (by simpa [hsz2] using hlast_sent)
    (by simpa [hsz2] using hlast_keep) (fun i hi => hout i (by simpa [hsz2] using hi))
    hlits_lt' hnodup' hent' hna
  have hcref3 : cref.toNat ∈ arenaClauseRefs h ar3 := hrefs3 ▸ hcref2
  have har3_l0 : ar3[cref.toNat + 3]? = some l0 := by
    rw [hmap_eq 0 (by omega)]; rcases origMap with _ | ⟨a, tl⟩ <;> simp at hlen_map
    · omega
    · simp only [List.pairwise_cons] at hpw
      rcases h01 with ⟨rfl, _, h0in, _⟩ | ⟨rfl, _, h1in, h0no⟩
      · have ha : a = 0 := (List.mem_cons.mp h0in).elim Eq.symm fun h =>
          absurd (hpw.1 0 h) (Nat.not_lt_zero _)
        simp [ha, List.getElem?_eq_getElem (by omega : cref.toNat + 3 < vs.arena.length)]
      · have ha : a = 1 := (List.mem_cons.mp h1in).elim Eq.symm fun h => by
          have := hpw.1 1 h; have : a ≠ 0 := fun hz => h0no (hz ▸ List.mem_cons_self); omega
        simp [ha, List.getElem?_eq_getElem (by omega : cref.toNat + 4 < vs.arena.length)]
  have hm4 : (ar3[cref.toNat + 4]?.getD 0#32).toNat ∈ arenaClauseLits ar3 cref.toNat := by
    simp only [arenaClauseLits, List.mem_map]
    refine ⟨ar3[cref.toNat + 4]'(by rw [har3_len]; omega),
      List.mem_iff_getElem.mpr ⟨1, by simp [hsz_3, har3_len]; omega,
        by simp [List.getElem_take, List.getElem_drop]⟩,
      by rw [List.getElem?_eq_getElem (by rw [har3_len]; omega), Option.getD_some]⟩
  have hok3 : OtfsLargeOk h vs3 := otfsLargeOk_with hok2 (otfsLargeHdrPres_refl h) hok2.wlen_le
    har3_len hok2.level_len hok2.flags_len hok2.watch_vec_len hok2.watch_stk_len hok2.wsort_len
    hok2.glue_used_len
  exact ⟨hok3, hw3, hrefs3, hcref3, hsz_3, hng_3, har3_l0, hlits_sub,
    hw3.arena.lits_lt _ hcref3 hng_3 _ hm4⟩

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
  have hwf := hw.arena.refs_wf cref.toNat hcref; have hal := hok.arena_len_le
  have har_cap := hok.arena_cap_lt; unfold dimacsBound at har_cap
  have hcr_lt : cref.toNat < 2 ^ 31 - 1 := by
    have := hwf.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hrs := hw.reason_inv_cut idx_u hiu_cut; dsimp only at hrs; rw [ht_u, hr_u] at hrs
  have hcr_ne : cref ≠ 0xFFFFFFFF#32 := fun h0 => by
    rw [h0, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at hcr_lt; omega
  have hcr_nb : ¬ ((cref &&& pwBinFlag) ≠ 0#32) := by
    simpa only [Classical.not_not] using (bv32_lt_highbit_iff cref).mp (by omega)
  have hrs' := hrs hcr_ne; simp only [hcr_nb, ↓reduceIte] at hrs'
  intro l hl; obtain ⟨hne_u, hl_old⟩ := hsub l hl
  have hl_lt := hw.arena.lits_lt cref.toNat hcref hng l hl_old
  rcases hrs'.2.2 l hl_old with rfl | ⟨hf0, hfv⟩ | ⟨m, hm, hmeq, _⟩
  · exact absurd rfl hne_u
  · rw [hvals', hlvl', htrl', hcl']
    exact ⟨hfv, fun hcur => False.elim (by
      have htu_val := hw.trail_vals_true idx_u hiu_te
      rw [ht_u] at htu_val
      have htu_lt := hw.trail_lits_lt idx_u hiu_te
      rw [ht_u] at htu_lt
      have hlev_u := hw.vals_lvl_le uip.toNat htu_lt htu_val
      have hlev0 : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = 0 := by omega
      have hrsn := hw.vals_level0_rsn_none uip.toNat htu_lt htu_val hlev0
      rw [hr_u] at hrsn; exact hcr_ne hrsn)⟩
  · rw [hvals', hlvl', htrl', hcl']
    have hm_val := hw.trail_vals_true m (by omega)
    rw [hmeq] at hm_val
    exact ⟨(hw.vals_neg_iff l hl_lt).mpr hm_val, fun _ => ⟨m, hm, hmeq⟩⟩

/-! ## 4. Additional Pure Watch-Slice, Loop 2 & Tail Context Helpers -/

public theorem getElem_eq_of_idx {α : Type _} {xs : List α} {i j : Nat} (h : i = j)
    {hi : i < xs.length} {hj : j < xs.length} : xs[i]'hi = xs[j]'hj := by subst h; rfl

public theorem toWatchStackLayout {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hmw : SparseWatchesInv F_cur h ar wvec wstk) :
    WatchStackLayout h wvec wstk := ⟨hmw.bounds, hmw.pos_off, hmw.disjoint, hmw.no_sentinel⟩

public theorem otfs_watchSlice_split_last {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} :
    ∀ {lit p len : Nat}, SparseWatchSliceOk F_cur h ar wstk lit p len → 0 < len →
      (∃ w0, wstk[p + len - 1]? = some w0 ∧ (w0 &&& pwBinFlag) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) ∧
        SparseWatchSliceOk F_cur h ar wstk lit p (len - 1)) ∨
      (2 ≤ len ∧ ∃ w0 cr, wstk[p + len - 2]? = some w0 ∧ wstk[p + len - 1]? = some cr ∧
        (w0 &&& pwBinFlag) = 0#32 ∧ cr.toNat < 0x80000000 ∧ cr.toNat ∈ arenaClauseRefs h ar ∧
        SparseWatchSliceOk F_cur h ar wstk lit p (len - 2))
  | _, _, _, .empty, hlen => absurd hlen (Nat.lt_irrefl 0)
  | lit, p, _, .bin (rem := rem) hp hf hn hl he hr, _ => by
    cases rem with
    | zero => cases hr; exact Or.inl ⟨_, by simpa using hp, hf, hn, hl, he, .empty⟩
    | succ r =>
      rcases otfs_watchSlice_split_last hr (Nat.zero_lt_succ _) with
        ⟨w', hw', hf', hn', hl', he', hpre'⟩ | ⟨_, w', cr', hw', hcr', hf', hl', hr', hpre'⟩
      · exact Or.inl ⟨w', by rwa [show p + (r + 2) - 1 = p + 1 + (r + 1) - 1 by omega], hf', hn',
          hl', he', (show r + 2 - 1 = r + 1 - 1 + 1 by omega) ▸ .bin hp hf hn hl he hpre'⟩
      · exact Or.inr ⟨by omega, w', cr',
          by rwa [show p + (r + 2) - 2 = p + 1 + (r + 1) - 2 by omega],
          by rwa [show p + (r + 2) - 1 = p + 1 + (r + 1) - 1 by omega], hf', hl', hr',
          (show r + 2 - 2 = r + 1 - 2 + 1 by omega) ▸ .bin hp hf hn hl he hpre'⟩
  | lit, p, _, .large (rem := rem) hp hp1 hf hl href hr, _ => by
    cases rem with
    | zero =>
      cases hr; exact Or.inr
        ⟨Nat.le_refl 2, _, _, by simpa using hp, by simpa using hp1, hf, hl, href, .empty⟩
    | succ r =>
      rcases otfs_watchSlice_split_last hr (Nat.zero_lt_succ _) with
        ⟨w', hw', hf', hn', hl', he', hpre'⟩ | ⟨_, w', cr', hw', hcr', hf', hl', hr', hpre'⟩
      · exact Or.inl ⟨w', by rwa [show p + (r + 3) - 1 = p + 2 + (r + 1) - 1 by omega], hf', hn',
          hl', he', (show r + 3 - 1 = r + 1 - 1 + 2 by omega) ▸ .large hp hp1 hf hl href hpre'⟩
      · exact Or.inr ⟨by omega, w', cr',
          by rwa [show p + (r + 3) - 2 = p + 2 + (r + 1) - 2 by omega],
          by rwa [show p + (r + 3) - 1 = p + 2 + (r + 1) - 1 by omega], hf', hl', hr',
          (show r + 3 - 2 = r + 1 - 2 + 2 by omega) ▸ .large hp hp1 hf hl href hpre'⟩

public theorem otfs_watchSlice_append {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p len1 len2 : Nat}
    (h1 : SparseWatchSliceOk F_cur h ar wstk lit p len1)
    (h2 : SparseWatchSliceOk F_cur h ar wstk lit (p + len1) len2) :
    SparseWatchSliceOk F_cur h ar wstk lit p (len1 + len2) := by
  induction h1 with
  | empty => simpa using h2
  | @bin p rem w0 hp hf hn hl he _ ih =>
    rw [show rem + 1 + len2 = (rem + len2) + 1 by omega]
    exact .bin hp hf hn hl he (ih (by simpa [show p + 1 + rem = p + (rem + 1) by omega] using h2))
  | @large p rem w0 cr hp hp1 hf hl href _ ih =>
    rw [show rem + 2 + len2 = (rem + len2) + 2 by omega]
    exact .large hp hp1 hf hl href
      (ih (by simpa [show p + 2 + rem = p + (rem + 2) by omega] using h2))

private theorem arenaWatchLargePairs_split_hit {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit : Nat} {w0_old w0' cref : BitVec 32} {p len1 len2 : Nat}
    (h1 : SparseWatchSliceOk F_cur h ar wstk lit p len1)
    (h2 : SparseWatchSliceOk F_cur h ar wstk lit (p + len1 + 2) len2)
    (hw0 : wstk[p + len1]? = some w0_old) (hcr : wstk[p + len1 + 1]? = some cref)
    (hflag : (w0_old &&& 0x80000000#32) = 0#32)
    (hflag' : (w0' &&& 0x80000000#32) = 0#32) :
    let wstk' := wstk.set (p + len1) w0'
    arenaWatchLargePairs wstk p (len1 + 2 + len2) =
      arenaWatchLargePairs wstk p len1 ++ [(w0_old, cref)] ++
        arenaWatchLargePairs wstk (p + len1 + 2) len2 ∧
    arenaWatchLargePairs wstk' p (len1 + 2 + len2) =
      arenaWatchLargePairs wstk p len1 ++ [(w0', cref)] ++
        arenaWatchLargePairs wstk (p + len1 + 2) len2 := by
  intro wstk'
  have step_large : ∀ {w : List (BitVec 32)} {p rem : Nat} {w0 cr : BitVec 32},
      w[p]? = some w0 → w[p + 1]? = some cr → (w0 &&& 0x80000000#32) = 0#32 →
      arenaWatchLargePairs w p (rem + 2) = (w0, cr) :: arenaWatchLargePairs w (p + 2) rem := by
    intro w p rem w0 cr hw hcr hf
    rw [show rem + 2 = (rem + 1) + 1 by omega]
    conv => lhs; unfold arenaWatchLargePairs
    rw [hw, Option.getD_some, ite_eq_left hf, hcr, Option.getD_some]
  have step_bin : ∀ {w : List (BitVec 32)} {p rem : Nat} {w0 : BitVec 32},
      w[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 →
      arenaWatchLargePairs w p (rem + 1) = arenaWatchLargePairs w (p + 1) rem := by
    intro w p rem w0 hw hf
    conv => lhs; unfold arenaWatchLargePairs
    rw [hw, Option.getD_some, ite_eq_right hf]
  induction h1 with
  | @empty p =>
    simp only [Nat.add_zero] at hw0 hcr h2 ⊢
    have hlt_p : p < wstk.length := (List.getElem?_eq_some_iff.mp hw0).1
    have h0 : arenaWatchLargePairs wstk p 0 = [] := rfl
    simp only [h0, List.nil_append]
    rw [show 2 + len2 = len2 + 2 by omega]
    refine ⟨step_large hw0 hcr hflag, ?_⟩
    have hw' := step_large (w := wstk')
      (by dsimp only [wstk']; rw [Nat.add_zero, List.getElem?_set_self hlt_p])
      (by dsimp only [wstk']; rw [Nat.add_zero, List.getElem?_set_ne (by omega), hcr]) hflag'
      (rem := len2)
    rwa [arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk) (p1 := p + 2) (p2 := p + 2)
      (fun j _ => by dsimp only [wstk']; rw [Nat.add_zero, List.getElem?_set_ne (by omega)])] at hw'
  | @bin p rem w0 hp hf _ _ _ _ ih =>
    have hhi : (w0 &&& 0x80000000#32) ≠ 0#32 := by simpa [pwBinFlag] using hf
    have ih' := ih (by rwa [show p + 1 + rem + 2 = p + (rem + 1) + 2 by omega])
      (by rwa [show p + 1 + rem = p + (rem + 1) by omega])
      (by rwa [show p + 1 + rem + 1 = p + (rem + 1) + 1 by omega])
    have hne_p : p ≠ p + (rem + 1) := by omega
    have h1_s := step_bin hp hhi (rem := rem + 2 + len2)
    have h1_p := step_bin hp hhi (rem := rem)
    have h2_s := step_bin (w := wstk')
      (by dsimp only [wstk']; rw [List.getElem?_set_ne hne_p.symm, hp]) hhi (rem := rem + 2 + len2)
    rw [show (rem + 1) + 2 + len2 = (rem + 2 + len2) + 1 by omega]
    rw [h1_s, h1_p, h2_s]
    dsimp only [wstk']
    simpa only [show p + (rem + 1) = p + 1 + rem by omega,
      show p + 1 + rem + 2 = p + (rem + 1) + 2 by omega] using ih'
  | @large p rem w0 cr hp hp1 hf _ _ _ ih =>
    have hlo : (w0 &&& 0x80000000#32) = 0#32 := by simpa [pwBinFlag] using hf
    have ih' := ih (by rwa [show p + 2 + rem + 2 = p + (rem + 2) + 2 by omega])
      (by rwa [show p + 2 + rem = p + (rem + 2) by omega])
      (by rwa [show p + 2 + rem + 1 = p + (rem + 2) + 1 by omega])
    have hne1 : p ≠ p + (rem + 2) := by omega
    have hne2 : p + 1 ≠ p + (rem + 2) := by omega
    have h1_s := step_large hp hp1 hlo (rem := rem + 2 + len2)
    have h1_p := step_large hp hp1 hlo (rem := rem)
    have h2_s := step_large (w := wstk')
      (by dsimp only [wstk']; rw [List.getElem?_set_ne hne1.symm, hp])
      (by dsimp only [wstk']; rw [List.getElem?_set_ne hne2.symm, hp1]) hlo (rem := rem + 2 + len2)
    rw [show (rem + 2) + 2 + len2 = (rem + 2 + len2) + 2 by omega]
    rw [h1_s, h1_p, h2_s]
    dsimp only [wstk']
    refine ⟨?_, ?_⟩
    · simpa only [List.cons_append, show p + (rem + 2) = p + 2 + rem by omega,
        show p + 2 + rem + 2 = p + (rem + 2) + 2 by omega] using congrArg ((w0, cr) :: ·) ih'.1
    · simpa only [List.cons_append, show p + (rem + 2) = p + 2 + rem by omega,
        show p + 2 + rem + 2 = p + (rem + 2) + 2 by omega] using congrArg ((w0, cr) :: ·) ih'.2

public theorem otfs_loop4_hit_watches {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} {l0 w0_old w0' cref : BitVec 32} {p_nat : Nat}
    (hwl : h.wlen.toNat ≤ h.wcap.toNat) (hws_len : wstk.length = h.wcap.toNat)
    (hmw : SparseWatchesInv F_cur h ar wvec wstk) (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hp_lo : watchOff wvec l0.toNat + 2 ≤ p_nat)
    (hp_hi : p_nat ≤ watchOff wvec l0.toNat + watchSize wvec l0.toNat)
    (hpre : SparseWatchSliceOk F_cur h ar wstk l0.toNat (watchOff wvec l0.toNat)
      (p_nat - 2 - watchOff wvec l0.toNat))
    (hsuf : SparseWatchSliceOk F_cur h ar wstk l0.toNat p_nat
      (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat))
    (hw0_old : wstk[p_nat - 2]? = some w0_old) (hw0_old_bin : (w0_old &&& 0x80000000#32) = 0#32)
    (hcr : wstk[p_nat - 1]? = some cref) (hw0' : (w0' &&& pwBinFlag) = 0#32)
    (hw0'_lt : w0'.toNat < 2 * h.cur_vars.toNat)
    (hcr_lt : cref.toNat < 0x80000000) (hcr_ref : cref.toNat ∈ arenaClauseRefs h ar)
    (hslot : h.oom = 0#64 → ((ar[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (ar[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (ar[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat) :
    let wstk' := wstk.set (p_nat - 2) w0'
    wstk'.length = h.wcap.toNat ∧ SparseWatchesInv F_cur h ar wvec wstk' := by
  intro wstk'; have hbd0 := hmw.bounds l0.toNat hl0
  have hp2_lt : p_nat - 2 < wstk.length := by omega
  have hw0'_ne : w0' ≠ 0xFFFFFFFF#32 := fun h0 => absurd (h0 ▸ hw0') (by decide)
  have hdisj : ∀ l < 2 * h.cur_vars.toNat, l ≠ l0.toNat → ∀ idx < watchSize wvec l,
      watchOff wvec l + idx ≠ p_nat - 2 := fun l hl hne idx hidx => by
    rcases hmw.disjoint l l0.toNat hl hl0 hne (by omega) (by omega) with h1 | h2 <;> omega
  have hns' : ∀ l < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvec l,
      wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32 := fun l hl idx hidx => by
    change wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32; dsimp only [wstk']
    by_cases hll0 : l = l0.toNat
    · subst hll0; by_cases heq : watchOff wvec l0.toNat + idx = p_nat - 2
      · rw [heq, List.getElem?_set_self hp2_lt]; exact fun h0 => absurd (Option.some.inj h0) hw0'_ne
      · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hmw.no_sentinel _ hl0 idx hidx
    · rw [List.getElem?_set_ne (Ne.symm (hdisj l hl hll0 idx hidx))]
      exact hmw.no_sentinel l hl idx hidx
  have hsuf_p : SparseWatchSliceOk F_cur h ar wstk l0.toNat
      (watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) + 2)
      (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat) := by
    rwa [show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) + 2 = p_nat by omega]
  have hsplit := arenaWatchLargePairs_split_hit hpre hsuf_p
    (by rwa [show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) =
      p_nat - 2 by omega])
    (by rwa [show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) + 1 =
      p_nat - 1 by omega])
    hw0_old_bin (by simpa [pwBinFlag] using hw0')
  have hsplit1 : arenaWatchLargePairs wstk (watchOff wvec l0.toNat) (watchSize wvec l0.toNat) =
      arenaWatchLargePairs wstk (watchOff wvec l0.toNat) (p_nat - 2 - watchOff wvec l0.toNat) ++
        [(w0_old, cref)] ++ arenaWatchLargePairs wstk p_nat
        (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat) := by
    have ha := hsplit.1
    rwa [show (p_nat - 2 - watchOff wvec l0.toNat) + 2 +
        (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat) =
          watchSize wvec l0.toNat by omega,
      show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) + 2 = p_nat by omega] at ha
  have hsplit2 : arenaWatchLargePairs wstk' (watchOff wvec l0.toNat) (watchSize wvec l0.toNat) =
      arenaWatchLargePairs wstk (watchOff wvec l0.toNat) (p_nat - 2 - watchOff wvec l0.toNat) ++
        [(w0', cref)] ++ arenaWatchLargePairs wstk p_nat
        (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat) := by
    have hb := hsplit.2
    rwa [show (p_nat - 2 - watchOff wvec l0.toNat) + 2 +
        (watchOff wvec l0.toNat + watchSize wvec l0.toNat - p_nat) =
          watchSize wvec l0.toNat by omega,
      show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) + 2 = p_nat by omega,
      show watchOff wvec l0.toNat + (p_nat - 2 - watchOff wvec l0.toNat) = p_nat - 2 by omega] at hb
  refine ⟨by simp [wstk', hws_len], ⟨hmw.bounds, hmw.pos_off, hmw.disjoint, hns', fun l hl => ?_,
    hmw.srch_ok, fun l hl => ?_⟩⟩
  · by_cases hll0 : l = l0.toNat
    · subst hll0; let off := watchOff wvec l0.toNat
      have hpre' : SparseWatchSliceOk F_cur h ar wstk' l0.toNat off (p_nat - 2 - off) :=
        sparseWatchSliceOk_reloc (Nat.le_refl _) (fun _ h0 => h0)
          (fun _ _ => by dsimp only [wstk']; rw [List.getElem?_set_ne (by omega)]) hpre
      have happ := sparseWatchSliceOk_append_large hpre' (by
          dsimp only [wstk']
          rw [show off + (p_nat - 2 - off) = p_nat - 2 by omega, List.getElem?_set_self hp2_lt]) (by
          dsimp only [wstk']
          rw [show off + (p_nat - 2 - off) + 1 = p_nat - 1 by omega,
            List.getElem?_set_ne (by omega), hcr]) hw0' hcr_lt hcr_ref
      have hsuf' : SparseWatchSliceOk F_cur h ar wstk' l0.toNat p_nat
          (off + watchSize wvec l0.toNat - p_nat) :=
        sparseWatchSliceOk_reloc (Nat.le_refl _) (fun _ h0 => h0)
          (fun _ _ => by dsimp only [wstk']; rw [List.getElem?_set_ne (by omega)]) hsuf
      have hfin := otfs_watchSlice_append happ
        (by rwa [show off + (p_nat - 2 - off + 2) = p_nat by omega])
      rwa [show p_nat - 2 - off + 2 + (off + watchSize wvec l0.toNat - p_nat) =
        watchSize wvec l0.toNat by omega] at hfin
    · exact sparseWatchSliceOk_reloc (Nat.le_refl _) (fun _ h0 => h0) (fun idx hidx => by
        dsimp only [wstk']; rw [List.getElem?_set_ne (Ne.symm (hdisj l hl hll0 idx hidx))])
        (hmw.slices l hl)
  · have hprev := hmw.large_pairs_ok l hl
    by_cases hll0 : l = l0.toNat
    · subst hll0
      have hmap_eq : (arenaWatchLargePairs wstk' (watchOff wvec l0.toNat)
          (watchSize wvec l0.toNat)).map (·.2.toNat) =
          (arenaWatchLargePairs wstk (watchOff wvec l0.toNat)
          (watchSize wvec l0.toNat)).map (·.2.toNat) := by
        rw [hsplit2, hsplit1]; simp
      refine ⟨hmap_eq ▸ hprev.1, fun pr hmem => ?_⟩
      rw [hsplit2, List.mem_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hmem | rfl) | hmem
      · exact hprev.2 pr (by rw [hsplit1]; simp [hmem])
      · exact ⟨hw0'_lt, hcr_ref, hslot⟩
      · exact hprev.2 pr (by rw [hsplit1]; simp [hmem])
    · rw [arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
        (fun idx hidx => by
          dsimp only [wstk']; rw [List.getElem?_set_ne (Ne.symm (hdisj l hl hll0 idx hidx))])]
      exact hprev

public theorem otfs_loop4_hit_lp {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {l0 w0_old w0' cref : BitVec 32} {p_nat : Nat}
    (hmw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk)
    (hlp : SparseWatchLargePairs0 h vs) (hl0 : l0.toNat < 2 * h.cur_vars.toNat)
    (hp_lo : watchOff vs.watch_vec l0.toNat + 2 ≤ p_nat)
    (hp_hi : p_nat ≤ watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat)
    (hpre : SparseWatchSliceOk F_cur h vs.arena vs.watch_stk
      l0.toNat (watchOff vs.watch_vec l0.toNat)
      (p_nat - 2 - watchOff vs.watch_vec l0.toNat))
    (hsuf : SparseWatchSliceOk F_cur h vs.arena vs.watch_stk l0.toNat p_nat
      (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat))
    (hw0_old : vs.watch_stk[p_nat - 2]? = some w0_old)
    (hw0_old_bin : (w0_old &&& 0x80000000#32) = 0#32)
    (hcr : vs.watch_stk[p_nat - 1]? = some cref) (hw0' : (w0' &&& 0x80000000#32) = 0#32)
    (hw0'_lt : w0'.toNat < 2 * h.cur_vars.toNat) (hcr_ref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hslot : ((vs.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat) :
    SparseWatchLargePairs0 h { vs with watch_stk := vs.watch_stk.set (p_nat - 2) w0' } := by
  intro hdm l hl
  let wstk' := vs.watch_stk.set (p_nat - 2) w0'
  have hprev := hlp hdm l hl
  have hdisj : ∀ l < 2 * h.cur_vars.toNat, l ≠ l0.toNat → ∀ idx < watchSize vs.watch_vec l,
      watchOff vs.watch_vec l + idx ≠ p_nat - 2 := fun l' hl' hne idx hidx => by
    rcases hmw.disjoint l' l0.toNat hl' hl0 hne (by omega) (by omega) with h1 | h2 <;> omega
  by_cases hll0 : l = l0.toNat
  · subst hll0
    have hsuf_p : SparseWatchSliceOk F_cur h vs.arena vs.watch_stk l0.toNat
        (watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2)
        (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat) := by
      rwa [show watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2 =
        p_nat by omega]
    have hsplit := arenaWatchLargePairs_split_hit hpre hsuf_p
      (by rwa [show watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) =
        p_nat - 2 by omega])
      (by rwa [show watchOff vs.watch_vec l0.toNat +
          (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 1 =
        p_nat - 1 by omega]) hw0_old_bin hw0'
    have hsplit1 : arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l0.toNat)
        (watchSize vs.watch_vec l0.toNat) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l0.toNat)
          (p_nat - 2 - watchOff vs.watch_vec l0.toNat) ++ [(w0_old, cref)] ++
          arenaWatchLargePairs vs.watch_stk p_nat
          (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat) := by
      have ha := hsplit.1
      rwa [show (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2 +
          (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat) =
          watchSize vs.watch_vec l0.toNat by omega,
        show watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2 =
          p_nat by omega] at ha
    have hsplit2 : arenaWatchLargePairs wstk' (watchOff vs.watch_vec l0.toNat)
        (watchSize vs.watch_vec l0.toNat) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l0.toNat)
          (p_nat - 2 - watchOff vs.watch_vec l0.toNat) ++ [(w0', cref)] ++
          arenaWatchLargePairs vs.watch_stk p_nat
          (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat) := by
      have hb := hsplit.2
      rwa [show (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2 +
          (watchOff vs.watch_vec l0.toNat + watchSize vs.watch_vec l0.toNat - p_nat) =
          watchSize vs.watch_vec l0.toNat by omega,
        show watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) + 2 =
          p_nat by omega,
        show watchOff vs.watch_vec l0.toNat + (p_nat - 2 - watchOff vs.watch_vec l0.toNat) =
          p_nat - 2 by omega] at hb
    have hmap_eq : (arenaWatchLargePairs wstk' (watchOff vs.watch_vec l0.toNat)
        (watchSize vs.watch_vec l0.toNat)).map (·.2.toNat) =
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l0.toNat)
        (watchSize vs.watch_vec l0.toNat)).map (·.2.toNat) := by
      rw [hsplit2, hsplit1]; simp
    refine ⟨hmap_eq ▸ hprev.1, fun pr hmem => ?_⟩
    rw [hsplit2, List.mem_append, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hmem | rfl) | hmem
    · exact hprev.2 pr (by rw [hsplit1]; simp [hmem])
    · exact ⟨hw0'_lt, hcr_ref, fun _ hng => hslot hng⟩
    · exact hprev.2 pr (by rw [hsplit1]; simp [hmem])
  · change arenaWatchLargePairsOk (arenaClauseRefs h vs.arena) vs.arena 0#64 h.cur_vars.toNat l
      (arenaWatchLargePairs wstk' (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    rw [arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := vs.watch_stk)
      (fun idx hidx => by
        dsimp only [wstk']; rw [List.getElem?_set_ne (Ne.symm (hdisj l hl hll0 idx hidx))])]
    exact hprev

public structure OtfsShrinkInv (h : FullHdr) (vs : ArrVals) (ar1 : List (BitVec 32))
    (cref l0 uip : BitVec 32) (old_sz rem i_nat nsz : Nat) (ar_cur : List (BitVec 32))
    (origMap : List Nat) : Prop where
  ar_len : ar_cur.length = h.arena_cap.toNat
  rem_eq : rem = old_sz - i_nat
  hi2 : 2 ≤ i_nat
  hile : i_nat ≤ old_sz
  hns1 : 1 ≤ nsz
  hact : nsz = 1 + otfsActCnt vs.level vs.arena cref.toNat i_nat
  hlen_map : origMap.length = nsz
  hpw : origMap.Pairwise (· < ·)
  hlt_map : ∀ p ∈ origMap, p < i_nat
  h01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip ∧
      0 ∈ origMap ∧ 1 ∉ origMap) ∨
    (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip ∧
      1 ∈ origMap ∧ 0 ∉ origMap)
  hcov : ∀ p, 2 ≤ p → p < i_nat →
    0 < (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    p ∈ origMap
  hmap_eq : ∀ k < nsz,
    ar_cur[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?
  hout : ∀ q, q < cref.toNat + 4 ∨ cref.toNat + 3 + nsz ≤ q → ar_cur[q]? = ar1[q]?

public theorem otfs_loop2_init {h : FullHdr} {vs : ArrVals} {cref l0 uip : BitVec 32}
    {old_sz : Nat} (har_len : vs.arena.length = h.arena_cap.toNat)
    (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat) (h4_old : 4 ≤ old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)) :
    let ar1 := (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
    let orig0 := if vs.arena[cref.toNat + 3]?.getD 0#32 = uip then [1] else [0]
    OtfsShrinkInv h vs ar1 cref l0 uip old_sz (old_sz - 2) 2 1 ar1 orig0 := by
  intro ar1 orig0; have hact2 := otfsActCnt_two vs.level vs.arena cref.toNat
  have h4_bd : cref.toNat + 4 < vs.arena.length := by omega
  refine ⟨by simp [ar1, har_len], rfl, Nat.le_refl 2, by omega, Nat.le_refl 1, by rw [hact2],
    by dsimp only [orig0]; split <;> rfl, by dsimp only [orig0]; split <;> decide,
    fun p hp => by dsimp only [orig0] at hp; split at hp <;> simp at hp <;> omega,
    ?_, fun p _ hp2 => absurd hp2 (by omega), ?_, fun _ _ => rfl⟩
  · by_cases h3u : vs.arena[cref.toNat + 3]?.getD 0#32 = uip
    · exact Or.inr ⟨hs01.elim (fun h => h.1.trans (h3u.trans h.2.symm)) (·.1),
        h3u, by simp [orig0, h3u], by simp [orig0, h3u]⟩
    · exact Or.inl ⟨hs01.elim (·.1) (fun h => absurd h.2 h3u),
        hs01.elim (·.2) (fun h => absurd h.2 h3u), by simp [orig0, h3u], by simp [orig0, h3u]⟩
  · intro k hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rw [Nat.add_zero]
    have hl0_eq : ar1[cref.toNat + 3]? = some l0 := by
      dsimp only [ar1]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    rw [hl0_eq]; by_cases h3u : vs.arena[cref.toNat + 3]?.getD 0#32 = uip
    · have hl0 := hs01.elim (fun h => h.1.trans (h3u.trans h.2.symm)) (·.1)
      simp only [orig0, h3u, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some, Nat.add_assoc]
      rw [hl0, List.getElem?_eq_getElem h4_bd, Option.getD_some]
    · have hl0 := hs01.elim (·.1) (fun h => absurd h.2 h3u)
      simp only [orig0, h3u, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      rw [hl0, List.getElem?_eq_getElem (by omega), Option.getD_some]

public theorem otfs_shrink_step {h : FullHdr} {vs : ArrVals} {ar1 ar_cur : List (BitVec 32)}
    {cref l0 uip : BitVec 32} {old_sz rem i_nat nsz : Nat} {origMap : List Nat}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hinv : OtfsShrinkInv h vs ar1 cref l0 uip old_sz rem i_nat nsz ar_cur origMap)
    (hilt : i_nat < old_sz) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (hpos : 0 < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD
      0#32).toNat) :
    let ar' := ar_cur.set (cref.toNat + 3 + nsz) (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32)
    OtfsShrinkInv h vs ar1 cref l0 uip old_sz (old_sz - (i_nat + 1)) (i_nat + 1) (nsz + 1)
      ar' (origMap ++ [i_nat]) := by
  intro ar'; have hi2 := hinv.hi2; have hns1 := hinv.hns1; have hile := hinv.hile
  have hns_lt : nsz < i_nat := by
    have := otfsActCnt_le vs.level vs.arena cref.toNat i_nat; have := hinv.hact; omega
  have har_bd : cref.toNat + 3 + nsz < ar_cur.length := hinv.ar_len ▸ by omega
  refine ⟨by simp [ar', hinv.ar_len], rfl, by omega, hilt, by omega,
    by rw [otfsActCnt_succ hi2]; simp only [hpos, ↓reduceIte]; exact congrArg (· + 1) hinv.hact,
    by simp [hinv.hlen_map], List.pairwise_append.mpr ⟨hinv.hpw, List.pairwise_singleton _ _,
      fun a ha b hb => by simp at hb; subst hb; exact hinv.hlt_map a ha⟩,
    fun p hp => (List.mem_append.mp hp).elim (fun h0 => Nat.lt_succ_of_lt (hinv.hlt_map p h0))
      (fun h0 => by simp at h0; subst h0; omega), hinv.h01.elim
      (fun ⟨h3, h4, h0, h1⟩ => Or.inl ⟨h3, h4, List.mem_append_left _ h0,
        fun hm => (List.mem_append.mp hm).elim h1 (fun he => by simp at he; omega)⟩)
      (fun ⟨h4, h3, h1, h0⟩ => Or.inr ⟨h4, h3, List.mem_append_left _ h1,
        fun hm => (List.mem_append.mp hm).elim h0 (fun he => by simp at he; omega)⟩),
    fun p hp2 hplt hp_lv => (Nat.lt_succ_iff_lt_or_eq.mp hplt).elim
      (fun hlt' => List.mem_append_left _ (hinv.hcov p hp2 hlt' hp_lv))
      (fun he => he ▸ List.mem_append_right _ List.mem_cons_self), ?_, fun q hq => by
      dsimp only [ar']; rw [List.getElem?_set_ne (by rcases hq with h | h <;> omega)]
      exact hinv.hout q (hq.elim Or.inl fun hr => Or.inr (by omega))⟩
  intro k hk; by_cases hkn : k = nsz
  · subst hkn; have har_i : cref.toNat + 3 + i_nat < vs.arena.length := har_len ▸ by omega
    have hk_map' : (origMap ++ [i_nat])[k]? = some i_nat := by
      rw [List.getElem?_append_right (Nat.le_of_eq hinv.hlen_map), hinv.hlen_map, Nat.sub_self]; rfl
    dsimp only [ar']; rw [List.getElem?_set_self har_bd, hk_map', Option.getD_some,
      List.getElem?_eq_getElem har_i, Option.getD_some]
  · dsimp only [ar']; rw [List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by rw [hinv.hlen_map]; omega)]; exact hinv.hmap_eq k (by omega)

public theorem otfs_shrink_skip {h : FullHdr} {vs : ArrVals} {ar1 ar_cur : List (BitVec 32)}
    {cref l0 uip : BitVec 32} {old_sz rem i_nat nsz : Nat} {origMap : List Nat}
    (hinv : OtfsShrinkInv h vs ar1 cref l0 uip old_sz rem i_nat nsz ar_cur origMap)
    (hilt : i_nat < old_sz) (hz : ¬ 0 < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
      0#32).toNat / 2]?.getD 0#32).toNat) : OtfsShrinkInv h vs ar1 cref l0 uip old_sz
      (old_sz - (i_nat + 1)) (i_nat + 1) nsz ar_cur origMap :=
  ⟨hinv.ar_len, rfl, Nat.le_trans hinv.hi2 (Nat.le_succ _), hilt, hinv.hns1,
    by rw [otfsActCnt_succ hinv.hi2]; simp only [hz, ↓reduceIte, Nat.add_zero]; exact hinv.hact,
    hinv.hlen_map, hinv.hpw, fun p hp => Nat.lt_succ_of_lt (hinv.hlt_map p hp), hinv.h01,
    fun p hp2 hplt hpos => (Nat.lt_succ_iff_lt_or_eq.mp hplt).elim
      (fun hlt' => hinv.hcov p hp2 hlt' hpos) (fun he => absurd (he ▸ hpos) hz),
    hinv.hmap_eq, hinv.hout⟩

public theorem bv32_or_shrk_eq (x : BitVec 32) : (x ||| phShrk) &&& phShrk = phShrk := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or]; cases phShrk.getLsbD i <;> simp

public theorem bv32_and_litmask_pwBin (x : BitVec 32) :
    (x &&& 2147483647#32) &&& pwBinFlag = 0#32 := by
  rw [BitVec.and_assoc, show (2147483647#32 : BitVec 32) &&& pwBinFlag = 0#32 from by decide,
    BitVec.and_zero]

@[expose] public def SparseWatchLargePairs0Except (h : FullHdr) (vs : ArrVals)
    (cref : Nat) (P : Nat → Prop) : Prop :=
  h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    ((arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
      (watchSize vs.watch_vec l)).map (·.2.toNat)).Nodup ∧
    ∀ pr ∈ arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
      (watchSize vs.watch_vec l),
      pr.1.toNat < 2 * h.cur_vars.toNat ∧
      pr.2.toNat ∈ arenaClauseRefs h vs.arena ∧
      (((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        if pr.2.toNat = cref then P l else
          (vs.arena[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
          (vs.arena[pr.2.toNat + 4]?.getD 0#32).toNat = l)

public theorem otfs_l1_not_watched {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref l0 l1 uip : BitVec 32} {j_max : Nat}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hlp : SparseWatchLargePairs0 h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hj2 : 2 ≤ j_max) (hj_lt : j_max < arenaClauseSize vs.arena cref.toNat)
    (hl1_eq : l1 = vs.arena[cref.toNat + 3 + j_max]?.getD 0#32)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)) :
    l1 ≠ l0 ∧ l1 ≠ uip ∧
    ∀ pr ∈ arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l1.toNat)
      (watchSize vs.watch_vec l1.toNat), pr.2.toNat ≠ cref.toNat := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hsz3 := hwf.2.1
  have har_len := hok.arena_len_arr; have hal := hok.arena_len_le
  have hbd3 : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  have hnd := hw.arena_nodup cref.toNat hcref hng
  have hlen_lits :
      (arenaClauseLits vs.arena cref.toNat).length = arenaClauseSize vs.arena cref.toNat :=
    arenaClauseLits_length hbd3
  have hpw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hnd)
  have hne_idx : ∀ k < 2, (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat ≠ l1.toNat :=
    fun k hk heq => by
    have hj_lt' : j_max < (arenaClauseLits vs.arena cref.toNat).length := hlen_lits ▸ hj_lt
    have hk_lt' : k < (arenaClauseLits vs.arena cref.toNat).length := hlen_lits ▸ by omega
    have hkj : (arenaClauseLits vs.arena cref.toNat)[k]'hk_lt' / 2 =
        (arenaClauseLits vs.arena cref.toNat)[j_max]'hj_lt' / 2 := by
      rw [arenaClauseLits_getElem hbd3 (by omega), arenaClauseLits_getElem hbd3 hj_lt]
      rw [hl1_eq, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some] at heq
      exact congrArg (· / 2) heq
    exact hpw k j_max hk_lt' hj_lt' (by omega) hkj
  have hl1_ne3 : l1 ≠ vs.arena[cref.toNat + 3]?.getD 0#32 := fun heq =>
    hne_idx 0 (by omega) (by rw [Nat.add_zero]; exact congrArg BitVec.toNat heq.symm)
  have hl1_ne4 : l1 ≠ vs.arena[cref.toNat + 4]?.getD 0#32 := fun heq =>
    hne_idx 1 (by omega)
      (by rw [show cref.toNat + 3 + 1 = cref.toNat + 4 by omega]
          exact congrArg BitVec.toNat heq.symm)
  refine ⟨hs01.elim (fun h => h.1 ▸ hl1_ne3) (fun h => h.1 ▸ hl1_ne4),
    hs01.elim (fun h => h.2 ▸ hl1_ne4) (fun h => h.2 ▸ hl1_ne3), fun pr hpr heq => ?_⟩
  have hpr2 := (hlp hw.dense_zero l1.toNat hl1_lt).2 pr hpr
  have hng' : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    rw [heq]; exact hng
  rcases hpr2.2.2 rfl hng' with h3 | h4
  · rw [heq] at h3; exact hne_idx 0 (by omega) (by rw [Nat.add_zero]; exact h3)
  · rw [heq] at h4; exact hne_idx 1 (by omega)
      (by rw [show cref.toNat + 3 + 1 = cref.toNat + 4 by omega]; exact h4)

public theorem otfs_except_of_push_large {F_cur : List (List Nat)} {h h' : FullHdr} {vs : ArrVals}
    {wv' ws' wso' : List (BitVec 32)} {cref l0 l1 uip : BitVec 32}
    (hmw : SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk)
    (hlp : SparseWatchLargePairs0 h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (hl1 : l1.toNat < 2 * h.cur_vars.toNat) (hcr : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hl0_lt : (l0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat)
    (_hcr_lt : (cref &&& pwBinFlag) = 0#32)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hnot_in : ∀ pr ∈ arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l1.toNat)
      (watchSize vs.watch_vec l1.toNat), pr.2.toNat ≠ cref.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ l1.toNat →
      watchSize wv' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        ws'[watchOff wv' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hsz : watchSize wv' l1.toNat = watchSize vs.watch_vec l1.toNat + 2)
    (hpref : ∀ k < watchSize vs.watch_vec l1.toNat,
      ws'[watchOff wv' l1.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec l1.toNat + k]?)
    (hw0 : ws'[watchOff wv' l1.toNat + watchSize vs.watch_vec l1.toNat]? = some (l0 &&& pwLitMask))
    (hw1 : ws'[watchOff wv' l1.toNat + watchSize vs.watch_vec l1.toNat + 1]? = some cref) :
    let vs' := { vs with watch_vec := wv', watch_stk := ws', wsort := wso' }
    SparseWatchLargePairs0Except h' vs' cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat) := by
  intro vs' hdm' l hl
  have hl_h : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  have hprev := hlp (hdm ▸ hdm') l hl_h
  have hrefs_eq : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  by_cases hll1 : l = l1.toNat
  · subst hll1
    have hpre := sparseWatchSliceOk_reloc (Nat.le_refl _) (fun _ h0 => h0) hpref
      (hmw.slices l1.toNat hl1)
    have hb0 : (l0 &&& pwLitMask &&& 0x80000000#32) = 0#32 := by
      simpa [pwLitMask, pwBinFlag] using bv32_and_litmask_pwBin l0
    have happ := arenaWatchLargePairs_append_large hpre hw0 hw1 hb0
    dsimp only [vs']; rw [hsz, happ, arenaWatchLargePairs_congr_slice hpref]
    have hnd_sing : ([cref.toNat] : List Nat).Nodup := by simp
    refine ⟨?_, fun pr hmem => ?_⟩
    · rw [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨hprev.1, hnd_sing, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_map, List.mem_singleton] at hx hy
      obtain ⟨pr, hpr, rfl⟩ := hx; subst hy; exact hnot_in pr hpr hxy
    · rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · have hp := hprev.2 pr hmem
        refine ⟨hcv ▸ hp.1, hrefs_eq ▸ hp.2.1, fun hng => ?_⟩
        rw [ite_eq_right (hnot_in pr hmem)]; exact hp.2.2 rfl hng
      · refine ⟨hcv ▸ hl0_lt, hrefs_eq ▸ hcr, fun _ => ?_⟩
        rw [ite_eq_left rfl]; exact Or.inr (Or.inl rfl)
  · obtain ⟨hsz', hk⟩ := hother l hl_h hll1
    dsimp only [vs']; rw [hsz', arenaWatchLargePairs_congr_slice hk]
    refine ⟨hprev.1, fun pr hmem => ?_⟩
    have hp := hprev.2 pr hmem
    refine ⟨hcv ▸ hp.1, hrefs_eq ▸ hp.2.1, fun hng => ?_⟩
    split
    · rename_i hrc; rw [hrc] at hp
      rcases hp.2.2 rfl (by rwa [← hrc]) with h3 | h4
      · exact hs01.elim (fun h => Or.inl (h3.symm.trans (congrArg BitVec.toNat h.1.symm)))
          (fun h => Or.inr (Or.inr (h3.symm.trans (congrArg BitVec.toNat h.2))))
      · exact hs01.elim (fun h => Or.inr (Or.inr (h4.symm.trans (congrArg BitVec.toNat h.2))))
          (fun h => Or.inl (h4.symm.trans (congrArg BitVec.toNat h.1.symm)))
    · exact hp.2.2 rfl hng

public theorem otfs_except_unwatch_uip {h h' : FullHdr} {vs : ArrVals}
    {wv' ws' wso' : List (BitVec 32)} {cref l0 l1 uip : BitVec 32}
    (hex : SparseWatchLargePairs0Except h vs cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat ∨ l = uip.toNat))
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs ws' (watchOff wv' l) (watchSize wv' l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hne_u : ∀ pr ∈ arenaWatchLargePairs ws' (watchOff wv' uip.toNat)
      (watchSize wv' uip.toNat), pr.2 ≠ cref) :
    let vs' := { vs with watch_vec := wv', watch_stk := ws', wsort := wso' }
    SparseWatchLargePairs0Except h' vs' cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat) := by
  intro vs' hdm' l hl
  have hl_h : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  have hprev := hex (hdm ▸ hdm') l hl_h
  have hsub_l := hsub l hl_h
  have hrefs_eq : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  dsimp only [vs']
  refine ⟨List.Sublist.nodup (hsub_l.map _) hprev.1, fun pr hmem => ?_⟩
  have hp := hprev.2 pr (hsub_l.subset hmem)
  refine ⟨hcv ▸ hp.1, hrefs_eq ▸ hp.2.1, fun hng => ?_⟩
  have hp2 := hp.2.2 hng
  by_cases hrc : pr.2.toNat = cref.toNat
  · rw [ite_eq_left hrc] at hp2 ⊢
    rcases hp2 with h0 | h1 | hu
    · exact Or.inl h0
    · exact Or.inr h1
    · exfalso; subst hu; exact hne_u pr hmem (BitVec.eq_of_toNat_eq hrc)
  · rw [ite_eq_right hrc] at hp2 ⊢; exact hp2

public theorem otfs_except_arena_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {cref : Nat} {P : Nat → Prop}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (_hal : h'.arena_len = h.arena_len)
    (hdm : h'.dense_mode = h.dense_mode)
    (hrefs : arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena)
    (hcref : cref ∈ arenaClauseRefs h vs.arena) (hng_vs : arenaClauseGarb vs.arena cref = false)
    (hout : ∀ q, q < cref ∨ cref + 3 + arenaClauseSize vs.arena cref ≤ q → ar'[q]? = vs.arena[q]?)
    (hex : SparseWatchLargePairs0Except h vs cref P) :
    SparseWatchLargePairs0Except h' { vs with arena := ar' } cref P := by
  intro hdm' l hl
  have hl_h : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  have hprev := hex (hdm ▸ hdm') l hl_h
  have hwf_c := hw.arena.refs_wf cref hcref
  refine ⟨hprev.1, fun pr hmem => ?_⟩
  have hp := hprev.2 pr hmem
  refine ⟨hcv ▸ hp.1, hrefs ▸ hp.2.1, fun hng => ?_⟩
  by_cases hrc : pr.2.toNat = cref
  · rw [ite_eq_left hrc]
    have hp_sub := hp.2.2 (by rw [hrc]; exact hng_vs)
    rwa [ite_eq_left hrc] at hp_sub
  · rw [ite_eq_right hrc]
    have hwf_pr := hw.arena.refs_wf pr.2.toNat hp.2.1
    have hdisj := arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat pr.2.toNat cref hp.2.1 hcref
      (fun q hq => by
        have := (hw.arena.refs_wf q hq).1; have := (hw.arena.refs_wf q hq).2.2.1; omega)
      hrc
    have ho_q : ∀ q, pr.2.toNat ≤ q → q < pr.2.toNat + 3 + arenaClauseSize vs.arena pr.2.toNat →
        ar'[q]? = vs.arena[q]? := fun q _ _ => by
      rcases hdisj with ⟨_, _⟩ | ⟨_, _⟩
      · exact hout q (Or.inl (by have := hwf_pr.2.2.1; omega))
      · exact hout q (Or.inr (by have := hwf_c.2.2.1; omega))
    have hng_r : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      have h0 := ho_q pr.2.toNat (Nat.le_refl _) (by have := hwf_pr.2.1; omega)
      rwa [h0] at hng
    have hp_sub := hp.2.2 hng_r
    rw [ite_eq_right hrc] at hp_sub
    have h3 := ho_q (pr.2.toNat + 3) (by omega) (by have := hwf_pr.2.1; omega)
    have h4 := ho_q (pr.2.toNat + 4) (by omega) (by have := hwf_pr.2.1; omega)
    rwa [h3, h4]

public theorem otfs_garb_pres_of_out {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {cref : Nat}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hcref : cref ∈ arenaClauseRefs h vs.arena)
    (hout : ∀ q, q < cref ∨ cref + 3 + arenaClauseSize vs.arena cref ≤ q → ar'[q]? = vs.arena[q]?) :
    ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref →
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
  intro r hr hrc
  have hwf_c := hw.arena.refs_wf cref hcref
  have hwf_r := hw.arena.refs_wf r hr
  have hdisj := arenaScanRefs_disjoint_otfs 0 h.arena_len.toNat r cref hr hcref
    (fun q hq => by have := (hw.arena.refs_wf q hq).1; have := (hw.arena.refs_wf q hq).2.2.1; omega)
    hrc
  have hq : ar'[r]? = vs.arena[r]? := by
    rcases hdisj with ⟨_, _⟩ | ⟨_, _⟩
    · exact hout r (Or.inl (by have := hwf_r.2.1; omega))
    · exact hout r (Or.inr (by have := hwf_c.2.2.1; omega))
  unfold arenaClauseGarb arenaHdr; rw [hq]

public theorem otfs_restore_after_swap_bp {F0 : CNF Nat} {F_cur : List (List Nat)} {idx_u : Nat}
    {h_oom h : FullHdr} {vs4 : ArrVals} {cref l0 l1 : BitVec 32}
    (hoom_eq : h_oom = h.set_oom 1#64)
    (hw4_mid : DeduceCutCoreInvW F0 F_cur idx_u h_oom vs4)
    (hex : SparseWatchLargePairs0Except h vs4 cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat))
    (har4_3 : vs4.arena[cref.toNat + 3]? = some l0)
    (har4_4 : vs4.arena[cref.toNat + 4]? = some l1) :
    DeduceCutCoreInvW F0 F_cur idx_u h vs4 ∧ SparseWatchLargePairs0 h vs4 := by
  have hcv : h.cur_vars = h_oom.cur_vars := by rw [hoom_eq]; cases h; rfl
  have hal : h.arena_len = h_oom.arena_len := by rw [hoom_eq]; cases h; rfl
  have hte : h.trail_end = h_oom.trail_end := by rw [hoom_eq]; cases h; rfl
  have hcl : h.cur_level = h_oom.cur_level := by rw [hoom_eq]; cases h; rfl
  have hdm : h.dense_mode = h_oom.dense_mode := by rw [hoom_eq]; cases h; rfl
  have hinc : h.inconsistent = h_oom.inconsistent := by rw [hoom_eq]; cases h; rfl
  have hwl : h.wlen = h_oom.wlen := by rw [hoom_eq]; cases h; rfl
  have hlp4 : SparseWatchLargePairs0 h vs4 := fun hdm0 l hl => by
    have hex_l := hex hdm0 l hl
    refine ⟨hex_l.1, fun pr hmem => ?_⟩
    have hpr := hex_l.2 pr hmem
    refine ⟨hpr.1, hpr.2.1, fun _ hng => ?_⟩
    have hsub := hpr.2.2 hng
    by_cases hrc : pr.2.toNat = cref.toNat
    · rw [ite_eq_left hrc] at hsub
      rcases hsub with rfl | rfl
      · left; rw [hrc, har4_3, Option.getD_some]
      · right; rw [hrc, har4_4, Option.getD_some]
    · rw [ite_eq_right hrc] at hsub; exact hsub
  have hw0 := hw4_mid.watches
  have hmw : SparseWatchesInv F_cur h vs4.arena vs4.watch_vec vs4.watch_stk :=
    { bounds := fun l hl => hwl ▸ hw0.bounds l (hcv ▸ hl)
      pos_off := fun l hl => hw0.pos_off l (hcv ▸ hl)
      disjoint := fun l1 l2 a1 a2 => hw0.disjoint l1 l2 (hcv ▸ a1) (hcv ▸ a2)
      no_sentinel := fun l hl => hw0.no_sentinel l (hcv ▸ hl)
      slices := fun l hl => sparseWatchSliceOk_mono (hcv ▸ Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal])
        (fun _ _ _ => rfl) (hw0.slices l (hcv ▸ hl))
      srch_ok := by unfold arenaClauseRefs; rw [hal]; exact hw0.srch_ok
      large_pairs_ok := fun l hl => by
        have hp0 := hlp4 (hdm.trans hw4_mid.dense_zero) l hl
        exact ⟨hp0.1, fun pr hmem => ⟨(hp0.2 pr hmem).1, (hp0.2 pr hmem).2.1,
          fun _ hng => (hp0.2 pr hmem).2.2 rfl hng⟩⟩ }
  have hw4 := deduceCutCoreInvW_with_watches (h' := h) (wso := vs4.wsort)
    hw4_mid hcv hal hte hcl hdm hinc hmw
  have hvs_eq :
      ({ vs4 with watch_vec := vs4.watch_vec, watch_stk := vs4.watch_stk,
                  wsort := vs4.wsort } : ArrVals) =
        vs4 := by cases vs4; rfl
  rw [hvs_eq] at hw4
  exact ⟨hw4, hlp4⟩

public structure OtfsTailCtx (F0 : CNF Nat) (F_cur : List (List Nat)) (cut idx_u old_sz : Nat)
    (h h2 : FullHdr) (vs vs2 : ArrVals) (cref l0 uip : BitVec 32) : Prop where
  hok : OtfsLargeOk h vs
  hw : DeduceCutCoreInvW F0 F_cur cut h vs
  hok2 : OtfsLargeOk h2 vs2
  hw2 : DeduceCutCoreInvW F0 F_cur cut h2 vs2
  hoom2 : h2.oom ≠ 0#64
  hpr2 : OtfsLargeHdrPres h h2
  hrefs_v12 : arenaClauseRefs h2 vs2.arena = arenaClauseRefs h vs.arena
  hvs2_ar : vs2.arena = (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip
  hvs2_trl : vs2.trail = vs.trail
  hvs2_rsn : vs2.reason = vs.reason
  hvs2_lvl : vs2.level = vs.level
  hcref : cref.toNat ∈ arenaClauseRefs h vs.arena
  hng : arenaClauseGarb vs.arena cref.toNat = false
  hcref2 : cref.toNat ∈ arenaClauseRefs h2 vs2.arena
  hng2 : arenaClauseGarb vs2.arena cref.toNat = false
  hsz2 : arenaClauseSize vs2.arena cref.toNat = old_sz
  hiu_cut : idx_u < cut
  hiu_te : idx_u < h.trail_end.toNat
  ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat
  hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref
  hlu_eq : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
  hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause
    ((arenaClauseLits vs.arena cref.toNat).filter fun l => decide (l ≠ uip.toNat ∧
      (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨ l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
        l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat))))
  h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat
  h4_old : 4 ≤ old_sz
  huip_bd : uip.toNat < 2 * h.cur_vars.toNat
  hlits : ∀ j < old_sz, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

public theorem otfs_hdr_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u nsz old_sz : Nat}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {cref l0 uip : BitVec 32}
    {ar_cur fl_g ar3 : List (BitVec 32)} {origMap : List Nat} {hdr_fin : BitVec 32}
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hinv : OtfsShrinkInv h vs vs2.arena cref l0 uip old_sz 0 old_sz nsz ar_cur origMap)
    (hfl_l : fl_g.length = h2.max_vars.toNat) (har3_l : ar3.length = h.arena_cap.toNat)
    (hgb_f : (hdr_fin &&& phGarb) = (arenaHdr vs2.arena cref.toNat &&& phGarb))
    (hsh_f : (hdr_fin &&& phShrk) = ((if (arenaHdr vs2.arena cref.toNat &&& phShrk) = 0#32
      then arenaHdr vs2.arena cref.toNat ||| phShrk else arenaHdr vs2.arena cref.toNat) &&& phShrk))
    (hhdr3 : ar3[cref.toNat]? = some hdr_fin)
    (hsrch3 : ar3[cref.toNat + 1]? = some 2#32)
    (hsz3 : ar3[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad3 : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar3[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]?)
    (hs3 : (arenaHdr vs2.arena cref.toNat &&& phShrk) = 0#32 →
      ar3[cref.toNat + 3 + old_sz - 1]? = some 0xFFFFFFFF#32)
    (hk3 : (arenaHdr vs2.arena cref.toNat &&& phShrk) ≠ 0#32 →
      ar3[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]?)
    (hout3 : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar3[q]? = vs2.arena[q]?)
    (hmap3 : ∀ k < nsz, ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?) :
    let vs3 := { vs2 with flags := fl_g, arena := ar3 }
    OtfsLargeOk h2 vs3 ∧ DeduceCutCoreInvW F0 F_cur idx_u h2 vs3 ∧
    arenaClauseRefs h2 ar3 = arenaClauseRefs h2 vs2.arena ∧ cref.toNat ∈ arenaClauseRefs h2 ar3 ∧
    arenaClauseSize ar3 cref.toNat = nsz ∧ arenaClauseGarb ar3 cref.toNat = false ∧
    ar3[cref.toNat + 3]? = some l0 ∧ (∀ l ∈ arenaClauseLits ar3 cref.toNat,
      l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) ∧
    (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat := by
  have hmv2 := otfs_hmv ctx.hpr2; have hac2 := otfs_hac ctx.hpr2; have hal2 := otfs_hal ctx.hpr2
  have hte2 := otfs_hte ctx.hpr2; have hcl2 := otfs_hcl ctx.hpr2; have h3o := ctx.h3o
  let hdr0 := arenaHdr vs2.arena cref.toNat; let hdr_can := if (hdr0 &&& phShrk) = 0#32
    then hdr0 ||| phShrk else hdr0; let ar3_can := ar3.set cref.toNat hdr_can
  have hcr_lt_ar3 : cref.toNat < ar3.length := har3_l ▸ by omega
  have hcan_ne : ∀ j, j ≠ cref.toNat → ar3_can[j]? = ar3[j]? := fun j hj =>
    List.getElem?_set_ne (Ne.symm hj)
  have har3_eq_set : ar3 = ar3_can.set cref.toNat hdr_fin := by
    dsimp only [ar3_can]; rw [List.set_set, show hdr_fin = ar3[cref.toNat]'hcr_lt_ar3 from
      (Option.some.inj (by rw [← List.getElem?_eq_getElem hcr_lt_ar3]; exact hhdr3)).symm]
    exact (List.set_getElem_self hcr_lt_ar3).symm
  let w2 := ctx.hw2.watches; let vs0 : ArrVals :=
    { vs with watch_vec := vs2.watch_vec, watch_stk := vs2.watch_stk, wsort := vs2.wsort }
  have hmw0 : SparseWatchesInv F_cur h2 vs.arena vs2.watch_vec vs2.watch_stk :=
    { bounds := w2.bounds, pos_off := w2.pos_off,
      disjoint := w2.disjoint, no_sentinel := w2.no_sentinel
      slices := fun l hl => sparseWatchSliceOk_mono (Nat.le_refl _)
        (fun r hr => by rw [ctx.hrefs_v12] at hr; unfold arenaClauseRefs at hr ⊢; rwa [hal2])
        (fun _ _ _ => rfl) (w2.slices l hl)
      srch_ok := by unfold arenaClauseRefs; rw [hal2]; exact ctx.hw.watches.srch_ok
      large_pairs_ok := fun l hl => by
        have hp := w2.large_pairs_ok l hl
        refine ⟨hp.1, fun pr hmem => ⟨(hp.2 pr hmem).1,
          by have hmem' : pr.2.toNat ∈ arenaClauseRefs h vs.arena :=
               ctx.hrefs_v12 ▸ (hp.2 pr hmem).2.1
             unfold arenaClauseRefs at hmem' ⊢; rwa [hal2], fun ho => absurd ho ctx.hoom2⟩⟩ }
  have hok0 : OtfsLargeOk h2 vs0 := otfsLargeOk_with ctx.hok ctx.hpr2 ctx.hok2.wlen_le
    (hac2 ▸ ctx.hok.arena_len_arr) (hmv2 ▸ ctx.hok.level_len) (hmv2 ▸ ctx.hok.flags_len)
    ctx.hok2.watch_vec_len ctx.hok2.watch_stk_len ctx.hok2.wsort_len ctx.hok.glue_used_len
  have hw0 := otfs_cutCore_watches (wso' := vs2.wsort) ctx.hw ctx.hpr2 hmw0
  have hok2f := otfsLargeOk_with (vs' := { vs2 with flags := fl_g }) ctx.hok2
    (otfsLargeHdrPres_refl h2) ctx.hok2.wlen_le ctx.hok2.arena_len_arr ctx.hok2.level_len hfl_l
    ctx.hok2.watch_vec_len ctx.hok2.watch_stk_len ctx.hok2.wsort_len ctx.hok2.glue_used_len
  have hsz_vs : arenaClauseSize vs.arena cref.toNat = old_sz := by
    rw [← ctx.hsz2]; unfold arenaClauseSize
    rw [ctx.hvs2_ar, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  obtain ⟨_, hw_c, hrefs_c, hcref_c, hsz_c, hng_c, h_l0, hlits_c, h4_lt⟩ :=
    otfs_large_shrink_ok hok0 hw0 ctx.hoom2 hok2f (deduceCutCoreInvW_with_flags ctx.hw2 fl_g)
      ctx.hvs2_trl ctx.hvs2_rsn ctx.hvs2_lvl (by unfold arenaClauseRefs; rw [hal2]; exact ctx.hcref)
      ctx.hng ctx.hcref2 ctx.hng2 (ctx.hsz2.trans hsz_vs.symm) ctx.hiu_cut (hte2 ▸ ctx.hiu_te)
      ctx.ht_u ctx.hr_u (hcl2 ▸ ctx.hlu_eq) ctx.hent_f hnsz3 (hsz_vs.symm ▸ hnsz_lt) hinv.hlen_map
      hinv.hpw (fun p hp => hsz_vs.symm ▸ hinv.hlt_map p hp) hinv.h01
      (fun p hp2 hplt hpos => hinv.hcov p hp2 (hsz_vs ▸ hplt) hpos)
      (fun k hk => by rw [hcan_ne _ (by omega)]; exact hmap3 k hk) (by simp [ar3_can, har3_l, hac2])
      (by dsimp only [ar3_can, hdr_can]; rw [List.getElem?_set_self hcr_lt_ar3]; rfl)
      (by rw [hcan_ne _ (by omega)]; exact hsrch3)
      (by rw [hcan_ne _ (by omega)]; exact hsz3)
      (fun j hj1 hj2 => by rw [hcan_ne _ (by omega)]; exact hpad3 j hj1 (hsz_vs ▸ hj2))
      (fun hs => by rw [hsz_vs, hcan_ne _ (by omega)]; exact hs3 hs)
      (fun hk => by rw [hsz_vs, hcan_ne _ (by omega)]; exact hk3 hk) (fun i hi => by
        rw [hsz_vs] at hi; rw [hcan_ne i (by rcases hi with h1 | h1 <;> omega)]; exact hout3 i hi)
  have harc_hdr : arenaHdr ar3_can cref.toNat = hdr_can := by
    unfold arenaHdr; dsimp only [ar3_can]; rw [List.getElem?_set_self hcr_lt_ar3, Option.getD_some]
  have hgb_can : (hdr_fin &&& phGarb) = (arenaHdr ar3_can cref.toNat &&& phGarb) := by
    rw [harc_hdr, hgb_f]; dsimp only [hdr_can]
    split <;> first | exact (bv32_or_shrk_bits hdr0).1.symm | rfl
  have hsh_can : (hdr_fin &&& phShrk) = (arenaHdr ar3_can cref.toNat &&& phShrk) := harc_hdr ▸ hsh_f
  obtain ⟨hw_fin, hrefs_fin, hprops_fin⟩ := arenaHdr_upd_preserves_cutCore hw_c
    (by simp [ar3_can, har3_l]; exact hac2 ▸ ctx.hok2.arena_len_le)
    rfl rfl rfl rfl rfl rfl rfl hcref_c hsh_can (Or.inl hgb_can)
  rw [← har3_eq_set] at hw_fin hrefs_fin hprops_fin
  have hok3 := otfsLargeOk_with (vs' := { vs2 with flags := fl_g, arena := ar3 }) ctx.hok2
    (otfsLargeHdrPres_refl h2) ctx.hok2.wlen_le (har3_l ▸ hac2 ▸ rfl) ctx.hok2.level_len hfl_l
    ctx.hok2.watch_vec_len ctx.hok2.watch_stk_len ctx.hok2.wsort_len ctx.hok2.glue_used_len
  exact ⟨hok3, hw_fin, hrefs_fin.trans hrefs_c, (hrefs_fin.trans hrefs_c) ▸ ctx.hcref2,
    (hprops_fin _ hcref_c).1.trans hsz_c, ((hprops_fin _ hcref_c).2.2.2 hgb_can).trans hng_c,
    by rw [har3_eq_set, List.getElem?_set_ne (by omega)]; exact h_l0,
    fun l hl => hlits_c l ((hprops_fin _ hcref_c).2.1 ▸ hl),
    by rw [har3_eq_set, List.getElem?_set_ne (by omega)]; exact h4_lt⟩

public abbrev OtfsShrkArrPost (vs2 vs : ArrVals) (cref hdr0 : BitVec 32)
    (old_sz nsz : Nat) (origMap : List Nat) (ar3 : List (BitVec 32)) : Prop :=
  ∃ hdr_fin, (hdr_fin &&& phGarb) = (hdr0 &&& phGarb) ∧ (hdr_fin &&& phShrk) =
      ((if (hdr0 &&& phShrk) = 0#32 then hdr0 ||| phShrk else hdr0) &&& phShrk) ∧
    ar3[cref.toNat]? = some hdr_fin ∧ ar3[cref.toNat + 1]? = some 2#32 ∧
    ar3[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz) ∧
    (∀ j, nsz ≤ j → j < old_sz - 1 → ar3[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]?) ∧
    ((hdr0 &&& phShrk) = 0#32 → ar3[cref.toNat + 3 + old_sz - 1]? = some 0xFFFFFFFF#32) ∧
    ((hdr0 &&& phShrk) ≠ 0#32 →
      ar3[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]?) ∧
    (∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar3[q]? = vs2.arena[q]?) ∧
    (∀ k < nsz, ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce