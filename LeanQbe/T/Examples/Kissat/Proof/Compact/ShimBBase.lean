/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Legacy-to-Canonical Bridge Primitives for `Compact-B` (`Proof.Compact.ShimBBase`)

Pure invariant bridges, `compactExtraFrame`, `FullMem` / `FullM6HdrMem` open & reconstruct lemmas,
and `compactArena{Pre,Post}` / `toFullHdr_of_scratchMod` helpers shared by `Proof.Compact.ShimB`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Compact.ShimB

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
open LeanQbe.T.Examples.Kissat.Proofs.Compact

/-! ## 1. Pure Invariant & M6 Bridges -/

public theorem compactBijOk_of_legacy {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : Proof.Compact.Spec.CompactBijOk old_cv ncv vals map inv) :
    Spec.Compact.CompactBijOk old_cv ncv vals map inv :=
  ⟨h.ncv_le, h.old_cv_lt, h.map_ok, h.inv_ok⟩

public theorem compactBijOk_to_legacy {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : Spec.Compact.CompactBijOk old_cv ncv vals map inv) :
    Proof.Compact.Spec.CompactBijOk old_cv ncv vals map inv :=
  ⟨h.ncv_le, h.old_cv_lt, h.map_ok, h.inv_ok⟩

public theorem compactUnmapBinSliceOk_of_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState} {nlit p rem : Nat}
    (h : Proof.Compact.Spec.CompactUnmapBinSliceOk ncv inv F_cur k nlit p rem) :
    Spec.Compact.CompactUnmapBinSliceOk ncv inv F_cur k.wstk nlit p rem := by
  induction h with
  | empty => exact .empty
  | bin hw hf hne hlt hent _ ih => exact .bin hw hf hne hlt hent ih

public theorem compactUnmapBinSliceOk_to_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState} {nlit p rem : Nat}
    (h : Spec.Compact.CompactUnmapBinSliceOk ncv inv F_cur k.wstk nlit p rem) :
    Proof.Compact.Spec.CompactUnmapBinSliceOk ncv inv F_cur k nlit p rem := by
  induction h with
  | empty => exact .empty
  | bin hw hf hne hlt hent _ ih => exact .bin hw hf hne hlt hent ih

public theorem compactUnmapBinsOk_of_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Compact.Spec.CompactUnmapBinsOk ncv inv F_cur k) :
    Spec.Compact.CompactUnmapBinsOk ncv inv F_cur k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, h.empty_hi,
   fun l hl => compactUnmapBinSliceOk_of_legacy (h.slices l hl)⟩

public theorem compactUnmapBinsOk_to_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Compact.CompactUnmapBinsOk ncv inv F_cur k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Compact.Spec.CompactUnmapBinsOk ncv inv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, h.empty_hi,
   fun l hl => compactUnmapBinSliceOk_to_legacy (h.slices l hl)⟩

public theorem compactArrs_nodup : compactArrs.Nodup := by decide
public theorem compactArrs_min_stk : ArrayFieldTag.min_stk ∉ compactArrs := by decide

public theorem compactHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap) :
    CompactHdrBounds (toFullHdr c s) :=
  have hcap := hdr_cap_toNat_eqs c s
  have hel := hdr_extend_len_toNat hext
  ⟨denseHdrBounds_of_legacy hlen, hcap.2.2.2.2.2.2.1.symm ▸ c.hext,
   by rw [hel, hcap.2.2.2.2.2.2.1]; exact hext,
   hcap.2.2.2.1.symm ▸ c.hdel⟩

public theorem fullLitMarksClear_of_extra {c : FullCfg} {as : List ArrayFieldTag}
    (hmrk : .mark ∉ as) (hlm : .lit_mark ∉ as) {s_ex s : FullState}
    (hout : ∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a)
    (hmk : FullLitMarksClear c s_ex) : FullLitMarksClear c s :=
  ⟨fun v hv => by
    have heq : s.core.mrk = s_ex.core.mrk := hout .mark hmrk
    rw [heq]; exact hmk.1 v hv,
   fun l hl => by
    have heq : s.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark hlm
    rw [heq]; exact hmk.2 l hl⟩

/-! ## 2. `compactExtraFrame` Open / Reconstruct & `FullM6HdrInv` Bridges -/

@[expose] public def compactExtraFrame (c0 : FullCfg) (hp : BitVec 64) (h : FullHdr)
    (m : Mem 64) : Prop :=
  ∃ c : FullCfg, FullCfgCompat c0 c ∧ FullM6HdrCfgOk c ∧
    h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat ∧
    denseExtraFrame c compactArrs (fun s_ex _ => FullLitMarksClear c s_ex) hp h m

public theorem compactFrameOk_extra (c0 : FullCfg) :
    CompactFrameOk (compactExtraFrame c0) := by
  rintro hp h h' m ⟨hcfg_rel, htl, hmcl, hcv, hte, hpr, hel⟩
    ⟨c, hcmp0, hcfg, hte_le, hpr_le, s_ex, rfl, hcs, hlen_ex, htl0, hmcl0, hel0, hmk0, hm_arr⟩
  have hcmp := CompactCfgCompat.of_cfgEq hcfg_rel
  have hec_c : h.extend_cap.toNat = c.extend_cap := by
    change h.cfg.extend_cap.toNat = c.extend_cap
    rw [congrArg FullHdrCfg.extend_cap hcs]; exact (hdr_cap_toNat_eqs c s_ex).2.2.2.2.2.2.1
  have hec_c' : h'.extend_cap.toNat = c.extend_cap := by
    rw [← hcmp.extend_cap_eq] at hec_c; exact hec_c
  have hel' : h'.extend_len.toNat ≤ c.extend_cap := by
    rw [← hec_c']; exact hel (hec_c.symm ▸ hel0)
  rw [ArrSet.congr_hdr hcfg_rel] at hm_arr
  exact ⟨c, hcmp0, hcfg, hte ▸ hcv ▸ hte_le, hpr ▸ hte ▸ hpr_le,
    s_ex, rfl, hcs.trans hcfg_rel, hlen_ex, htl ▸ htl0, hmcl ▸ hmcl0, hel', hmk0, hm_arr⟩

public theorem compactExtraFrame_te_pr {c0 : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ P ⋆ compactExtraFrame c0 hp h ⋆ R) m) :
    h.trail_end.toNat ≤ h.cur_vars.toNat ∧ h.propagated.toNat ≤ h.trail_end.toNat := by
  rw [sep_iff] at hm; rcases hm with ⟨m123, _, _, _, hm123, _⟩
  rw [sep_iff] at hm123; rcases hm123 with ⟨_, _, _, _, _, _, _, _, hte, hpr, _⟩
  exact ⟨hte, hpr⟩

public theorem open_compact {c0 c : FullCfg} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hcmp : FullCfgCompat c0 c) (hcfg : FullM6HdrCfgOk c)
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap)
    (hmk : FullLitMarksClear c s) (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c0.hdr) ⋆ ArrSet (toFullHdr c s) compactArrs (toArrVals s) ⋆
      compactExtraFrame c0 c0.hdr (toFullHdr c s) ⋆ R) m := by
  have hm1 := open_dense compactArrs_nodup hlen hext
    (P_ex := fun s_ex _ => FullLitMarksClear c s_ex) hmk hm
  have hb := denseHdrBounds_of_legacy hlen
  rw [← hcmp.hdr]
  refine sep_mono (fun _ h2 => ?_) hm1
  exact sep_mono_r (fun _ hF => ⟨c, hcmp, hcfg, hb.trail_end_le, hb.propagated_le, hF⟩) h2

public theorem open_compactM6 {c0 c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcmp : FullCfgCompat c0 c) (hcfg : FullM6HdrCfgOk c)
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap)
    (hmk : FullLitMarksClear c s) (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c0.hdr) ⋆ array64 (c0.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s) compactArrs (toArrVals s) ⋆
      compactExtraFrame c0 c0.hdr (toFullHdr c s) ⋆ R) m := by
  have hm1 := open_denseM6 compactArrs_nodup hlen hext
    (P_ex := fun s_ex _ => FullLitMarksClear c s_ex) hmk hm
  have hb := denseHdrBounds_of_legacy hlen
  rw [← hcmp.hdr]
  refine sep_mono (fun _ h2 => ?_) hm1
  exact sep_mono_r (fun _ hF => ⟨c, hcmp, hcfg, hb.trail_end_le, hb.propagated_le, hF⟩) h2

public theorem reconstruct_compact {c0 : FullCfg} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen_vs : ArrLensOk h compactArrs vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ compactExtraFrame c0 hp h ⋆ R) m) :
    ∃ (c : FullCfg) (s_ex s : FullState),
      FullCfgCompat c0 c ∧ FullM6HdrCfgOk c ∧
      hp = c.hdr ∧ s_ex.LengthsOk c ∧ FullLitMarksClear c s_ex ∧
      toFullHdr c s = h ∧ s.LengthsOk c ∧ s.scratch.extend_len ≤ c.extend_cap ∧
      (∀ a ∈ compactArrs, (toArrVals s) a = vs a) ∧
      (∀ a ∉ compactArrs, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧ s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧ s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧ s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧ s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧ s.core.dense_mode = h.dense_mode ∧
      s.core.inconsistent = h.inconsistent ∧ s.core.oom = h.oom ∧
      s.core.d_cur = h.d.cur ∧ s.core.d_val = h.d.val ∧ s.core.probing = h.probing ∧
      (FullMem c s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m123, m4, hu1, hd1, hm123, hm4⟩
  rw [sep_iff] at hm123; rcases hm123 with ⟨m12, m3, hu2, hd2, hm12, c, hcmp, hcfg, _, _, hm3⟩
  have hm' : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆
      denseExtraFrame c compactArrs (fun s_ex _ => FullLitMarksClear c s_ex) hp h ⋆ R) m :=
    sep_iff.mpr ⟨m123, m4, hu1, hd1, sep_iff.mpr ⟨m12, m3, hu2, hd2, hm12, hm3⟩, hm4⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hmk, hhdr, hlen_s, hel, hin, hout,
    hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hexl, hfu, hdm, hinc, hoom, hdc, hdv, hpb, hm_f⟩ :=
    reconstruct_dense compactArrs_nodup compactArrs_min_stk hb hlen_vs hm'
  exact ⟨c, s_ex, s, hcmp, hcfg, rfl, hlen_ex, hmk, hhdr, hlen_s, hel, hin, hout,
    hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hexl, hfu, hdm, hinc, hoom, hdc, hdv, hpb, hm_f⟩

public theorem reconstruct_compactM6 {c0 : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen_vs : ArrLensOk h compactArrs vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
      compactExtraFrame c0 hp h ⋆ R) m) :
    ∃ (c : FullCfg) (s_ex s : FullState),
      FullCfgCompat c0 c ∧ FullM6HdrCfgOk c ∧
      hp = c.hdr ∧ FullLitMarksClear c s_ex ∧ toFullHdr c s = h ∧
      s.LengthsOk c ∧ s.scratch.extend_len ≤ c.extend_cap ∧
      (∀ a ∈ compactArrs, (toArrVals s) a = vs a) ∧
      (∀ a ∉ compactArrs, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧ s.core.arena_len = h.arena_len.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧ (FullM6HdrMem c ext s ⋆ R) m := by
  have hm_sw : (Eq (h.At hp) ⋆ ArrSet h compactArrs vs ⋆ compactExtraFrame c0 hp h ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨c, s_ex, s, hcmp, hcfg, rfl, _, hmk, hhdr, hlen_s, hel, hin, hout,
    hcv, hal, _, _, _, _, _, hcl, _, _, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_compact hb hlen_vs hm_sw
  exact ⟨c, s_ex, s, hcmp, hcfg, rfl, hmk, hhdr, hlen_s, hel, hin, hout, hcv, hal, hcl,
    fullM6_unfocus_fullMem hm_f⟩

public theorem fullArenaVarsNodup_compactArrs_to_legacy {s : FullState}
    {h : FullHdr} {vs : ArrVals} (hal : s.core.arena_len = h.arena_len.toNat)
    (hin : ∀ a ∈ compactArrs, (toArrVals s) a = vs a)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) : FullArenaVarsNodup s := by
  have har : s.core.arena = vs.arena := hin .arena (by decide)
  exact arenaVarsNodup_to_legacy (by rw [har, hal]; exact hnd)

public theorem fullLastLearnedWf_compactArrs_to_legacy {s : FullState}
    {h : FullHdr} {vs : ArrVals} (hal : s.core.arena_len = h.arena_len.toNat)
    (hin : ∀ a ∈ compactArrs, (toArrVals s) a = vs a)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) : FullLastLearnedWf s := by
  have har : s.core.arena = vs.arena := hin .arena (by decide)
  have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
  exact lastLearnedWf_to_legacy (by rw [har, hal, hll_eq]; exact hll)

public theorem fullM6HdrInv_of_compact {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s s_ex : FullState} {h : FullHdr} {vs : ArrVals}
    (hcfg : FullM6HdrCfgOk c) (hext_ok : M6HdrExtOk ext) (hlen_s : s.LengthsOk c)
    (hhdr : toFullHdr c s = h) (hcl_eq : s.core.cur_level = h.cur_level.toNat)
    (hext_le : s.scratch.extend_len ≤ c.extend_cap)
    (hin : ∀ a ∈ compactArrs, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ compactArrs, (toArrVals s) a = (toArrVals s_ex) a)
    (hmk : FullLitMarksClear c s_ex) (hcw : CoreWitnessInv F0 F_cur h vs)
    (hwat : DenseWatchLargeOk h vs)
    (hfd : FrameDecOk h vs.frame_dec) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hdm : h.dense_mode = 0#64) : FullM6HdrInv c F0 ext s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen_s
  have hcw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide)) (hin .reason (by decide))
      (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide))
      (hin .arena (by decide)) (hin .watch_stk (by decide)) hcw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide))
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have h1 : (toArrVals s).frame_dec = vs.frame_dec := hin .frame_dec (by decide)
    rw [hhdr]; change FrameDecOk h (toArrVals s).frame_dec; rwa [h1]
  have hcl_nat : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl_eq]
  have hw := coreWitnessInv_to_legacy hlen_s hcl_nat hfd_s hcw_s hwat_s
  have hmk_s := fullLitMarksClear_of_extra (by decide) (by decide) hout hmk
  have hnd_s := fullArenaVarsNodup_compactArrs_to_legacy (hhdr ▸ hal.symm) hin hnd
  have hll_s := fullLastLearnedWf_compactArrs_to_legacy (hhdr ▸ hal.symm) hin hll
  have hdm_s : s.core.dense_mode = 0#64 := by rw [← hhdr] at hdm; exact hdm
  exact ⟨hcfg, hext_ok, ⟨⟨hlen_s, F_cur, hw⟩, hmk_s, hnd_s, ⟨hll_s, hext_le⟩, hdm_s⟩⟩

public theorem fullM6HdrInv_to_compact {c : FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s : FullState} (hinv : FullM6HdrInv c F0 ext s) :
    M6Geom c.hdr ext ∧ CompactHdrBounds (toFullHdr c s) ∧
    ArrLensOk (toFullHdr c s) compactArrs (toArrVals s) ∧
    (∃ F_cur, CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s)) ∧
    FrameDecOk (toFullHdr c s) s.core.frame_dec ∧
    ArenaVarsNodup (toFullHdr c s).arena_len.toNat (toArrVals s).arena ∧
    LastLearnedWf (toFullHdr c s).arena_len.toNat (toArrVals s).arena
      (toArrVals s).last_learned ∧
    (toFullHdr c s).dense_mode = 0#64 ∧ FullLitMarksClear c s ∧
    s.LengthsOk c ∧ s.scratch.extend_len ≤ c.extend_cap := by
  rcases hinv with ⟨hcfg, hext_ok, hsp⟩
  obtain ⟨F_cur, hlen, hw, hmk, hnd, ⟨hll, hel⟩, hdm⟩ := hsp.exists_witness
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact ⟨⟨hcfg, hext_ok⟩, compactHdrBounds_of_legacy hlen hel,
    arrLensOk_of_legacy hlen (by decide), ⟨F_cur, coreWitnessInv_of_legacy hlen hw⟩,
    frameDecOk_of_legacy hlen hw, hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    hal.symm ▸ lastLearnedWf_of_legacy hll, hdm, hmk, hlen, hel⟩

/-! ## 3. Scratch-Modification, Arena & `CompactCfgCompat` Helpers -/

public theorem toFullHdr_of_scratchMod {c : FullCfg} {s s' : FullState}
    (hc : s'.core = s.core)
    (hs : ∀ f : ScratchField,
      f ≠ .work_stk1 → f ≠ .work_stk2 → f ≠ .extend_stk → f ≠ .extend_len →
        s'.scratch.getField f = s.scratch.getField f) :
    toFullHdr c s' = (toFullHdr c s).set_extend_len (BitVec.ofNat 64 s'.scratch.extend_len) := by
  have hf : ∀ f : ScratchField,
      f ∉ [.work_stk1, .work_stk2, .extend_stk, .extend_len] →
        s'.scratch.getField f = s.scratch.getField f := fun f hf' =>
    hs f (fun h => hf' (by simp [h])) (fun h => hf' (by simp [h]))
      (fun h => hf' (by simp [h])) (fun h => hf' (by simp [h]))
  unfold toFullHdr FullHdr.set_extend_len; simp only [hc]
  have h1 := hf .heap_len (by decide); have h2 := hf .scinc (by decide)
  have h3 := hf .rel_period (by decide); have h4 := hf .rel_limit (by decide)
  have h5 := hf .rel_wait (by decide); have h6 := hf .rel_u (by decide)
  have h7 := hf .rel_v (by decide); have h8 := hf .rel_trigger (by decide)
  have h9 := hf .conflicts (by decide); have h10 := hf .learned_lits (by decide)
  have h11 := hf .min_removed (by decide); have h12 := hf .delayed_len (by decide)
  have h13 := hf .stable (by decide); have h14 := hf .switched (by decide)
  have h15 := hf .mode_count (by decide); have h16 := hf .mode_confl_lim (by decide)
  have h17 := hf .mode_tick_lim (by decide); have h18 := hf .mode_saved_ticks (by decide)
  have h19 := hf .search_ticks (by decide); have h20 := hf .q_first (by decide)
  have h21 := hf .q_last (by decide); have h22 := hf .q_search_idx (by decide)
  have h23 := hf .q_search_stamp (by decide); have h24 := hf .q_cur_stamp (by decide)
  have h25 := hf .target_assigned (by decide); have h26 := hf .best_assigned (by decide)
  have h27 := hf .rephase_limit (by decide); have h28 := hf .rephased (by decide)
  have h29 := hf .reduce_limit (by decide); have h30 := hf .reductions (by decide)
  have h31 := hf .tier1 (by decide); have h32 := hf .tier2 (by decide)
  have h33 := hf .restarts (by decide); have h34 := hf .restart_limit (by decide)
  have h35 := hf .ema_fast_biased (by decide); have h36 := hf .ema_fast_exp (by decide)
  have h37 := hf .ema_slow_biased (by decide); have h38 := hf .ema_slow_exp (by decide)
  have h39 := hf .rng_state (by decide); have h40 := hf .chrono_levels (by decide)
  have h41 := hf .otfs_cnt (by decide); have h42 := hf .eager_sub_cnt (by decide)
  have h43 := hf .probe_limit (by decide); have h44 := hf .probings (by decide)
  have h45 := hf .elim_limit (by decide); have h46 := hf .eliminations (by decide)
  have h47 := hf .elim_bound (by decide); have h48 := hf .iterating (by decide)
  have h49 := hf .hbr_cnt (by decide); have h50 := hf .trans_cnt (by decide)
  have h51 := hf .viv_cnt (by decide); have h52 := hf .subst_cnt (by decide)
  have h53 := hf .cong_cnt (by decide); have h54 := hf .sweep_cnt (by decide)
  have h55 := hf .bve_cnt (by decide); have h56 := hf .bce_cnt (by decide)
  have h57 := hf .bva_cnt (by decide); have h58 := hf .walk_cnt_stat (by decide)
  have h59 := hf .fwd_sub_cnt (by decide); have h60 := hf .fwd_str_cnt (by decide)
  have h61 := hf .ant_sz (by decide); have h62 := hf .res_sz (by decide)
  dsimp only [FullScratch.getField] at *
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39,
    h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58,
    h59, h60, h61, h62]

public theorem toFullHdr_of_scratchMod_keep {c : FullCfg} {s s' : FullState}
    (hc : s'.core = s.core) (_hext : s.scratch.extend_len ≤ c.extend_cap)
    (hs : ∀ f : ScratchField,
      f ≠ .work_stk1 → f ≠ .work_stk2 → f ≠ .extend_stk →
        s'.scratch.getField f = s.scratch.getField f) :
    toFullHdr c s' = toFullHdr c s := by
  have hel : s'.scratch.extend_len = s.scratch.extend_len := hs .extend_len (by decide) (by decide)
    (by decide)
  rw [toFullHdr_of_scratchMod hc (fun f h1 h2 h3 _ => hs f h1 h2 h3), hel]
  have hbx : BitVec.ofNat 64 s.scratch.extend_len = (toFullHdr c s).extend_len := rfl
  rw [hbx]
  cases toFullHdr c s; rfl

public theorem compactArenaPre_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ncv : Nat} {inv : List (BitVec 32)} {s : FullState} {old_cv : BitVec 64}
    (hlen : s.LengthsOk c) (hcl_eq : s.core.cur_level = (toFullHdr c s).cur_level.toNat)
    (hpre : Spec.Compact.CompactArenaPre F0 F_cur ncv inv (toFullHdr c s) old_cv
      s.core.arena s.core.vals s.scratch.work_stk1 s.core.wvec s.core.wstk
      s.scratch.last_learned s.scratch.wsort)
    (hinv : s.scratch.work_stk2 = inv) :
    Proof.Compact.Spec.CompactArenaPre c F0 F_cur ncv s old_cv := by
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcv_eq : s.core.cur_vars = old_cv.toNat := by
    rw [← hcv, hpre.cur_vars_eq]
  have hcl_nat : s.core.cur_level = 0 := by rw [hcl_eq, hpre.root_level]; rfl
  refine ⟨hcv_eq ▸ hpre.ext_sound, arenaClausesInv_to_legacy (by
      rw [hcv_eq, ← hal]; exact hpre.arena_inv),
    arenaVarsNodup_to_legacy (hal ▸ hpre.nodup), hpre.dense_zero, hcl_nat, hcv_eq,
    hpre.ncv_le, compactBijOk_to_legacy (hinv ▸ hpre.bij), hpre.vals_tri, hpre.false_entails,
    compactUnmapBinsOk_to_legacy (by
      rw [hinv, hcv_eq, ← hwl]; exact hpre.bins_ok)⟩

public theorem compactBinsMask_elim {s s' : FullState}
    (h : AgreesExcept Proof.Compact.Spec.compactBinsMask s s') :
    s'.core = { s.core with
      wvec := s'.core.wvec, wstk := s'.core.wstk,
      wusable := s'.core.wusable, num_binary := s'.core.num_binary } ∧
    s'.scratch = s.scratch :=
  ⟨by rcases s with ⟨c1, sc1⟩; rcases s' with ⟨c2, sc2⟩
      cases c1; cases c2
      dsimp only [AgreesExcept, Proof.Compact.Spec.compactBinsMask] at h
      have hc := congrArg FullState.core h
      cases hc; rfl,
   by dsimp only [AgreesExcept, Proof.Compact.Spec.compactBinsMask] at h
      have hsc := congrArg FullState.scratch h
      dsimp only at hsc
      exact hsc⟩

public theorem compactVarsCoreMask_elim {k k' : FullCoreState}
    (h : AgreesExcept Proof.Compact.Spec.compactVarsCoreMask k k') :
    k'.arena_len = k.arena_len ∧ k'.wlen = k.wlen ∧ k'.inconsistent = k.inconsistent ∧
    k'.dense_mode = k.dense_mode ∧ k'.oom = k.oom ∧ k'.fuel = k.fuel ∧
    k'.arena = k.arena ∧ k'.wvec = k.wvec ∧ k'.wstk = k.wstk := by
  dsimp only [AgreesExcept, Proof.Compact.Spec.compactVarsCoreMask] at h
  refine ⟨
    by have h0 := congrArg FullCoreState.arena_len h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.wlen h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.inconsistent h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.dense_mode h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.oom h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.fuel h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.arena h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.wvec h; dsimp only at h0; exact h0,
    by have h0 := congrArg FullCoreState.wstk h; dsimp only at h0; exact h0⟩

public theorem compactArenaMask_elim {s s' : FullState}
    (h : AgreesExcept Proof.Compact.Spec.compactArenaMask s s')
    (hg : s'.core.arena_garbage = 0#64) :
    s'.core = { s.core with
      arena := s'.core.arena, arena_len := s'.core.arena_len, arena_garbage := 0#64,
      first_reducible := s'.core.first_reducible, num_irred := s'.core.num_irred,
      num_redundant := s'.core.num_redundant, wvec := s'.core.wvec, wstk := s'.core.wstk,
      wlen := s'.core.wlen, wusable := s'.core.wusable, num_binary := s'.core.num_binary,
      oom := s'.core.oom } ∧
    s'.scratch = { s.scratch with
      last_learned := s'.scratch.last_learned, wsort := s'.scratch.wsort } :=
  ⟨by rcases s with ⟨c1, sc1⟩; rcases s' with ⟨c2, sc2⟩
      cases c1; cases c2
      dsimp only [AgreesExcept, Proof.Compact.Spec.compactArenaMask] at h
      have hc := congrArg FullState.core h
      cases hc; dsimp only at hg; rw [hg],
   by rcases s with ⟨c1, sc1⟩; rcases s' with ⟨c2, sc2⟩
      cases sc1; cases sc2
      dsimp only [AgreesExcept, Proof.Compact.Spec.compactArenaMask] at h
      have hsc := congrArg FullState.scratch h
      cases hsc; rfl⟩

public theorem compactArenaPost_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ncv : Nat} {inv : List (BitVec 32)} {s s' : FullState} {old_cv ast : BitVec 64}
    (hlen : s.LengthsOk c) (hlen' : s'.LengthsOk c)
    (hcur : s.core.cur_vars = old_cv.toNat) (hinv : s.scratch.work_stk2 = inv)
    (hpost : Proof.Compact.Spec.CompactArenaPost F0 F_cur ncv s s' ast) :
    let h := toFullHdr c s
    let al' := BitVec.ofNat 64 s'.core.arena_len
    let wl' := BitVec.ofNat 64 s'.core.wlen
    toFullHdr c s' = compactArenaUpdHdr h al' s'.core.first_reducible
      s'.core.num_irred s'.core.num_redundant wl' s'.core.wusable s'.core.num_binary
      s'.core.oom ∧
    Spec.Compact.CompactArenaPost F0 F_cur ncv inv h old_cv ast al' wl' s'.core.oom
      s.core.arena s'.core.arena s.core.wvec s'.core.wvec s.core.wstk s'.core.wstk
      s'.scratch.last_learned s.scratch.wsort s'.scratch.wsort := by
  obtain ⟨hc_eq, hsc_eq⟩ := compactArenaMask_elim hpost.frame hpost.arena_garbage_zero
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold dimacsBound at hm ha hw
  have hal' := hlen'.core_ok.arena_len_le
  have hwl' := hlen'.core_ok.wlen_le
  have hal_c := (hdr_cap_toNat_eqs c s).2.1
  have hwl_c := (hdr_cap_toNat_eqs c s).2.2.1
  have hal_bv : (BitVec.ofNat 64 s'.core.arena_len).toNat = s'.core.arena_len :=
    ofNat64_toNat_of_lt (by omega)
  have hwl_bv : (BitVec.ofNat 64 s'.core.wlen).toNat = s'.core.wlen :=
    ofNat64_toNat_of_lt (by omega)
  have hcv_eq : s'.core.cur_vars = s.core.cur_vars := by rw [hc_eq]
  have hhdr_eq : toFullHdr c s' = compactArenaUpdHdr (toFullHdr c s)
      (BitVec.ofNat 64 s'.core.arena_len) s'.core.first_reducible
      s'.core.num_irred s'.core.num_redundant (BitVec.ofNat 64 s'.core.wlen)
      s'.core.wusable s'.core.num_binary s'.core.oom := by
    rcases s' with ⟨c2, sc2⟩; rcases s with ⟨c1, sc1⟩
    dsimp only at hc_eq hsc_eq
    conv => lhs; rw [hc_eq, hsc_eq]
    cases c1; cases sc1; rfl
  refine ⟨hhdr_eq, ?_⟩
  have hrefs := arenaClauseRefs_eq_legacy s'.core
  have hbin' := compactUnmapBinsOk_of_legacy (hinv ▸ hpost.bins_ok)
  have har' := hpost.arena_ok
  refine ⟨hal_bv.symm ▸ hal_c.symm ▸ hal', hwl_bv.symm ▸ hwl_c.symm ▸ hwl',
    hlen'.core_ok.arena_len_arr.trans hlen.core_ok.arena_len_arr.symm,
    hlen'.core_ok.wvec_len.trans hlen.core_ok.wvec_len.symm,
    hlen'.core_ok.wstk_len_arr.trans hlen.core_ok.wstk_len_arr.symm,
    hlen'.scratch_ok.last_learned_len,
    hlen'.scratch_ok.wsort_len.trans hlen.scratch_ok.wsort_len.symm,
    hpost.ret_cases, hpost.unsat_of_2, hpost.oom_of_3,
    by rw [hwl_bv, ← hcur, ← hcv_eq]; exact hbin',
    ⟨hal_bv.symm ▸ har'.len_ok,
      fun r hr => by
        rw [hal_bv] at hr ⊢
        have hwf := har'.refs_wf r (hrefs ▸ hr)
        simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf,
      fun r hr => by rw [hal_bv] at hr; exact har'.no_shrk r (hrefs ▸ hr),
      fun r hr => by rw [hal_bv] at hr; exact har'.no_garb r (hrefs ▸ hr),
      fun r hr => by rw [hal_bv] at hr; exact har'.srch_2 r (hrefs ▸ hr),
      fun r hr => by rw [hal_bv] at hr; exact har'.lits_lt r (hrefs ▸ hr),
      fun r hr => by rw [hal_bv] at hr; exact har'.nodup r (hrefs ▸ hr),
      fun r hr => by rw [hal_bv] at hr; rw [← hinv]; exact har'.entails r (hrefs ▸ hr)⟩,
    hal_bv.symm ▸ lastLearnedWf_of_legacy hpost.last_learned_wf⟩

public theorem compactCfgCompat_of_fullCompat {c c' : FullCfg} (hcmp : FullCfgCompat c c')
    (s s' : FullState) : CompactCfgCompat (toFullHdr c s) (toFullHdr c' s') := by
  have hmv : c.mv < 2 ^ 64 := by have := c.hmv; unfold dimacsBound at this; omega
  have hmv' : c'.mv < 2 ^ 64 := by have := c'.hmv; unfold dimacsBound at this; omega
  have hbva' : c'.bva_cap < 2 ^ 64 := by
    have := c'.hbva; have := c'.hmaxv; unfold dimacsBound at this; omega
  have hmx : c.max_vars < 2 ^ 64 := by have := c.hmaxv; unfold dimacsBound at this; omega
  have hcfg : { (toFullHdr c' s').cfg with
      mv := (toFullHdr c s).d.mv, bva_cap := (toFullHdr c s).bva_cap } = (toFullHdr c s).cfg := by
    rcases c with ⟨hdr, avail, mv, max_vars, bva_cap, nc, arena_cap, wcap, delayed_cap,
      red_cap, extend_cap, scratch_cap, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases c' with ⟨hdr', avail', mv', max_vars', bva_cap', nc', arena_cap', wcap', delayed_cap',
      red_cap', extend_cap', scratch_cap', _, _, _, _, _, _, _, _, _, _, _, _⟩
    obtain rfl : hdr' = hdr := hcmp.hdr; obtain rfl : avail' = avail := hcmp.avail
    obtain rfl : max_vars' = max_vars := hcmp.max_vars; obtain rfl : nc' = nc := hcmp.nc
    obtain rfl : arena_cap' = arena_cap := hcmp.arena_cap; obtain rfl : wcap' = wcap := hcmp.wcap
    obtain rfl : delayed_cap' = delayed_cap := hcmp.delayed_cap
    obtain rfl : red_cap' = red_cap := hcmp.red_cap
    obtain rfl : extend_cap' = extend_cap := hcmp.extend_cap
    obtain rfl : scratch_cap' = scratch_cap := hcmp.scratch_cap
    rfl
  refine ⟨hcfg, ?_, Or.inr ?_⟩
  · dsimp only [toFullHdr, toKissatDimacs]
    rw [ofNat64_toNat_of_lt hmv', ofNat64_toNat_of_lt hmv]; exact hcmp.mv_le
  · dsimp only [toFullHdr, toKissatDimacs]
    rw [ofNat64_toNat_of_lt hmv', ofNat64_toNat_of_lt hbva', ofNat64_toNat_of_lt hmx,
      ← hcmp.max_vars]
    exact c'.hbva.symm

public theorem reconstruct_arenaMem {c : FullCfg} {s : FullState} {h0 : FullHdr}
    {vs0 : ArrVals} {R0 : Mem 64 → Prop} {m0 : Mem 64}
    (hlen : s.LengthsOk c) (hb : DenseHdrBounds h0)
    (hlen_vs : ArrLensOk h0 compactArenaArrs vs0)
    (_hp : c.hdr = c.hdr) (hc0 : (toFullHdr c s).CfgEq h0)
    (htl : h0.tmp_len = (toFullHdr c s).tmp_len)
    (hmc : h0.min_clr_len = (toFullHdr c s).min_clr_len)
    (_hcv : h0.cur_vars = (toFullHdr c s).cur_vars)
    (_hte : h0.trail_end = (toFullHdr c s).trail_end)
    (_hpr : h0.propagated = (toFullHdr c s).propagated)
    (hm : (Eq (h0.At c.hdr) ⋆ ArrSet h0 compactArenaArrs vs0 ⋆
      (ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s) ⋆ c.pad) ⋆ R0) m0) :
    ∃ s_cur : FullState,
      toFullHdr c s_cur = h0 ∧ s_cur.LengthsOk c ∧
      (∀ a ∈ compactArenaArrs, (toArrVals s_cur) a = vs0 a) ∧
      (∀ a ∉ compactArenaArrs, (toArrVals s_cur) a = (toArrVals s) a) ∧
      (FullMem c s_cur ⋆ R0) m0 := by
  let s0 : FullState :=
    { core := { s.core with
        arena := vs0.arena, vals := vs0.values, wvec := vs0.watch_vec, wstk := vs0.watch_stk,
        cur_vars := 0, arena_len := 0, wlen := 0, trail_end := 0, propagated := 0,
        cur_level := 0, tmp_len := 0, min_clr_len := 0 }
      scratch := { s.scratch with
        work_stk1 := vs0.work_stk1, last_learned := vs0.last_learned, wsort := vs0.wsort,
        heap_len := 0, delayed_len := 0, extend_len := 0 } }
  let s_cur := s0.withHdr h0
  have hhdr0 : toFullHdr c s_cur = h0 := toFullHdr_withHdr hc0
  have hin0 : ∀ a ∈ compactArenaArrs, (toArrVals s_cur) a = vs0 a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout0 : ∀ a ∉ compactArenaArrs, (toArrVals s_cur) a = (toArrVals s) a := fun a ha => by
    cases a <;> first | exact absurd (by decide) ha | rfl
  have hcur_s := hdr_cur_toNat_eqs c s hlen
  have hcap_s := hdr_cap_toNat_eqs c s
  have hmv_eq : h0.max_vars.toNat = c.max_vars := by
    change h0.cfg.max_vars.toNat = c.max_vars
    rw [congrArg FullHdrCfg.max_vars hc0]; exact hcap_s.1
  have hac_eq : h0.arena_cap.toNat = c.arena_cap := by
    change h0.cfg.arena_cap.toNat = c.arena_cap
    rw [congrArg FullHdrCfg.arena_cap hc0]; exact hcap_s.2.1
  have hwc_eq : h0.wcap.toNat = c.wcap := by
    change h0.cfg.wcap.toNat = c.wcap
    rw [congrArg FullHdrCfg.wcap hc0]; exact hcap_s.2.2.1
  have hmx := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold dimacsBound at hmx ha hw
  have hcv_n : s_cur.core.cur_vars = h0.cur_vars.toNat := by
    simp only [s_cur, s0, withHdr_core_cur_vars]; exact keep_nat_eq (by decide) h0.cur_vars
  have hal_n : s_cur.core.arena_len = h0.arena_len.toNat := by
    simp only [s_cur, s0, withHdr_core_arena_len]; exact keep_nat_eq (by decide) h0.arena_len
  have hwl_n : s_cur.core.wlen = h0.wlen.toNat := by
    simp only [s_cur, s0, withHdr_core_wlen]; exact keep_nat_eq (by decide) h0.wlen
  have hte_n : s_cur.core.trail_end = h0.trail_end.toNat := by
    simp only [s_cur, s0, withHdr_core_trail_end]; exact keep_nat_eq (by decide) h0.trail_end
  have hpr_n : s_cur.core.propagated = h0.propagated.toNat := by
    simp only [s_cur, s0, withHdr_core_propagated]; exact keep_nat_eq (by decide) h0.propagated
  have htl_n : s_cur.core.tmp_len = h0.tmp_len.toNat := by
    simp only [s_cur, s0, withHdr_core_tmp_len]; exact keep_nat_eq (by decide) h0.tmp_len
  have hmc_n : s_cur.core.min_clr_len = h0.min_clr_len.toNat := by
    simp only [s_cur, s0, withHdr_core_min_clr_len]; exact keep_nat_eq (by decide) h0.min_clr_len
  have hlen_cur : s_cur.LengthsOk c :=
    { core_ok :=
        { hlen.core_ok with
          vals_len := by
            have h1 := hlen_vs .values (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .values (by decide))).trans (hmv_eq ▸ h1)
          wvec_len := by
            have h1 := hlen_vs .watch_vec (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .watch_vec (by decide))).trans (hmv_eq ▸ h1)
          arena_len_arr := by
            have h1 := hlen_vs .arena (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .arena (by decide))).trans (hac_eq ▸ h1)
          wstk_len_arr := by
            have h1 := hlen_vs .watch_stk (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .watch_stk (by decide))).trans (hwc_eq ▸ h1)
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := by rw [hcv_n, ← hmv_eq]; exact hb.cur_vars_le
          arena_len_le := by rw [hal_n, ← hac_eq]; exact hb.arena_len_le
          wlen_le := by rw [hwl_n, ← hwc_eq]; exact hb.wlen_le
          trail_end_le := by rw [hte_n, hcv_n]; exact hb.trail_end_le
          propagated_le := by rw [hpr_n, hte_n]; exact hb.propagated_le
          tmp_len_le := by
            rw [htl_n, htl, hcur_s.2.2.2.2.2.1]; exact hlen.core_ok.tmp_len_le
          min_clr_len_le := by
            rw [hmc_n, hmc, hcur_s.2.2.2.2.2.2]; exact hlen.core_ok.min_clr_len_le }
      scratch_ok :=
        { hlen.scratch_ok with
          wsort_len := by
            have h1 := hlen_vs .wsort (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .wsort (by decide))).trans (hmv_eq ▸ h1)
          work_stk1_len := by
            have h1 := hlen_vs .work_stk1 (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .work_stk1 (by decide))).trans (hmv_eq ▸ h1)
          last_learned_len := by
            have h1 := hlen_vs .last_learned (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h1
            exact (congrArg List.length (hin0 .last_learned (by decide))).trans h1 } }
  have hm_f0 : (FullMem c s_cur ⋆ R0) m0 := by
    rw [fullMem_carve_arrSet c s_cur compactArenaArrs compactArenaArrs_nodup, hhdr0]
    have ha1 : ArrSet h0 compactArenaArrs (toArrVals s_cur) = ArrSet h0 compactArenaArrs vs0 :=
      ArrSet.congr_vals hin0
    have ha2 : ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s_cur) =
        ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s) :=
      ArrSet.congr_vals fun a ha => hout0 a (by
        simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    change (Eq (h0.At c.hdr) ⋆ ArrSet h0 compactArenaArrs (toArrVals s_cur) ⋆
      ArrSet h0 (denseExtraTags compactArenaArrs) (toArrVals s_cur) ⋆ c.pad ⋆ R0) m0
    rw [ha1, ha2]
    exact sep_cast hm (by ac_rfl)
  exact ⟨s_cur, hhdr0, hlen_cur, hin0, hout0, hm_f0⟩

@[expose] public def arrTagSafeForScratch (fs : List ScratchField) : ArrayFieldTag → Bool
  | .walk_vals => decide (.walk_vals ∉ fs)
  | .phases => decide (.phases ∉ fs)
  | .phases_target => decide (.phases_target ∉ fs)
  | .phases_best => decide (.phases_best ∉ fs)
  | .walk_best => decide (.walk_best ∉ fs)
  | .heap => decide (.heap ∉ fs)
  | .pos => decide (.pos ∉ fs)
  | .shrink_stk => decide (.shrink_stk ∉ fs)
  | .q_prev => decide (.q_prev ∉ fs)
  | .q_next => decide (.q_next ∉ fs)
  | .q_stamp => decide (.q_stamp ∉ fs)
  | .wsort => decide (.wsort ∉ fs)
  | .work_stk1 => decide (.work_stk1 ∉ fs)
  | .work_stk2 => decide (.work_stk2 ∉ fs)
  | .tarjan_mark => decide (.tarjan_mark ∉ fs)
  | .tarjan_reach => decide (.tarjan_reach ∉ fs)
  | .score => decide (.score ∉ fs)
  | .sim_sig => decide (.sim_sig ∉ fs)
  | .glue_used => decide (.glue_used ∉ fs)
  | .last_learned => decide (.last_learned ∉ fs)
  | .delayed => decide (.delayed ∉ fs)
  | .red_refs => decide (.red_refs ∉ fs)
  | .extend_stk => decide (.extend_stk ∉ fs)
  | .scratch_buf => decide (.scratch_buf ∉ fs)
  | _ => true

public theorem arrSet_of_scratchMod {h : FullHdr} {s s' : FullState} {vs vs' : ArrVals}
    {skip : List ArrayFieldTag} {fs : List ScratchField}
    (hco : s'.core = s.core) (hmod : Proof.Spec.ScratchModifies fs s s')
    (hin : ∀ a ∈ compactArrs, (toArrVals s) a = vs a)
    (hsk : ∀ a ∈ skip, (toArrVals s') a = vs' a)
    (hout : ∀ a ∈ compactArrs, a ∉ skip → vs' a = vs a)
    (hs : ∀ a ∈ compactArrs, a ∉ skip → arrTagSafeForScratch fs a = true) :
    ArrSet h compactArrs (toArrVals s') = ArrSet h compactArrs vs' :=
  ArrSet.congr_vals fun a ha => by
    by_cases hmem : a ∈ skip
    · exact hsk a hmem
    · have h0 := hin a ha
      have h1 := hout a ha hmem
      have hs0 := hs a ha hmem
      rw [h1]
      cases a <;>
        (dsimp only [toArrVals, ArrVals.get] at h0 ⊢;
         simp only [arrTagSafeForScratch, decide_eq_true_eq] at hs0;
         first
         | (rw [hco]; exact h0)
         | exact (hmod .walk_vals hs0).trans h0
         | exact (hmod .phases hs0).trans h0
         | exact (hmod .phases_target hs0).trans h0
         | exact (hmod .phases_best hs0).trans h0
         | exact (hmod .walk_best hs0).trans h0
         | exact (hmod .heap hs0).trans h0
         | exact (hmod .pos hs0).trans h0
         | exact (hmod .shrink_stk hs0).trans h0
         | exact (hmod .q_prev hs0).trans h0
         | exact (hmod .q_next hs0).trans h0
         | exact (hmod .q_stamp hs0).trans h0
         | exact (hmod .wsort hs0).trans h0
         | exact (hmod .work_stk1 hs0).trans h0
         | exact (hmod .work_stk2 hs0).trans h0
         | exact (hmod .tarjan_mark hs0).trans h0
         | exact (hmod .tarjan_reach hs0).trans h0
         | exact (hmod .score hs0).trans h0
         | exact (hmod .sim_sig hs0).trans h0
         | exact (hmod .glue_used hs0).trans h0
         | exact (hmod .last_learned hs0).trans h0
         | exact (hmod .delayed hs0).trans h0
         | exact (hmod .red_refs hs0).trans h0
         | exact (hmod .extend_stk hs0).trans h0
         | exact (hmod .scratch_buf hs0).trans h0)

end LeanQbe.T.Examples.Kissat.Proof.Compact.ShimB
