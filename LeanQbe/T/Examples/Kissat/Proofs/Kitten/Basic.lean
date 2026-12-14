/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Pure `FullMem`-Free Kitten Workspace Helpers (`Proofs.Kitten.Basic`)

Helper lemmas connecting `Spec.Internal.InitWorkspaceHdrOk`, `Spec.Kitten.KittenHdrOk`,
`kittenWorkMem`, and raw workspace `region (hp + 1152#64) (avail - 1152)` splits/merges
(`0` `Proof.*` imports, `0` `public section`, `0` C-fn WP theorems).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem region_to_array_i32_local {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m := by
  simpa only [show (8 * 4 : Nat) = 32 from rfl] using
    LeanQbe.T.region_to_array_bits (b := 4) a k hk hm

/-- Positive `kittenMaxVars cap` guarantees `24576 ≤ cap` and `512 ≤ kittenMaxVars cap ≤ 8192`. -/
public theorem kittenMaxVars_pos_bounds {cap : Nat} (hpos : 0 < kittenMaxVars cap) :
    kittenMinScr ≤ cap ∧ 512 ≤ kittenMaxVars cap ∧ kittenMaxVars cap ≤ 8192 := by
  unfold kittenMaxVars kittenMinScr kittenMaxVCap at *
  by_cases hlt : cap < 24576
  · simp [hlt] at hpos
  · simp only [hlt, ↓reduceIte] at hpos ⊢
    split <;> omega

/-- Upgrade `InitWorkspaceHdrOk` + `0 < kittenMaxVars h.scratch_cap.toNat` to `KittenHdrOk`. -/
public theorem initWorkspaceHdrOk_to_kittenHdrOk {h : FullHdr} {hp cnf_ptr : BitVec 64}
    {availHdr j : Nat} {cnfBytes rest : List UInt8} {fuel : BitVec 64}
    (hw : InitWorkspaceHdrOk h hp availHdr cnf_ptr cnfBytes j rest fuel)
    (hpos : 0 < kittenMaxVars h.scratch_cap.toNat) :
    KittenHdrOk h hp availHdr (kittenMaxVars h.scratch_cap.toNat) :=
  { mv_lt := hw.mv_lt
    max_vars_eq := hw.max_vars_eq
    max_vars_lt := hw.max_vars_lt
    nc_lt := hw.nc_lt
    arena_cap_lt := hw.arena_cap_lt
    wcap_lt := hw.wcap_lt
    delayed_cap_lt := hw.delayed_cap_lt
    red_cap_lt := hw.red_cap_lt
    extend_cap_lt := hw.extend_cap_lt
    scratch_cap_lt := hw.scratch_cap_lt
    scr_ge := (kittenMaxVars_pos_bounds hpos).1
    maxV_eq := rfl
    maxV_pos := hpos
    avail_ge := hw.avail_ge
    hp_fit := hw.hp_fit
    hsize := hw.hsize
    ptrs_eq := hw.ptrs_eq
    watch_stk_eq := hw.watch_stk_eq
    delayed_eq := hw.delayed_eq
    red_refs_eq := hw.red_refs_eq
    extend_stk_eq := hw.extend_stk_eq
    scratch_buf_eq := hw.scratch_buf_eq
    cur_vars_le := hw.cur_vars_le
    arena_len_le := hw.arena_len_le
    wlen_le := hw.wlen_le
    trail_end_le := hw.trail_end_le
    propagated_le := hw.propagated_le
    tmp_len_le := hw.tmp_len_le
    min_clr_len_le := hw.min_clr_len_le }

/-- Updating `h.fuel` preserves `KittenHdrOk`. -/
public theorem kittenHdrOk_with_fuel {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) (fuel' : BitVec 64) :
    KittenHdrOk { h with fuel := fuel' } hp avail maxV :=
  { mv_lt := hk.mv_lt
    max_vars_eq := hk.max_vars_eq
    max_vars_lt := hk.max_vars_lt
    nc_lt := hk.nc_lt
    arena_cap_lt := hk.arena_cap_lt
    wcap_lt := hk.wcap_lt
    delayed_cap_lt := hk.delayed_cap_lt
    red_cap_lt := hk.red_cap_lt
    extend_cap_lt := hk.extend_cap_lt
    scratch_cap_lt := hk.scratch_cap_lt
    scr_ge := hk.scr_ge
    maxV_eq := hk.maxV_eq
    maxV_pos := hk.maxV_pos
    avail_ge := hk.avail_ge
    hp_fit := hk.hp_fit
    hsize := hk.hsize
    ptrs_eq := by
      have hp0 := congrArg (fun x => { x with fuel := fuel' }) hk.ptrs_eq
      simpa [initPtrsUpd] using hp0
    watch_stk_eq := hk.watch_stk_eq
    delayed_eq := hk.delayed_eq
    red_refs_eq := hk.red_refs_eq
    extend_stk_eq := hk.extend_stk_eq
    scratch_buf_eq := hk.scratch_buf_eq
    cur_vars_le := hk.cur_vars_le
    arena_len_le := hk.arena_len_le
    wlen_le := hk.wlen_le
    trail_end_le := hk.trail_end_le
    propagated_le := hk.propagated_le
    tmp_len_le := hk.tmp_len_le
    min_clr_len_le := hk.min_clr_len_le }

/-- Pointer-offset and bounds derived purely from `KittenHdrOk` (`0` `FullCfg`). -/
private theorem kittenHdrOk_bounds {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    h.glue_used = hp + BitVec.ofNat 64
      (fullFixedBytes h.max_vars.toNat - (320 + u32FullBytes h.max_vars.toNat)) ∧
    h.arena = hp + BitVec.ofNat 64 (fullFixedBytes h.max_vars.toNat) ∧
    h.scratch_buf = hp + BitVec.ofNat 64 (fullFixedBytes h.max_vars.toNat +
      4 * h.arena_cap.toNat + 4 * h.wcap.toNat + 12 * h.delayed_cap.toNat +
      4 * h.red_cap.toNat + 4 * h.extend_cap.toNat) ∧
    hp.toNat + 1152 ≤ h.glue_used.toNat ∧
    h.glue_used.toNat + 256 ≤ h.scratch_buf.toNat ∧
    h.scratch_buf.toNat + 4 * h.scratch_cap.toNat ≤ hp.toNat + avail ∧
    1152 ≤ fullFixedBytes h.max_vars.toNat - (320 + u32FullBytes h.max_vars.toNat) := by
  have h1152 : (1152#64 : BitVec 64) = BitVec.ofNat 64 1152 := rfl
  have h256 : (256#64 : BitVec 64) = BitVec.ofNat 64 256 := rfl
  have h64 : (64#64 : BitVec 64) = BitVec.ofNat 64 64 := rfl
  have hgu : h.glue_used = hp + BitVec.ofNat 64
      (fullFixedBytes h.max_vars.toNat - (320 + u32FullBytes h.max_vars.toNat)) := by
    have hp0 := (congrArg FullHdr.glue_used hk.ptrs_eq).symm
    dsimp only [initPtrsUpd] at hp0
    rw [h1152] at hp0
    simp only [Lib.KissatBvKit.bv64_add_ofNat_eq] at hp0
    rw [hp0]; congr 2; unfold fullFixedBytes; omega
  have har : h.arena = hp + BitVec.ofNat 64 (fullFixedBytes h.max_vars.toNat) := by
    have hp0 := (congrArg FullHdr.arena hk.ptrs_eq).symm
    dsimp only [initPtrsUpd] at hp0
    rw [h1152, h256, h64] at hp0
    simp only [Lib.KissatBvKit.bv64_add_ofNat_eq] at hp0
    rw [hp0]; congr 2; unfold fullFixedBytes; omega
  have hscr : h.scratch_buf = hp + BitVec.ofNat 64 (fullFixedBytes h.max_vars.toNat +
      4 * h.arena_cap.toNat + 4 * h.wcap.toNat + 12 * h.delayed_cap.toNat +
      4 * h.red_cap.toNat + 4 * h.extend_cap.toNat) := by
    rw [hk.scratch_buf_eq, hk.extend_stk_eq, hk.red_refs_eq, hk.delayed_eq, hk.watch_stk_eq, har]
    simp only [Lib.KissatBvKit.bv64_add_ofNat_eq]
  have hsz := hk.hsize
  have hfit := hk.hp_fit
  have hffb_ge : 1472 + u32FullBytes h.max_vars.toNat ≤ fullFixedBytes h.max_vars.toNat := by
    unfold fullFixedBytes; omega
  have hgu_nat : h.glue_used.toNat =
      hp.toNat + (fullFixedBytes h.max_vars.toNat - (320 + u32FullBytes h.max_vars.toNat)) := by
    rw [hgu]; exact Proofs.Common.bv64_add_off_toNat _ (by omega)
  have hscr_nat : h.scratch_buf.toNat = hp.toNat + (fullFixedBytes h.max_vars.toNat +
      4 * h.arena_cap.toNat + 4 * h.wcap.toNat + 12 * h.delayed_cap.toNat +
      4 * h.red_cap.toNat + 4 * h.extend_cap.toNat) := by
    rw [hscr]; exact Proofs.Common.bv64_add_off_toNat _ (by omega)
  exact ⟨hgu, har, hscr, by omega, by omega, by omega, by omega⟩

private theorem kittenWorkMem_geom {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    (hk : KittenHdrOk h hp avail maxV) :
    let d1 := h.glue_used.toNat - (hp.toNat + 1152)
    let d2 := h.scratch_buf.toNat - (h.glue_used.toNat + 256)
    let d3 := 4 * h.scratch_cap.toNat
    let d4 := (hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)
    avail - 1152 = d1 + (256 + (d2 + (d3 + d4))) ∧
    (hp + 1152#64) + BitVec.ofNat 64 d1 = h.glue_used ∧
    (h.glue_used + 256#64) + BitVec.ofNat 64 d2 = h.scratch_buf ∧
    h.glue_used.toNat + 256 ≤ h.scratch_buf.toNat ∧
    h.scratch_buf.toNat + d3 ≤ hp.toNat + avail ∧
    d3 ≤ 2 ^ 64 ∧ avail - 1152 ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := kittenHdrOk_bounds hk
  have hfit := hk.hp_fit
  have hav := hk.avail_ge
  dsimp only
  have hp1 : (hp + 1152#64 + BitVec.ofNat 64 (h.glue_used.toNat - (hp.toNat + 1152))) =
      h.glue_used := by
    apply BitVec.eq_of_toNat_eq
    have h1152 : (hp + 1152#64).toNat = hp.toNat + 1152 :=
      Proofs.Common.bv64_add_off_toNat 1152 (by omega)
    rw [Proofs.Common.bv64_add_off_toNat _ (by rw [h1152]; omega), h1152]; omega
  have hg2 : (h.glue_used + 256#64 +
      BitVec.ofNat 64 (h.scratch_buf.toNat - (h.glue_used.toNat + 256))) = h.scratch_buf := by
    apply BitVec.eq_of_toNat_eq
    have h256 : (h.glue_used + 256#64).toNat = h.glue_used.toNat + 256 :=
      Proofs.Common.bv64_add_off_toNat 256 (by omega)
    rw [Proofs.Common.bv64_add_off_toNat _ (by rw [h256]; omega), h256]; omega
  exact ⟨by omega, hp1, hg2, h2, h3, by omega, by omega⟩

/-- Split `region (hp + 1152#64) (avail - 1152)` into `kittenWorkMem h hp avail gu scr`. -/
public theorem region_split_kittenWorkMem {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : KittenHdrOk h hp avail maxV)
    (hm : (region (hp + 1152#64) (avail - 1152) ⋆ R) m) :
    ∃ gu scr : List (BitVec 32), gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧
      (kittenWorkMem h hp avail gu scr ⋆ R) m := by
  obtain ⟨htot, hp1_eq, hg2_eq, _, _, hd3, hav⟩ := kittenWorkMem_geom hk
  let d1 := h.glue_used.toNat - (hp.toNat + 1152)
  let d2 := h.scratch_buf.toNat - (h.glue_used.toNat + 256)
  let d3 := 4 * h.scratch_cap.toNat
  let d4 := (hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)
  have hr_eq : region (hp + 1152#64) (avail - 1152) =
      (region (hp + 1152#64) d1 ⋆ region h.glue_used 256 ⋆
        region (h.glue_used + 256#64) d2 ⋆ region h.scratch_buf d3 ⋆
        region (h.scratch_buf + BitVec.ofNat 64 d3) d4) := by
    rw [htot, region_split (by omega), hp1_eq, region_split (by omega),
      region_split (by omega), hg2_eq, region_split (by omega)]
    fperm [d1, d2, d3, d4]
  rw [hr_eq] at hm
  have hm_gu : (region h.glue_used 256 ⋆ (region (hp + 1152#64) d1 ⋆
      region (h.glue_used + 256#64) d2 ⋆ region h.scratch_buf d3 ⋆
      region (h.scratch_buf + BitVec.ofNat 64 d3) d4 ⋆ R)) m := by
    fperm [d1, d2, d3, d4] hm
  have hm_gu1 := sep_mono (fun _ hg => region_to_array_i32_local 64 (by decide) hg) hm_gu
  simp only [sep_ex_l, sep_pure_l] at hm_gu1
  obtain ⟨gu, hgu, hm_scr0⟩ := hm_gu1
  have hm_scr1 : (region h.scratch_buf d3 ⋆ (region (hp + 1152#64) d1 ⋆
      array (t := i32) h.glue_used gu ⋆ region (h.glue_used + 256#64) d2 ⋆
      region (h.scratch_buf + BitVec.ofNat 64 d3) d4 ⋆ R)) m := by
    fperm [d1, d2, d3, d4] hm_scr0
  have hm_scr2 := sep_mono
    (fun _ hs => region_to_array_i32_local h.scratch_cap.toNat hd3 hs) hm_scr1
  simp only [sep_ex_l, sep_pure_l] at hm_scr2
  obtain ⟨scr, hscr, hm_out⟩ := hm_scr2
  exact ⟨gu, scr, hgu, hscr, by fperm [kittenWorkMem, d1, d2, d3, d4] hm_out⟩

/-- Collapse `kittenWorkMem h hp avail gu scr` back into `region (hp + 1152#64) (avail - 1152)`. -/
public theorem kittenWorkMem_to_region {h : FullHdr} {hp : BitVec 64} {avail maxV : Nat}
    {gu scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : KittenHdrOk h hp avail maxV) (hgu : gu.length = 64)
    (hscr : scr.length = h.scratch_cap.toNat)
    (hm : (kittenWorkMem h hp avail gu scr ⋆ R) m) :
    (region (hp + 1152#64) (avail - 1152) ⋆ R) m := by
  obtain ⟨htot, hp1_eq, hg2_eq, _, _, hd3, hav⟩ := kittenWorkMem_geom hk
  let d1 := h.glue_used.toNat - (hp.toNat + 1152)
  let d2 := h.scratch_buf.toNat - (h.glue_used.toNat + 256)
  let d3 := 4 * h.scratch_cap.toNat
  let d4 := (hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)
  have hgu_reg : ∀ m', array (t := i32) h.glue_used gu m' → region h.glue_used 256 m' :=
    fun m' hm' => by
      have h' := array_to_region (t := i32) (by change 4 * gu.length ≤ 2 ^ 64; omega) hm'
      simpa only [show (i32 : Ty).bytes * gu.length = 256 by change 4 * gu.length = 256; omega]
        using h'
  have hscr_reg : ∀ m', array (t := i32) h.scratch_buf scr m' → region h.scratch_buf d3 m' :=
    fun m' hm' => by
      have h' := array_to_region (t := i32)
        (by change 4 * scr.length ≤ 2 ^ 64; rw [hscr]; exact hd3) hm'
      simpa only [show (i32 : Ty).bytes * scr.length = d3 by
        change 4 * scr.length = 4 * h.scratch_cap.toNat; rw [hscr]] using h'
  have hm_ord : ((region (hp + 1152#64) d1 ⋆ (region h.glue_used 256 ⋆
      (region (h.glue_used + 256#64) d2 ⋆ (region h.scratch_buf d3 ⋆
        region (h.scratch_buf + BitVec.ofNat 64 d3) d4)))) ⋆ R) m := by
    sep_frame [kittenWorkMem, d1, d2, d3, d4] hm using [hgu_reg, hscr_reg]
  have hr4 : (region h.scratch_buf d3 ⋆ region (h.scratch_buf + BitVec.ofNat 64 d3) d4) =
      region h.scratch_buf (d3 + d4) := (region_split (by omega)).symm
  have hr3 : (region (h.glue_used + 256#64) d2 ⋆ region h.scratch_buf (d3 + d4)) =
      region (h.glue_used + 256#64) (d2 + (d3 + d4)) := by
    rw [← hg2_eq]; exact (region_split (by omega)).symm
  have hr2 : (region h.glue_used 256 ⋆ region (h.glue_used + 256#64) (d2 + (d3 + d4))) =
      region h.glue_used (256 + (d2 + (d3 + d4))) := (region_split (by omega)).symm
  have hr1 : (region (hp + 1152#64) d1 ⋆ region h.glue_used (256 + (d2 + (d3 + d4)))) =
      region (hp + 1152#64) (d1 + (256 + (d2 + (d3 + d4)))) := by
    rw [← hp1_eq]; exact (region_split (by omega)).symm
  rw [hr4, hr3, hr2, hr1, ← htot] at hm_ord
  exact hm_ord

/-- Cold-start `glue_used[33] = 0xFFFFFFFF#32` trivially satisfies `KittenHwmClean`. -/
public theorem kittenHwmClean_of_ff {L : KittenLayout} {gu : List (BitVec 32)} {ks : KittenState}
    (h33 : gu[33]? = some 0xFFFFFFFF#32) :
    KittenHwmClean L (gu[33]?.getD 0#32) ks := by
  left; simp [h33]

end LeanQbe.T.Examples.Kissat.Proofs.Kitten

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Kitten

public theorem KittenWatchesOk.ofPositional {ks : KittenState}
    (h : ∃ chains : List (List Nat),
      chains.length = 2 * ks.nv.toNat ∧ chains.flatten.Nodup ∧
      (∀ l < 2 * ks.nv.toNat,
        KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) (chains[l]?.getD []) ∧
        ks.wtail[l]?.getD 0xFFFFFFFF#32 =
          match (chains[l]?.getD []).getLast? with
          | none => 0xFFFFFFFF#32
          | some w => BitVec.ofNat 32 w) ∧
      (∀ l < 2 * ks.nv.toNat, ∀ w ∈ chains[l]?.getD [],
        w < 2 * ks.nc.toNat ∧ 2 ≤ kittenClauseSize ks (w / 2) ∧
        (ks.arena[kittenClauseOff ks (w / 2) + (w % 2)]?.getD 0#32).toNat = l ∧
        let wb := ks.wblit[w]?.getD 0#32
        let bv := (wb &&& 0x7FFFFFFF#32).toNat
        bv < 2 * ks.nv.toNat ∧ bv ∈ kittenClauseLits ks (w / 2) ∧
        ((wb &&& 0x80000000#32) ≠ 0#32 ↔ kittenClauseSize ks (w / 2) = 2) ∧
        (kittenClauseSize ks (w / 2) = 2 →
          bv = (ks.arena[kittenClauseOff ks (w / 2) + (w % 2 ^^^ 1)]?.getD 0#32).toNat))) :
    KittenWatchesOk ks :=
  let ⟨chains, h1, h2, h3, h4⟩ := h
  ⟨chains, fun w => w % 2, h1, h2, fun cid _ => by dsimp only; omega, h3, h4⟩

end LeanQbe.T.Examples.Kissat.Spec.Kitten
