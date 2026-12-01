/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bHelpers
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.MemLemmas

/-!
# Shared FrameCalc & Pure Helpers for `kissat_find_definition_fallback`
(`Proofs.Definition.M7bDefHelpers`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `defUnitArrs` Scan Carving & Frame Helpers -/

public def duRestArrs : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .phases, .glue_used]

private theorem du_arrSet_split_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs) := by
  have hc := ArrSet.carve (h := h) (as := defUnitArrs) (sub := defExtractArrs) (vs := vs)
    (by decide) (by decide) (by decide)
  rw [hc]
  simp only [ArrSet, ArrSet.sepL, defExtractArrs, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get, List.map, sep_emp]
  framecalc

public theorem du_mem_carve_scan {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs ⋆ F hp h vs ⋆ R) m := by
  rw [du_arrSet_split_eq] at hm
  framecalc

public theorem du_mem_uncarve_scan {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m := by
  rw [du_arrSet_split_eq]
  framecalc

public theorem du_arrSet_congr_workScr {h : FullHdr} {vs : ArrVals}
    {tmp' wsort' tmk' scr' : List (BitVec 32)} :
    ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' } =
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs :=
  ArrSet.congr_vals (fun a ha => by
    have hna : a ∉ defExtractArrs := by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    cases a <;> first | exact absurd (by decide) hna | rfl)

public theorem du_frame_step_scan {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ m1, F hp h vs m1 → F hp h vs' m1)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.tmp_lits vs'.tmp_lits ⋆ array (t := i32) h.arena vs'.arena ⋆
      array (t := i32) h.wsort vs'.wsort ⋆ array (t := i32) h.tarjan_mark vs'.tarjan_mark ⋆
      array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs' ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs'.values ⋆
      array (t := i32) h.tmp_lits vs'.tmp_lits ⋆ array (t := i32) h.arena vs'.arena ⋆
      array (t := i32) h.wsort vs'.wsort ⋆ array (t := i32) h.tarjan_mark vs'.tarjan_mark ⋆
      array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs' ⋆ F hp h vs' ⋆ R) m := by
  let P := Eq (h.At hp) ⋆ array (t := i8) h.values vs'.values ⋆
    array (t := i32) h.tmp_lits vs'.tmp_lits ⋆ array (t := i32) h.arena vs'.arena ⋆
    array (t := i32) h.wsort vs'.wsort ⋆ array (t := i32) h.tarjan_mark vs'.tarjan_mark ⋆
    array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
    ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs'
  change (P ⋆ F hp h vs ⋆ R) m at hm
  change (P ⋆ F hp h vs' ⋆ R) m
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF _ hmF⟩

public theorem du_frame_step_slab {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs vs' : ArrVals}
    {slab' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ m1, F hp h vs m1 → F hp h vs' m1)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (vs'.scratch_buf.take k6Base) ⋆
      array (t := i32) (h.scratch_buf + 4384#64) slab' ⋆
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs' ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (vs'.scratch_buf.take k6Base) ⋆
      array (t := i32) (h.scratch_buf + 4384#64) slab' ⋆
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs' ⋆ F hp h vs' ⋆ R) m := by
  let P := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (vs'.scratch_buf.take k6Base) ⋆
    array (t := i32) (h.scratch_buf + 4384#64) slab' ⋆
    ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs'
  change (P ⋆ F hp h vs ⋆ R) m at hm
  change (P ⋆ F hp h vs' ⋆ R) m
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF _ hmF⟩

public theorem du_frame_step_def {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ m1, F hp h vs m1 → F hp h vs' m1)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs' ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs' ⋆ F hp h vs' ⋆ R) m := by
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF _ hmF⟩

public theorem du_def_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs) := by
  have h1 := ArrSet.extract_filter (h := h) (as := defUnitArrs) (a := .scratch_buf) (vs := vs)
    (by decide) (by decide)
  simpa only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] using h1

/-! ## 2. Index Divisibility & BitVec Helpers -/

public theorem du_bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  grind

public theorem du_idx_zext_mul4 (i : BitVec 32) :
    (BitVec.setWidth 64 i * 4#64).toNat / 4 = i.toNat := by
  grind

public theorem du_idx_add_zext_mul4 (p i : BitVec 32) (hp : p.toNat + i.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (p + i) * 4#64).toNat / 4 = p.toNat + i.toNat := by
  grind

public theorem du_idx_u64_add_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + i.toNat < 2 ^ 61) :
    ((p + BitVec.setWidth 64 i) * 4#64).toNat / 4 = p.toNat + i.toNat := by
  grind

public theorem du_idx_add_const_zext_mul4 (k : Nat) (i : BitVec 32)
    (hk : k + i.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k + i) * 4#64).toNat / 4 = k + i.toNat := by
  grind

public theorem du_idx_const_mul4 (k : Nat) (hk : k < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64).toNat / 4 = k := by
  grind

public theorem du_idx_add3_zext_mul4 (w m : BitVec 32) (_hbd : w.toNat + 3 + m.toNat < 2 ^ 61) :
    ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 m) * 4#64).toNat / 4 =
      w.toNat + 3 + m.toNat := by
  grind

public theorem du_idx_add2_zext_mul4 (w : BitVec 32) (_hbd : w.toNat + 2 < 2 ^ 61) :
    ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
  grind

public theorem du_idx_add3_nat_mul4 (k alen m : Nat) (hbd : k + alen + m < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k + BitVec.ofNat 32 alen + BitVec.ofNat 32 m) *
      4#64).toNat / 4 = k + alen + m := by
  grind

public theorem du_idx_i8_zext (l : BitVec 32) :
    (BitVec.setWidth 64 l).toNat / 1 = l.toNat := by
  grind

public theorem du_bin_lit_lt (w : BitVec 32) (cv : Nat) (h : GateBinEntryOk cv w)
    (hflag : (w &&& 0x80000000#32) ≠ 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat < 2 * cv :=
  h hflag

public theorem du_clause_ref_ok (ar : List (BitVec 32)) (cv : Nat) (w : BitVec 32)
    (h : GateEntryOk ar cv w) (hflag : (w &&& 0x80000000#32) = 0#32) :
    GateClauseOk ar cv w.toNat := by
  simpa only [GateEntryOk, hflag, ne_eq, not_true_eq_false, ↓reduceIte] using h

public theorem du_lit_div2_lt {l cv : Nat} (hl : l < 2 * cv) : l / 2 < cv := by
  omega

public theorem du_lshr1_toNat (l : BitVec 32) : (l >>> 1).toNat = l.toNat / 2 := by
  grind

public theorem du_k6_ptr_offset (p : BitVec 64) (idx : Nat) (_hidx : k6Base + idx < 2 ^ 61) :
    (p + 4384#64 + BitVec.ofNat 64 (4 * idx)) = p + BitVec.ofNat 64 (4 * (k6Base + idx)) := by
  grind [k6Base]

/-! ## 3. `TmkScanInv` Clearing Helper & `K6BufOk` Slab Invariants -/

public theorem du_tmk_clear_step {tmk exp : List (BitVec 32)} {cv nv ci : Nat}
    {lv : BitVec 32} (hlv : lv = exp[ci]?.getD 0#32) (hlv_len : lv.toNat < tmk.length)
    (hrem : ∀ v < cv, tmk[v]?.getD 0#32 ≠ 0#32 →
      ∃ j, ci ≤ j ∧ j < nv ∧ exp[j]? = some (BitVec.ofNat 32 v))
    (hcv_lt : cv < 2 ^ 32) :
    ∀ v < cv, (tmk.set lv.toNat 0#32)[v]?.getD 0#32 ≠ 0#32 →
      ∃ j, ci + 1 ≤ j ∧ j < nv ∧ exp[j]? = some (BitVec.ofNat 32 v) := by
  grind [List.getElem?_set_ne, List.getElem?_set_self]

public theorem du_k6BufOk_set_small {slab : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (h : K6BufOk slab) (hidx : idx < 1888)
    (hne1 : idx ≠ khNc) (hne2 : idx ≠ khAlen) (hne3 : idx ≠ khAcap) :
    K6BufOk (slab.set idx val) := by
  have := h.1; have := h.2.2.1; grind [K6BufOk]

public theorem du_k6BufOk_of_watch {slab slab' : List (BitVec 32)}
    (h : K6BufOk slab) (hlen : slab'.length = slab.length)
    (hpres : ∀ idx < slab.length, (idx < 736 ∨ 1888 ≤ idx) → slab'[idx]? = slab[idx]?) :
    K6BufOk slab' := by
  have := h.1; have := h.2.2.1; grind [K6BufOk, khNc, khAlen, khAcap]

public theorem du_k6BufOk_of_core {slab slab' : List (BitVec 32)}
    (h : K6BufOk slab) (hlen : slab'.length = slab.length)
    (hpres : ∀ idx < slab.length,
      (idx < 416 ∨ (480 ≤ idx ∧ idx < 2144) ∨ 2400 ≤ idx) → slab'[idx]? = slab[idx]?)
    (hmeta : ∀ cid < (slab[khNc]?.getD 0#32).toNat,
      let m0 := slab[2144 + cid]?.getD 0#32
      let m1 := slab'[2144 + cid]?.getD 0#32
      (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
        (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32)) :
    K6BufOk slab' := by
  have := h.1; have := h.2.2.1; grind [K6BufOk, khNc, khAlen, khAcap]

public theorem du_take_k6_pres {scr slab' : List (BitVec 32)}
    (hlen : scr.length = k6Base + slab'.length) :
    ∀ i < k6Base, (scr.take k6Base ++ slab')[i]? = scr[i]? := by
  intro i hi
  have hlt : i < (scr.take k6Base).length := by
    rw [List.length_take, hlen]; omega
  rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt hi]

public theorem du_drop_k6_set_lt {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hidx : idx < k6Base) :
    (scr.set idx val).drop k6Base = scr.drop k6Base := by
  apply List.ext_getElem?; grind [List.getElem?_set_ne]

public theorem du_drop_k6_set_ge {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hidx : k6Base ≤ idx) :
    (scr.set idx val).drop k6Base = (scr.drop k6Base).set (idx - k6Base) val :=
  list_drop_set_ge val hidx

end LeanQbe.T.Examples.Kissat.Proofs.Definition
