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
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem du_idx_zext_mul4 (i : BitVec 32) :
    (BitVec.setWidth 64 i * 4#64).toNat / 4 = i.toNat := by
  have hi := du_bv32_setWidth64_toNat i
  have hlt := i.isLt
  rw [BitVec.toNat_mul, hi, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem du_idx_add_zext_mul4 (p i : BitVec 32) (hp : p.toNat + i.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (p + i) * 4#64).toNat / 4 = p.toNat + i.toNat := by
  have hsum : (p + i).toNat = p.toNat + i.toNat := by bv_omega
  rw [du_idx_zext_mul4, hsum]

public theorem du_idx_u64_add_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + i.toNat < 2 ^ 61) :
    ((p + BitVec.setWidth 64 i) * 4#64).toNat / 4 = p.toNat + i.toNat := by
  have hi := du_bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, hi, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem du_idx_add_const_zext_mul4 (k : Nat) (i : BitVec 32)
    (hk : k + i.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k + i) * 4#64).toNat / 4 = k + i.toNat := by
  have hk0 : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h := du_idx_add_zext_mul4 (BitVec.ofNat 32 k) i (by omega)
  rwa [hk0] at h

public theorem du_idx_const_mul4 (k : Nat) (hk : k < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64).toNat / 4 = k := by
  rw [du_idx_zext_mul4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem du_idx_add3_zext_mul4 (w m : BitVec 32) (_hbd : w.toNat + 3 + m.toNat < 2 ^ 61) :
    ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 m) * 4#64).toNat / 4 =
      w.toNat + 3 + m.toNat := by
  have hw := du_bv32_setWidth64_toNat w
  have hm := du_bv32_setWidth64_toNat m
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hw, hm,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem du_idx_add2_zext_mul4 (w : BitVec 32) (_hbd : w.toNat + 2 < 2 ^ 61) :
    ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
  have hw := du_bv32_setWidth64_toNat w
  rw [BitVec.toNat_mul, BitVec.toNat_add, hw,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem du_idx_add3_nat_mul4 (k alen m : Nat) (hbd : k + alen + m < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 k + BitVec.ofNat 32 alen + BitVec.ofNat 32 m) *
      4#64).toNat / 4 = k + alen + m := by
  have hsum : (BitVec.ofNat 32 k + BitVec.ofNat 32 alen + BitVec.ofNat 32 m).toNat =
      k + alen + m := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [du_idx_zext_mul4, hsum]

public theorem du_idx_i8_zext (l : BitVec 32) :
    (BitVec.setWidth 64 l).toNat / 1 = l.toNat := by
  rw [du_bv32_setWidth64_toNat, Nat.div_one]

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
  rw [BitVec.toNat_ushiftRight, show (1 : Nat) = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem du_k6_ptr_offset (p : BitVec 64) (idx : Nat) (_hidx : k6Base + idx < 2 ^ 61) :
    (p + 4384#64 + BitVec.ofNat 64 (4 * idx)) = p + BitVec.ofNat 64 (4 * (k6Base + idx)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply BitVec.eq_of_toNat_eq
  have : k6Base = 1096 := rfl
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## 3. `TmkScanInv` Clearing Helper & `K6BufOk` Slab Invariants -/

public theorem du_tmk_clear_step {tmk exp : List (BitVec 32)} {cv nv ci : Nat}
    {lv : BitVec 32} (hlv : lv = exp[ci]?.getD 0#32) (hlv_len : lv.toNat < tmk.length)
    (hrem : ∀ v < cv, tmk[v]?.getD 0#32 ≠ 0#32 →
      ∃ j, ci ≤ j ∧ j < nv ∧ exp[j]? = some (BitVec.ofNat 32 v))
    (hcv_lt : cv < 2 ^ 32) :
    ∀ v < cv, (tmk.set lv.toNat 0#32)[v]?.getD 0#32 ≠ 0#32 →
      ∃ j, ci + 1 ≤ j ∧ j < nv ∧ exp[j]? = some (BitVec.ofNat 32 v) := by
  intro v hv hne
  by_cases heq : v = lv.toNat
  · subst heq
    rw [List.getElem?_set_self hlv_len, Option.getD_some] at hne
    exact absurd rfl hne
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hne
    obtain ⟨j, hci, hj, hex⟩ := hrem v hv hne
    have hne_j : j ≠ ci := by
      intro hj_eq; subst hj_eq
      rw [hex, Option.getD_some] at hlv
      have : lv.toNat = v := by
        rw [hlv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨j, by omega, hj, hex⟩

public theorem du_k6BufOk_set_small {slab : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (h : K6BufOk slab) (hidx : idx < 1888)
    (hne1 : idx ≠ khNc) (hne2 : idx ≠ khAlen) (hne3 : idx ≠ khAcap) :
    K6BufOk (slab.set idx val) := by
  dsimp only [K6BufOk] at h ⊢
  rw [List.length_set, List.getElem?_set_ne hne1,
    List.getElem?_set_ne hne2, List.getElem?_set_ne hne3]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun cid hcid => ?_⟩
  have hnc_le : (slab[khNc]?.getD 0#32).toNat ≤ 256 := h.2.2.1
  have h1 : idx ≠ 1888 + cid := by omega
  have h2 : idx ≠ 2144 + cid := by omega
  have h3 : idx ≠ 2400 + cid := by omega
  rw [List.getElem?_set_ne h1, List.getElem?_set_ne h2, List.getElem?_set_ne h3]
  exact h.2.2.2.2 cid hcid

public theorem du_k6BufOk_of_watch {slab slab' : List (BitVec 32)}
    (h : K6BufOk slab) (hlen : slab'.length = slab.length)
    (hpres : ∀ idx < slab.length, (idx < 736 ∨ 1888 ≤ idx) → slab'[idx]? = slab[idx]?) :
    K6BufOk slab' := by
  have hbd : 2912 + (slab[khAcap]?.getD 0#32).toNat ≤ slab.length := h.1
  have h1 : khNc < slab.length := by unfold khNc; omega
  have h2 : khAlen < slab.length := by unfold khAlen; omega
  have h3 : khAcap < slab.length := by unfold khAcap; omega
  have e1 : slab'[khNc]? = slab[khNc]? := hpres khNc h1 (Or.inl (by unfold khNc; decide))
  have e2 : slab'[khAlen]? = slab[khAlen]? := hpres khAlen h2 (Or.inl (by unfold khAlen; decide))
  have e3 : slab'[khAcap]? = slab[khAcap]? := hpres khAcap h3 (Or.inl (by unfold khAcap; decide))
  dsimp only [K6BufOk] at h ⊢
  rw [hlen, e1, e2, e3]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun cid hcid => ?_⟩
  have hnc_le : (slab[khNc]?.getD 0#32).toNat ≤ 256 := h.2.2.1
  have c1 : 1888 + cid < slab.length := by omega
  have c2 : 2144 + cid < slab.length := by omega
  have c3 : 2400 + cid < slab.length := by omega
  rw [hpres (1888 + cid) c1 (Or.inr (by omega)),
    hpres (2144 + cid) c2 (Or.inr (by omega)),
    hpres (2400 + cid) c3 (Or.inr (by omega))]
  exact h.2.2.2.2 cid hcid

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
  have hbd : 2912 + (slab[khAcap]?.getD 0#32).toNat ≤ slab.length := h.1
  have e1 : slab'[khNc]? = slab[khNc]? :=
    hpres khNc (by unfold khNc; omega) (Or.inl (by unfold khNc; decide))
  have e2 : slab'[khAlen]? = slab[khAlen]? :=
    hpres khAlen (by unfold khAlen; omega) (Or.inl (by unfold khAlen; decide))
  have e3 : slab'[khAcap]? = slab[khAcap]? :=
    hpres khAcap (by unfold khAcap; omega) (Or.inl (by unfold khAcap; decide))
  dsimp only [K6BufOk] at h ⊢
  rw [hlen, e1, e2, e3]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun cid hcid => ?_⟩
  have hnc_le : (slab[khNc]?.getD 0#32).toNat ≤ 256 := h.2.2.1
  rw [hpres (1888 + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    hpres (2400 + cid) (by omega) (Or.inr (Or.inr (by omega)))]
  have hm := hmeta cid hcid
  have hcl := h.2.2.2.2 cid hcid
  dsimp only at hm hcl
  rw [hm.1, hm.2]
  exact hcl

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
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]

public theorem du_drop_k6_set_ge {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hidx : k6Base ≤ idx) :
    (scr.set idx val).drop k6Base = (scr.drop k6Base).set (idx - k6Base) val :=
  list_drop_set_ge val hidx

end LeanQbe.T.Examples.Kissat.Proofs.Definition
