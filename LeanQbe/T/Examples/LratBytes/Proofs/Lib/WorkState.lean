/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc

/-!
# Workspace Geometry, `WorkState`, and `wsFixed` Lemmas (`LratBytes.Proofs.Lib.WorkState`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC

/-! ## 1. Bounds of the DIMACS number parser and literal validity -/

public theorem parseDigitsAux_lt_bound {acc : Nat} {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (hacc : acc < dimacsBound) (h : parseDigitsAux acc bs = some (v, rest)) :
    v < dimacsBound := by
  induction bs generalizing acc with
  | nil => simp [Dimacs.parseDigitsAux] at h; obtain ⟨rfl, _⟩ := h; exact hacc
  | cons b bs ih =>
    dsimp only [parseDigitsAux] at h
    rw [Dimacs.parseDigitsAux.eq_2] at h
    by_cases hd : Dimacs.isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h
      split at h
      · exact ih ‹_› h
      · cases h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h; obtain ⟨rfl, _⟩ := h; exact hacc
      · cases h

public theorem parseNat_lt_bound {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseNat bs = some (v, rest)) : v < dimacsBound := by
  cases bs with
  | nil => nomatch h
  | cons b bs =>
    simp only [parseNat] at h
    split at h
    · rename_i hd
      unfold isDimacsDigit at hd
      have := b.toNat_lt
      exact parseDigitsAux_lt_bound (by unfold dimacsBound; omega) h
    · nomatch h

private theorem bv64_ofNat_slt_zero {v : Nat} (hv : v < 2 ^ 28) :
    (BitVec.ofNat 64 v).slt 0#64 = false := by
  unfold BitVec.slt BitVec.toInt
  grind

public theorem isValidLit_ofNat {mv v : Nat} (hv1 : 1 ≤ v) (hvm : v ≤ mv) (hmv : mv < dimacsBound) :
    IsValidLit mv (BitVec.ofNat 64 v) := by
  unfold dimacsBound at hmv
  have hslt := bv64_ofNat_slt_zero (v := v) (by omega)
  refine ⟨by unfold IsInt32; grind, ?_, ?_, by omega⟩
  · grind
  · unfold bvAbs
    grind

public theorem isValidLit_decodeZigZag {mv u : Nat} (_hu : u < 2 ^ 28)
    (hv1 : 1 ≤ u / 2) (hvm : u / 2 ≤ mv) (hmv : mv < dimacsBound) :
    IsValidLit mv (decodeZigZag u) := by
  unfold decodeZigZag
  have hv := isValidLit_ofNat hv1 hvm hmv
  split
  · exact isValidLit_neg hv
  · exact hv

/-! ## 2. `WorkCfg` arithmetic lemmas -/

namespace WorkCfg

public theorem fit_active (c : WorkCfg) : c.hdr.toNat + c.activeBytes < 2 ^ 64 := by
  have := c.hfit; unfold activeBytes vBytes tBytes tRaw; omega

public theorem toNat_vb (c : WorkCfg) : c.vb.toNat = c.hdr.toNat + 80 := by
  have := c.fit_active; unfold activeBytes at this
  exact bv_add_ofNat_toNat (n := 80) (by omega)

public theorem toNat_tb (c : WorkCfg) : c.tb.toNat = c.vb.toNat + c.vBytes := by
  have := c.fit_active; have := c.toNat_vb; unfold activeBytes at *
  exact bv_add_ofNat_toNat (n := c.vBytes) (by omega)

public theorem toNat_tlim (c : WorkCfg) : c.tlim.toNat = c.tb.toNat + c.tRaw := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
  have htb : c.tRaw ≤ c.tBytes := by unfold tBytes; omega
  unfold activeBytes at *; exact bv_add_ofNat_toNat (n := c.tRaw) (by omega)

public theorem toNat_cb (c : WorkCfg) : c.cb.toNat = c.tb.toNat + c.tBytes := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
  unfold activeBytes at *; exact bv_add_ofNat_toNat (n := c.tBytes) (by omega)

public theorem toNat_pbase (c : WorkCfg) : c.pbase.toNat = c.cb.toNat + 8 * c.cap := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb; have := c.toNat_cb
  unfold activeBytes at *; exact bv_add_ofNat_toNat (n := 8 * c.cap) (by omega)

public theorem toNat_plim (c : WorkCfg) : c.plim.toNat = c.pbase.toNat + 4 * c.poolInts := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
  have := c.toNat_cb; have := c.toNat_pbase
  unfold activeBytes at *; exact bv_add_ofNat_toNat (n := 4 * c.poolInts) (by omega)

public theorem pcur_ne_zero (c : WorkCfg) {off : Nat} (hoff : off ≤ 4 * c.poolInts) :
    c.pbase + BitVec.ofNat 64 off ≠ 0 := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
  have := c.toNat_cb; have := c.toNat_pbase; unfold activeBytes at *
  grind

public theorem pcur_eq_plim_iff (c : WorkCfg) {rem : Nat} (hrem : rem ≤ c.poolInts) :
    c.pbase + BitVec.ofNat 64 (4 * (c.poolInts - rem)) = c.plim ↔ rem = 0 := by
  have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
  have := c.toNat_cb; have := c.toNat_pbase; unfold activeBytes at *; unfold plim
  grind

end WorkCfg

/-! ## 3. `TableRel`, `WorkState`, and `wsFixed` separation lemmas -/

public theorem TableRel.frame_right {mv cap : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop} (P : Mem 64 → Prop)
    (h : TableRel mv cap ptrs table PoolUsed) :
    TableRel mv cap ptrs table (PoolUsed ⋆ P) := by
  obtain ⟨hplen, htlen, hrel⟩ := h
  refine ⟨hplen, htlen, fun i hi => ?_⟩
  have hi_spec := hrel i hi
  cases hti : table[i]'(htlen ▸ hi) with
  | none => rw [hti] at hi_spec; exact hi_spec
  | some lits =>
    rw [hti] at hi_spec
    obtain ⟨hne, hv, R_i, hpu⟩ := hi_spec
    exact ⟨hne, hv, R_i ⋆ P, by rw [hpu, sep_assoc]⟩

public theorem workState_sep {c : WorkCfg} {poolUsedInts poolRemInts : Nat} {cur : BitVec 64}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {m : Mem 64} :
    (WorkState c poolUsedInts poolRemInts cur ptrs table PoolUsed ⋆ F) m ↔
      poolUsedInts + poolRemInts = c.poolInts ∧
      TableRel c.mv c.cap ptrs table PoolUsed ∧
      (∀ f, PoolUsed f → region c.pbase (4 * poolUsedInts) f) ∧
      ((word8Array c.hdr (c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) cur) ⋆
        byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆
        region c.tlim (c.tBytes - c.tRaw) ⋆
        word8Array c.cb ptrs ⋆
        PoolUsed ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (4 * poolRemInts)) ⋆ F) m := by
  unfold WorkState; simp only [sep_pure_l]

public theorem loadl_hdr {c : WorkCfg} {pcur cur : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 10)
    (h : (word8Array c.hdr (c.hdrWords pcur cur) ⋆ R) m)
    {a : BitVec 64} (ha : a = c.hdr + BitVec.ofNat 64 (8 * i)) :
    loadVal m i64 a =
      some ((c.hdrWords pcur cur)[i]'(by simpa [WorkCfg.hdrWords] using hi)) := by
  subst ha; exact load_word8Array _ h

@[local grind hom] private theorem hdrWords_length (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.hdrWords pcur cur).length = 10 := rfl

attribute [local grind hom] length_assignBytes
attribute [local framecalc] int4Array_nil

@[local framecalc →] private theorem fc_word8Array_to_region (a : BitVec 64)
    (xs : List (BitVec 64)) (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : word8Array a xs m) : region a (8 * xs.length) m := word8Array_to_region hfit h

@[local framecalc →] private theorem fc_byte1Array_to_region (a : BitVec 64)
    (xs : List (BitVec 64)) (hfit : xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : byte1Array a xs m) : region a xs.length m := byte1Array_to_region hfit h

@[expose] public def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | (a, n) :: rs => region a n ⋆ regionSeq rs

@[expose] public def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (b, n) :: rs => b = a ∧ Contig (b + BitVec.ofNat 64 n) rs

public theorem regionSeq_to_region (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs) (hfit : (rs.map Prod.snd).sum ≤ 2 ^ 64) {m : Mem 64}
    (h : regionSeq rs m) : region a (rs.map Prod.snd).sum m := by
  induction rs generalizing a m with
  | nil => rw [regionSeq, emp_iff] at h; exact ⟨[], rfl, by rw [list_At_nil_eq_empty, h]⟩
  | cons p rs ih =>
    rcases hcon with ⟨rfl, hc⟩
    simp only [List.map_cons, List.sum_cons]
    rw [← region_merge_eq rfl (by simpa using hfit)]
    exact sep_mono_r (fun _ => ih _ hc (by simp at hfit; omega)) h

private theorem bv_add_sub {p : BitVec 64} {k n : Nat} (hk : k ≤ n) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 (n - k) = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hk]

/-- Collapse the 8 partitioned workspace regions back into `region c.hdr c.activeBytes`. -/
public theorem workCfg_regions_to_activeBytes (c : WorkCfg) {poolUsedInts poolRemInts : Nat}
    (hsum : poolUsedInts + poolRemInts = c.poolInts) {m : Mem 64}
    (hm : (region c.hdr 80 ⋆
      region c.vb (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tb c.tRaw ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆
      region c.cb (8 * c.cap) ⋆
      region c.pbase (4 * poolUsedInts) ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (4 * poolRemInts)) m) :
    region c.hdr c.activeBytes m := by
  have hfit := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  let rs : List (BitVec 64 × Nat) := [(c.hdr, 80), (c.vb, c.mv + 1),
    (c.vb + BitVec.ofNat 64 (c.mv + 1), c.vBytes - (c.mv + 1)), (c.tb, c.tRaw),
    (c.tlim, c.tBytes - c.tRaw), (c.cb, 8 * c.cap), (c.pbase, 4 * poolUsedInts),
    (c.pbase + BitVec.ofNat 64 (4 * poolUsedInts), 4 * poolRemInts)]
  have hsum' : (rs.map Prod.snd).sum = c.activeBytes := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold WorkCfg.activeBytes WorkCfg.vBytes WorkCfg.tBytes WorkCfg.tRaw; omega
  have hcon : Contig c.hdr rs :=
    ⟨rfl, rfl, rfl, (bv_add_sub (by unfold WorkCfg.vBytes; omega)).symm,
     rfl, (bv_add_sub (by unfold WorkCfg.tBytes WorkCfg.tRaw; omega)).symm, rfl, rfl, trivial⟩
  rw [← hsum']; refine regionSeq_to_region c.hdr rs hcon (by rw [hsum']; omega) ?_
  dsimp only [rs, regionSeq]; framecalc [-FC.region_open]

public theorem wsFixed_to_region (c : WorkCfg) {pcur0 cur0 : BitVec 64}
    {poolUsed accLen rem : Nat} {ptrs lits : List (BitVec 64)} {PoolUsed : Mem 64 → Prop}
    {m : Mem 64}
    (hplen : ptrs.length = c.cap) (hll : lits.length = accLen)
    (hsum : poolUsed + accLen + rem = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
      int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) lits ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * accLen))
        (4 * rem)) m) :
    region c.hdr c.activeBytes m := by
  have hfit := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  unfold WorkCfg.activeBytes at hfit
  rw [sep_assoc] at hm
  have hm0 : ((word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆
      wsFixed c ptrs (region c.pbase (4 * poolUsed))) ⋆
      region (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (4 * (accLen + rem))) m := by
    refine sep_mono2 (fun _ => sep_mono_r (fun _ => sep_mono_r hpu)) (fun _ hf => ?_) m hm
    rw [Nat.mul_add, ← region_merge_eq rfl (by omega)]
    exact sep_mono (fun _ g => by simpa [hll] using int4Array_to_region (by rw [hll]; omega) g) hf
  unfold wsFixed at hm0; clear hm
  refine workCfg_regions_to_activeBytes c (poolUsedInts := poolUsed) (poolRemInts := accLen + rem)
    (by omega) ?_
  framecalc [-FC.region_open]

/-- Any `WorkState` collapses back into `region c.hdr c.activeBytes`. -/
public theorem WorkState.to_region {c : WorkCfg} {poolUsedInts poolRemInts : Nat} {cur : BitVec 64}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed : Mem 64 → Prop} {m : Mem 64}
    (h : WorkState c poolUsedInts poolRemInts cur ptrs table PoolUsed m) :
    region c.hdr c.activeBytes m := by
  obtain ⟨hsum, ⟨hplen, _⟩, hpu, hm⟩ := h
  refine wsFixed_to_region c (pcur0 := c.pbase + BitVec.ofNat 64 (4 * poolUsedInts)) (cur0 := cur)
    hplen (lits := []) rfl (by simpa using hsum) hpu ?_
  dsimp only at hm; unfold wsFixed; framecalc [-FC.region_open]

public theorem wsFixed_fail_collapse (c : WorkCfg) {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (hplen : ptrs.length = c.cap)
    (hsum : poolUsed + acc.length + rem = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    (Eq (bs.At base) ⋆ region c.hdr c.activeBytes ⋆ R) m :=
  sep_mono_mid (B' := region c.hdr c.activeBytes)
    (fun _ hws => wsFixed_to_region c hplen (by simp) hsum hpu hws) hm

public theorem wsFixed_push_lit {c : WorkCfg} {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (lit : BitVec 64) (hrem : 0 < rem) (hfit : 4 * rem ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    let wcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length)
    storeOk m i32 wcur ∧
    (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) (lit :: acc).reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) +
          BitVec.ofNat 64 (4 * (lit :: acc).length)) (4 * (rem - 1))) ⋆ R)
      (storeMem m i32 wcur (lit.setWidth 32)) := by
  intro wcur
  obtain ⟨ok_sw, hm1⟩ := region_pop_store_int4_64 lit hrem hfit (wcur := wcur) (R := _) (m := m)
    (by framecalc [-FC.region_open])
  refine ⟨ok_sw, ?_⟩
  rw [List.reverse_cons, int4Array_append, List.length_reverse]
  simp only [int4Array_cons, int4Array_nil, sep_emp]
  framecalc [-FC.region_open]

public theorem wsFixed_finish_clause {c : WorkCfg} {base pcur0 cur0 : BitVec 64} {bs : List UInt8}
    {poolUsed rem : Nat} {ptrs acc : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (hrem : 0 < rem) (hsum : poolUsed + (acc.length + 1) + (rem - 1) = c.poolInts)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (Eq (bs.At base) ⋆
      (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
    let wcur := pcur + BitVec.ofNat 64 (4 * acc.length)
    let poolUsed' := poolUsed + (acc.length + 1)
    storeOk m i32 wcur ∧
    (∀ f, (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) f → region c.pbase (4 * poolUsed') f) ∧
    (word8Array c.hdr (c.hdrWords pcur0 cur0) ⋆
      (wsFixed c ptrs (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed')) (4 * (rem - 1)) ⋆
        Eq (bs.At base) ⋆ R))
      (storeMem m i32 wcur 0#32) := by
  intro pcur wcur poolUsed'
  have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
  obtain ⟨ok_z, hm1⟩ := region_pop_store_int4_64 0#64 hrem (by omega) (wcur := wcur) (R := _)
    (m := m) (by framecalc [-FC.region_open])
  refine ⟨ok_z, fun f hf => ?_, ?_⟩
  · rw [show 4 * poolUsed' = 4 * poolUsed + 4 * (acc.reverse.length + 1) by
      simp [poolUsed']; omega, region_split (by simp; omega)]
    exact sep_mono2 hpu (fun _ hg => zeroTermInts_to_region (by simp; omega) hg) f hf
  · unfold wsFixed at hm1 ⊢
    rw [zeroTermInts_eq_append, List.length_reverse]
    framecalc [-FC.region_open]

end LeanQbe.T.Examples.LratBytes
